import OMAReductions.R_oeis_a361190_R2_H1_R1
import Mathlib

-- Credit: @MasonEAX1337
-- The embedded kernel is from the reduction by @evstki.


namespace A361190Block
open Finset

theorem binaryWordCount (length up : ℕ) :
    (Finset.univ.filter (fun w : Fin length → Bool =>
      (Finset.univ.filter (fun i => w i = true)).card = up)).card =
    length.choose up := by
  have hcard : ((Finset.univ : Finset (Fin length)).powersetCard up).card = length.choose up := by
    simp [card_powersetCard]
  rw [← hcard]
  refine card_bij (fun w _ => Finset.univ.filter (fun i => w i = true)) ?_ ?_ ?_
  · intro w hw
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hw).2⟩
  · intro u hu v hv huv
    funext i
    have heq : (u i = true) ↔ (v i = true) := by
      have hmem := congrArg (fun s : Finset (Fin length) => i ∈ s) huv
      simpa only [mem_filter, mem_univ, true_and] using hmem.to_iff
    cases h₁ : u i <;> cases h₂ : v i <;> simp_all
  · intro s hs
    have card : s.card = up := (mem_powersetCard.mp hs).2
    have ht : (Finset.univ.filter (fun i : Fin length => decide (i ∈ s) = true)) = s := by
      ext i
      simp
    exact ⟨fun i => decide (i ∈ s), mem_filter.mpr ⟨mem_univ _, (congrArg Finset.card ht).trans card⟩, ht⟩

theorem splitOnLength (w : List (Fin 3)) :
    (w.splitOn 1).length = w.count 1 + 1 := by
  induction w with
  | nil => simp
  | cons step w ih =>
    by_cases h : step = 1
    · subst step
      simp [List.splitOn_cons_eq_if_modifyHead, ih, Nat.add_assoc]
    · simp [List.splitOn_cons_eq_if_modifyHead, h, ih]

theorem splitOnNoDown (w : List (Fin 3)) :
    ∀ block ∈ w.splitOn 1, (1 : Fin 3) ∉ block := by
  induction w with
  | nil => simp
  | cons step w ih =>
    rw [List.splitOn_cons_eq_if_modifyHead]
    by_cases h : step = 1
    · subst step
      simpa using ih
    · have hb : (step == (1 : Fin 3)) = false := beq_eq_false_iff_ne.mpr h
      simp only [hb, Bool.false_eq_true, if_false]
      have hn := List.splitOn_ne_nil (1 : Fin 3) w
      cases eq : w.splitOn 1 with
      | nil => exact (hn eq).elim
      | cons head tail =>
        have hhead := ih head (by simp [eq])
        intro block hblock
        simp only [List.modifyHead_cons, List.mem_cons] at hblock
        obtain rfl | htail := hblock
        · simp [Ne.symm h, hhead]
        · exact ih block (by simp [eq, htail])

end A361190Block

/- Each bridge has a weight depending only on its length and endpoints.
Use integer powers to telescope without imposing support conditions on intermediate states. -/
namespace A361190Normalization
open Finset

def blockCount (x y : ℕ × ℕ) : ℕ :=
  if x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2 then
    let up := y.1 + 1 - x.1
    let west := x.2 + 2 - y.2
    (up + west).choose up
  else 0

def countKernel (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℕ :=
  Nat.rec
    (fun x y => if x = y then 1 else 0)
    (fun t tail x y =>
      ∑ i ∈ range (y.1 + t + 1), ∑ j ∈ range (x.2 + 3), blockCount x (i, j) * tail (i, j) y) n

noncomputable def stepWeight (x y : ℕ × ℕ) : ℝ :=
  if x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2 then
    let up := y.1 + 1 - x.1
    let west := x.2 + 2 - y.2
    ((up + west).choose up : ℝ) / (4 : ℝ) ^ (up + 1) / (2 : ℝ) ^ west
  else 0

noncomputable def weightKernel (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ :=
  Nat.rec
    (fun x y => if x = y then 1 else 0)
    (fun t tail x y =>
      ∑ i ∈ range (y.1 + t + 1), ∑ j ∈ range (x.2 + 3), stepWeight x (i, j) * tail (i, j) y) n

noncomputable def scale (n : ℕ) (x y : ℕ × ℕ) : ℝ :=
  (4 : ℝ) ^ ((x.1 : ℤ) - y.1 - 2 * n) * (2 : ℝ) ^ ((y.2 : ℤ) - x.2 - 2 * n)

private theorem scale_succ (n : ℕ) (x b y : ℕ × ℕ) :
    scale 1 x b * scale n b y = scale (n + 1) x y := by
  unfold scale
  push_cast
  rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2 <;> ring

private theorem stepWeight_eq (x y : ℕ × ℕ) :
    stepWeight x y = (blockCount x y : ℝ) * scale 1 x y := by
  unfold stepWeight blockCount
  split_ifs with h
  · have hu : (x.1 : ℤ) - y.1 - 2 * (1 : ℕ) = -((y.1 + 1 - x.1 + 1 : ℕ) : ℤ) := by
      have := h.1
      omega
    have hv : (y.2 : ℤ) - x.2 - 2 * (1 : ℕ) = -((x.2 + 2 - y.2 : ℕ) : ℤ) := by
      have := h.2
      omega
    rw [scale, hu, hv, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    simp only [div_eq_mul_inv, mul_assoc]
  · simp

theorem weightKernel_eq (n : ℕ) (x y : ℕ × ℕ) :
    weightKernel n x y = (countKernel n x y : ℝ) * scale n x y := by
  induction n generalizing x y with
  | zero =>
    simp only [weightKernel, countKernel, Nat.rec_zero]
    split_ifs with h
    · subst y
      simp [scale]
    · simp
  | succ n ih =>
    change (∑ i ∈ range (y.1 + n + 1), ∑ j ∈ range (x.2 + 3),
        stepWeight x (i, j) * weightKernel n (i, j) y) =
      ((∑ i ∈ range (y.1 + n + 1), ∑ j ∈ range (x.2 + 3),
        blockCount x (i, j) * countKernel n (i, j) y : ℕ) : ℝ) * scale (n + 1) x y
    simp only [Nat.cast_sum, Nat.cast_mul, sum_mul]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [stepWeight_eq, ih, mul_mul_mul_comm, scale_succ]

theorem weightedTerm_eq (n r s : ℕ) :
    (1 / (4 : ℝ) ^ (r + 2)) * weightKernel n (r, 0) (0, s) * (1 / (2 : ℝ) ^ (s + 2)) =
      (countKernel n (r, 0) (0, s) : ℝ) / (2 : ℝ) ^ (6 * (n + 1)) := by
  rw [weightKernel_eq]
  have hin : 1 / (4 : ℝ) ^ (r + 2) = (4 : ℝ) ^ (-(r + 2 : ℤ)) := by
    rw [zpow_neg, one_div, ← zpow_natCast]
    push_cast
    rfl
  have hout : 1 / (2 : ℝ) ^ (s + 2) = (2 : ℝ) ^ (-(s + 2 : ℤ)) := by
    rw [zpow_neg, one_div, ← zpow_natCast]
    push_cast
    rfl
  rw [hin, hout, scale]
  simp only [Nat.cast_zero, sub_zero]
  set c := (countKernel n (r, 0) (0, s) : ℝ)
  have h : (4 : ℝ) ^ (-(r + 2 : ℤ)) * (4 : ℝ) ^ ((r : ℤ) - 2 * n) =
      (4 : ℝ) ^ (-(2 * (n + 1) : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
    congr 1
    ring
  have h' : (2 : ℝ) ^ ((s : ℤ) - 2 * n) * (2 : ℝ) ^ (-(s + 2 : ℤ)) =
      (2 : ℝ) ^ (-(2 * (n + 1) : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  calc
    _ = c * ((4 : ℝ) ^ (-(r + 2 : ℤ)) * (4 : ℝ) ^ ((r : ℤ) - 2 * n)) *
      ((2 : ℝ) ^ ((s : ℤ) - 2 * n) * (2 : ℝ) ^ (-(s + 2 : ℤ))) := by ring
    _ = _ := by
      rw [h, h', show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
      congr 2
      push_cast
      ring

end A361190Normalization

namespace A361190Bridge
open Finset A361190Block A361190Normalization

abbrev Block (x y : ℕ × ℕ) : Type :=
  { word : Fin ((y.1 + 1 - x.1) + (x.2 + 2 - y.2)) → Bool //
      (x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2) ∧ (Finset.univ.filter fun i => word i = true).card = y.1 + 1 - x.1 }

theorem block_card (x y : ℕ × ℕ) : Fintype.card (Block x y) = blockCount x y := by
  unfold blockCount
  rw [Fintype.card_subtype]
  split_ifs with h
  · simp only [h, true_and]
    exact binaryWordCount _ _
  · simp [h]

/-- A bridge is a sequence of binary block words with the intermediate states recorded
in the same ranges as the kernel recurrence. -/
def Bridge : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → Type
  | 0, x, y => Subtype (fun _ : Unit => x = y)
  | n + 1, x, y =>
      Σ i : Fin (y.1 + n + 1), Σ j : Fin (x.2 + 3), Block x (i, j) × Bridge n (i, j) y

abbrev bridgeFintype : (n : ℕ) → (x y : ℕ × ℕ) → Fintype (Bridge n x y)
  | 0, x, y => by
      unfold Bridge
      infer_instance
  | n + 1, x, y => by
      unfold Bridge
      letI br (i : Fin (y.1 + n + 1)) (j : Fin (x.2 + 3)) : Fintype (Bridge n (i, j) y) :=
        bridgeFintype n (i, j) y
      infer_instance

instance (n : ℕ) (x y : ℕ × ℕ) : Fintype (Bridge n x y) := bridgeFintype n x y

theorem bridge_card (n : ℕ) (x y : ℕ × ℕ) : Fintype.card (Bridge n x y) = countKernel n x y := by
  induction n generalizing x y with
  | zero =>
    change Fintype.card (Subtype (fun _ : Unit => x = y)) = if x = y then 1 else 0
    rw [Fintype.card_subtype]
    split_ifs with h
    · simp [h]
    · simp [h]
  | succ n ih =>
    change Fintype.card
      (Σ i : Fin (y.1 + n + 1), Σ j : Fin (x.2 + 3), Block x (i, j) × Bridge n (i, j) y) =
      ∑ i ∈ range (y.1 + n + 1), ∑ j ∈ range (x.2 + 3),
        blockCount x (i, j) * countKernel n (i, j) y
    simp only [Fintype.card_sigma, Fintype.card_prod, block_card, ih]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      ∑ j : Fin (x.2 + 3), blockCount x (i, j) * countKernel n (i, j) y)]
    apply sum_congr rfl
    intro i hi
    rw [Fin.sum_univ_eq_sum_range (fun j => blockCount x (i, j) * countKernel n (i, j) y)]

def Trip (n N : ℕ) : Type := Σ r : Fin N, Σ s : Fin N, Bridge n (r, 0) (0, s)

instance (n N : ℕ) : Fintype (Trip n N) := by
  unfold Trip
  infer_instance

theorem trip_card (n N : ℕ) : Fintype.card (Trip n N) =
    ∑ p ∈ (range N) ×ˢ (range N), countKernel n (p.1, 0) (0, p.2) := by
  change Fintype.card (Σ r : Fin N, Σ s : Fin N, Bridge n (r, 0) (0, s)) = _
  simp only [Fintype.card_sigma, bridge_card, sum_product]
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ s : Fin N, countKernel n (r, 0) (0, s))]
  apply sum_congr rfl
  intro r hr
  rw [Fin.sum_univ_eq_sum_range (fun s => countKernel n (r, 0) (0, s))]

theorem trip_weight (n N : ℕ) :
    (∑ p ∈ (range N) ×ˢ (range N),
      (1 / (4 : ℝ) ^ (p.1 + 2)) * weightKernel n (p.1, 0) (0, p.2) * (1 / (2 : ℝ) ^ (p.2 + 2))) =
      (Fintype.card (Trip n N) : ℝ) / (2 : ℝ) ^ (6 * (n + 1)) := by
  simp only [weightedTerm_eq, trip_card, Nat.cast_sum, sum_div]

end A361190Bridge

namespace A361190Bridge
open Finset A361190Block

theorem listTrueCount {length : ℕ} (w : Fin length → Bool) :
    (List.ofFn w).count true = (Finset.univ.filter (fun i => w i = true)).card := by
  induction length with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, Finset.card_filter, Fin.sum_univ_succ]
    rw [List.count_cons, ih]
    rw [Finset.card_filter]
    simp [Nat.add_comm]

theorem binaryCountTotal (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp <;> omega

abbrev Segment (x y : ℕ × ℕ) :=
  { word : List Bool // (x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2) ∧
      word.count true = y.1+1-x.1 ∧ word.count false = x.2+2-y.2 }

private theorem ofFn_getCast {N : ℕ} (w : List Bool) (h : w.length = N) :
    List.ofFn (fun i : Fin N => w.get (Fin.cast h.symm i)) = w := by
  subst N
  exact List.ofFn_get w

private def decodeSegment (x y : ℕ × ℕ) (b : Block x y) : Segment x y := by
  refine ⟨List.ofFn b.1, b.2.1, (listTrueCount _).trans b.2.2, ?_⟩
  have htotal := binaryCountTotal (List.ofFn b.1)
  rw [List.length_ofFn, listTrueCount, b.2.2] at htotal
  omega

private def encodeSegment (x y : ℕ × ℕ) (b : Segment x y) : Block x y := by
  have hlen : b.1.length = (y.1 + 1 - x.1) + (x.2 + 2 - y.2) := by
    rw [← binaryCountTotal b.1, b.2.2.1, b.2.2.2]
  refine ⟨fun i => b.1.get (Fin.cast hlen.symm i), b.2.1, ?_⟩
  have hcount := listTrueCount (fun i => b.1.get (Fin.cast hlen.symm i))
  rw [ofFn_getCast _ hlen] at hcount
  exact hcount.symm.trans b.2.2.1

noncomputable def segmentEquiv (x y : ℕ × ℕ) : Block x y ≃ Segment x y where
  toFun := decodeSegment x y
  invFun := encodeSegment x y
  left_inv b := by
    apply Subtype.ext
    apply List.ofFn_injective
    change List.ofFn (fun i => (List.ofFn b.1).get (Fin.cast _ i)) = List.ofFn b.1
    exact ofFn_getCast _ List.length_ofFn
  right_inv b := by
    apply Subtype.ext
    have hlen : b.1.length = (y.1 + 1 - x.1) + (x.2 + 2 - y.2) := by
      rw [← binaryCountTotal b.1, b.2.2.1, b.2.2.2]
    change List.ofFn (fun i => b.1.get (Fin.cast hlen.symm i)) = b.1
    exact ofFn_getCast _ hlen

end A361190Bridge

namespace A361190Bridge

def advance (x : ℕ × ℕ) (w : List Bool) : ℕ × ℕ :=
  (x.1 + w.count true - 1, x.2 + 2 - w.count false)

def admissible (x : ℕ × ℕ) (w : List Bool) : Prop :=
  1 ≤ x.1 + w.count true ∧ w.count false ≤ x.2 + 2

theorem segment_iff (x y : ℕ × ℕ) (w : List Bool) :
    ((x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2) ∧
      w.count true = y.1+1-x.1 ∧ w.count false = x.2+2-y.2) ↔
    admissible x w ∧ advance x w = y := by
  simp only [admissible, advance, Prod.ext_iff]
  omega

def ValidSegments : (ℕ × ℕ) → (ℕ × ℕ) → List (List Bool) → Prop
  | x, y, [] => x = y
  | x, y, w :: ws => admissible x w ∧ ValidSegments (advance x w) y ws

theorem firstBound (x y : ℕ × ℕ) (ws : List (List Bool)) (h : ValidSegments x y ws) :
    x.1 ≤ y.1 + ws.length := by
  induction ws generalizing x with
  | nil =>
    change x = y at h
    simp [h]
  | cons w ws ih =>
    exact (show x.1 ≤ (advance x w).1 + 1 by dsimp [advance]; omega).trans
      (by have ht := ih _ h.2; simp only [List.length_cons]; omega)

theorem secondBound (x y : ℕ × ℕ) (ws : List (List Bool)) (h : ValidSegments x y ws) :
    y.2 ≤ x.2 + 2 * ws.length := by
  induction ws generalizing x with
  | nil =>
    change x = y at h
    simp [h]
  | cons w ws ih =>
    have ht := ih _ h.2
    have hb : (advance x w).2 ≤ x.2 + 2 := by simp [advance]
    simp only [List.length_cons]
    omega

abbrev CertifiedSegments (n : ℕ) (x y : ℕ × ℕ) :=
  { ws : List (List Bool) // ws.length = n ∧ ValidSegments x y ws }

noncomputable def bridgeDecode : (n : ℕ) → (x y : ℕ × ℕ) → Bridge n x y → CertifiedSegments n x y
  | 0, x, y, b => ⟨[], rfl, b.2⟩
  | n + 1, x, y, ⟨i, j, b, tail⟩ => by
    let head := segmentEquiv x (i, j) b
    let rest := bridgeDecode n (i, j) y tail
    have hb := (segment_iff x (i, j) head.1).mp head.2
    refine ⟨head.1 :: rest.1, ?_, ?_⟩
    · simp [rest.2.1]
    · exact ⟨hb.1, hb.2.symm ▸ rest.2.2⟩

end A361190Bridge

namespace A361190Bridge

noncomputable def bridgeEncode :
    (n : ℕ) → (x y : ℕ × ℕ) → CertifiedSegments n x y → Bridge n x y
  | 0, x, y, ⟨ws, hlen, hvalid⟩ => by
    have hz := List.length_eq_zero_iff.mp hlen
    subst ws
    exact ⟨(), hvalid⟩
  | n + 1, x, y, ⟨[], hlen, _⟩ => False.elim (by simp at hlen)
  | n + 1, x, y, ⟨w :: ws, hlen, hvalid⟩ => by
    have ht : ws.length = n := by simpa using hlen
    let z := advance x w
    have hz := hvalid.2
    have hb1 := firstBound z y ws hz
    have hb2 : z.2 < x.2 + 3 := by
      have hh : z.2 ≤ x.2 + 2 := by simp [z, advance]
      omega
    let i : Fin (y.1 + n + 1) := ⟨z.1, by omega⟩
    let j : Fin (x.2 + 3) := ⟨z.2, hb2⟩
    have hij : (i.val, j.val) = z := rfl
    let head : Segment x (i, j) :=
      ⟨w, (segment_iff x (i, j) w).2 ⟨hvalid.1, hij.symm⟩⟩
    exact ⟨i, j, (segmentEquiv x (i, j)).symm head, bridgeEncode n (i, j) y ⟨ws, ht, hij.symm ▸ hz⟩⟩

theorem bridgeDecode_encode (n : ℕ) (x y : ℕ × ℕ) (b : CertifiedSegments n x y) :
    bridgeDecode n x y (bridgeEncode n x y b) = b := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨ws, hlen, hvalid⟩ := b
    have hz := List.length_eq_zero_iff.mp hlen
    subst ws
    rfl
  | succ n ih =>
    obtain ⟨ws, hlen, hvalid⟩ := b
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      apply Subtype.ext
      simp only [bridgeEncode, bridgeDecode, Equiv.apply_symm_apply, ih]

theorem bridgeDecode_injective (n : ℕ) (x y : ℕ × ℕ) :
    Function.Injective (bridgeDecode n x y) := by
  induction n generalizing x y with
  | zero =>
    intro a b hab
    apply Subtype.ext
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro a b hab
    rcases a with ⟨i, j, a, as⟩
    rcases b with ⟨u, v, b, bs⟩
    let aSeg := segmentEquiv x (i, j) a
    let bSeg := segmentEquiv x (u, v) b
    have eqv := congrArg Subtype.val hab
    change aSeg.1 :: (bridgeDecode n (i, j) y as).1 =
      bSeg.1 :: (bridgeDecode n (u, v) y bs).1 at eqv
    obtain ⟨eh, et⟩ := List.cons.inj eqv
    have ha := ((segment_iff x (i, j) aSeg.1).mp aSeg.2).2
    have hb := ((segment_iff x (u, v) bSeg.1).mp bSeg.2).2
    rw [eh] at ha
    have hz := ha.symm.trans hb
    have heq1 : i = u := Fin.ext (congrArg Prod.fst hz)
    have heq2 : j = v := Fin.ext (congrArg Prod.snd hz)
    subst u
    subst v
    have hhead : a = b := (segmentEquiv x (i, j)).injective (Subtype.ext eh)
    have htail : as = bs := ih (i, j) y (Subtype.ext et)
    rw [hhead, htail]

end A361190Bridge

namespace A361190Geometry
open A361190Block A361190Bridge

abbrev Point := ℤ × ℤ

/-- Original coordinates (x, y) become the two slacks (y, x - y). -/
def slackStep (step : Fin 3) : Point := ![(1, 0), (-1, 2), (0, -1)] step

def endAt (p : Point) (w : List (Fin 3)) : Point := p + (w.map slackStep).sum

def cone (p : Point) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2

def good (p : Point) (w : List (Fin 3)) : Prop :=
  ∀ k ≤ w.length, cone (endAt p (w.take k))

theorem endAppend (p : Point) (u v : List (Fin 3)) :
    endAt p (u ++ v) = endAt (endAt p u) v := by
  simp [endAt, add_assoc]

theorem goodAppend (p : Point) (u v : List (Fin 3)) :
    good p (u ++ v) ↔ good p u ∧ good (endAt p u) v := by
  constructor
  · intro h
    constructor
    · intro k hk
      simpa only [List.take_append_of_le_length hk] using
        h k (by simp [List.length_append]; omega)
    · intro k hk
      have h' := h (u.length + k) (by simp [List.length_append, hk])
      rwa [List.take_length_add_append, endAppend] at h'
  · rintro ⟨hu, hv⟩ k hk
    by_cases h : k ≤ u.length
    · rw [List.take_append_of_le_length h]
      exact hu k h
    · have h' := hv (k - u.length) (by simp only [List.length_append] at hk; omega)
      rw [show k = u.length + (k - u.length) by omega, List.take_length_add_append, endAppend]
      exact h'

theorem goodSingleton (p : Point) (step : Fin 3) :
    good p [step] ↔ cone p ∧ cone (endAt p [step]) := by
  constructor
  · intro h
    exact ⟨by simpa [endAt] using h 0 (by simp), by simpa using h 1 (by simp)⟩
  · rintro ⟨h0, h1⟩ k hk
    simp only [List.length_singleton] at hk
    interval_cases k
    · simpa [endAt] using h0
    · simpa using h1

def encodeStep (b : Bool) : Fin 3 := if b then 0 else 2

def decodeStep (step : Fin 3) : Bool := step == 0

theorem noDown (word : List Bool) : (1 : Fin 3) ∉ word.map encodeStep := by
  intro h
  obtain ⟨b, _, he⟩ := List.mem_map.mp h
  cases b <;> simp [encodeStep] at he

theorem encode_decode (word : List (Fin 3)) (h : (1 : Fin 3) ∉ word) :
    (word.map decodeStep).map encodeStep = word := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id word]
  apply List.map_congr_left
  intro step hs
  fin_cases step <;> simp_all [encodeStep, decodeStep]

theorem decode_encode (word : List Bool) : (word.map encodeStep).map decodeStep = word := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id word]
  apply List.map_congr_left
  intro b hb
  cases b <;> simp [encodeStep, decodeStep]

theorem endAsCounts (p : Point) (w : List Bool) :
    endAt p (w.map encodeStep) = (p.1 + w.count true, p.2 - w.count false) := by
  induction w generalizing p with
  | nil => simp [endAt]
  | cons b w ih =>
    have he : endAt p ((b :: w).map encodeStep) =
        endAt (endAt p [encodeStep b]) (w.map encodeStep) := by
      simpa only [List.map_cons, List.singleton_append] using endAppend p [encodeStep b] (w.map encodeStep)
    rw [he, ih]
    cases b <;> apply Prod.ext <;> simp [endAt, encodeStep, slackStep, Nat.cast_add] <;> omega

def embedded (x : ℕ × ℕ) : Point := (x.1, (x.2 : ℤ) + 2)

theorem goodBinary (p : Point) (w : List Bool) :
    good p (w.map encodeStep) ↔ 0 ≤ p.1 ∧ (w.count false : ℤ) ≤ p.2 := by
  constructor
  · intro h
    have hstart := h 0 (Nat.zero_le _)
    have hlast := h (w.map encodeStep).length le_rfl
    rw [List.take_length, endAsCounts] at hlast
    exact ⟨by simpa [endAt, cone] using hstart.1, by have := hlast.2; dsimp at this; omega⟩
  · rintro ⟨h1, h2⟩ k _
    rw [← List.map_take, endAsCounts]
    have hcount := (List.take_prefix k w).count_le false
    constructor <;> dsimp <;> omega

theorem endEmbedded (x : ℕ × ℕ) (w : List Bool) (hx : admissible x w) :
    endAt (embedded x) (w.map encodeStep ++ [1]) = embedded (advance x w) := by
  rw [endAppend, endAsCounts]
  obtain ⟨hu, hv⟩ := hx
  apply Prod.ext <;> simp [endAt, slackStep, embedded, advance] <;> omega

theorem goodEmbedded (x : ℕ × ℕ) (w : List Bool) :
    good (embedded x) (w.map encodeStep ++ [1]) ↔ admissible x w := by
  rw [goodAppend, goodBinary, goodSingleton, endAsCounts]
  change ((0 : ℤ) ≤ x.1 ∧ (w.count false : ℤ) ≤ (x.2 : ℤ) + 2) ∧
    (((0 : ℤ) ≤ (x.1 : ℤ) + w.count true ∧ (0 : ℤ) ≤ (x.2 : ℤ) + 2 - w.count false) ∧
      ((0 : ℤ) ≤ (x.1 : ℤ) + w.count true + (-1) ∧
        (0 : ℤ) ≤ (x.2 : ℤ) + 2 - w.count false + 2)) ↔
    1 ≤ x.1 + w.count true ∧ w.count false ≤ x.2 + 2
  omega

def flatten : List (List Bool) → List (Fin 3)
  | [] => []
  | w :: ws => w.map encodeStep ++ [1] ++ flatten ws

theorem embedded_injective : Function.Injective embedded := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext <;> simp [embedded] at h1 h2 <;> omega

theorem embeddedChain (x y : ℕ × ℕ) (blocks : List (List Bool)) :
    ValidSegments x y blocks ↔
      good (embedded x) (flatten blocks) ∧ endAt (embedded x) (flatten blocks) = embedded y := by
  induction blocks generalizing x with
  | nil =>
    change x = y ↔ good (embedded x) [] ∧ endAt (embedded x) [] = embedded y
    have hgood : good (embedded x) [] := by intro k hk; simp [endAt, cone, embedded]; omega
    simp only [hgood, true_and, endAt, List.map_nil, List.sum_nil, add_zero]
    exact embedded_injective.eq_iff.symm
  | cons w ws ih =>
    simp only [ValidSegments, flatten]
    rw [goodAppend _ (w.map encodeStep ++ [1]) (flatten ws),
      endAppend _ (w.map encodeStep ++ [1]) (flatten ws)]
    rw [goodEmbedded]
    constructor
    · rintro ⟨hw, hr⟩
      obtain ⟨hg, he⟩ := (ih (advance x w)).1 hr
      exact ⟨⟨hw, endEmbedded x w hw |>.symm ▸ hg⟩, by rw [endEmbedded _ _ hw, he]⟩
    · rintro ⟨⟨hw, hg⟩, he⟩
      rw [endEmbedded _ _ hw] at hg he
      exact ⟨hw, (ih (advance x w)).2 ⟨hg, he⟩⟩

theorem splitFlatten (blocks : List (List Bool)) (last : List Bool) :
    ((flatten blocks) ++ last.map encodeStep).splitOn 1 =
      blocks.map (List.map encodeStep) ++ [last.map encodeStep] := by
  induction blocks with
  | nil => simp [flatten, List.splitOn_eq_singleton (noDown last)]
  | cons w ws ih =>
    rw [flatten, List.append_assoc (w.map encodeStep ++ [1]) (flatten ws),
      List.append_assoc (w.map encodeStep) [1], List.singleton_append,
      List.splitOn_append_cons_self_of_not_mem (noDown w), ih]
    rfl

end A361190Geometry

namespace A361190Geometry

open A361190Bridge

theorem chainEndpoint (x : ℕ × ℕ) (blocks : List (List Bool))
    (h : good (embedded x) (flatten blocks)) :
    ∃ y, ValidSegments x y blocks ∧ endAt (embedded x) (flatten blocks) = embedded y := by
  induction blocks generalizing x with
  | nil => exact ⟨x, rfl, by simp [flatten, endAt]⟩
  | cons w ws ih =>
    have hg := (goodAppend _ (w.map encodeStep ++ [1]) (flatten ws)).mp h
    have hw := (goodEmbedded x w).1 hg.1
    have hz := endEmbedded x w hw
    have hg' := hg.2
    rw [hz] at hg'
    obtain ⟨y, hy, he⟩ := ih (advance x w) hg'
    refine ⟨y, ⟨hw, hy⟩, ?_⟩
    rw [flatten, endAppend _ (w.map encodeStep ++ [1]) (flatten ws), hz, he]

theorem countDownFlatten (blocks : List (List Bool)) :
    (flatten blocks).count 1 = blocks.length := by
  induction blocks with
  | nil => rfl
  | cons w ws ih =>
    have hzero : (w.map encodeStep).count 1 = 0 := List.count_eq_zero_of_not_mem (noDown w)
    simp [flatten, List.count_append, hzero, ih]

theorem blockIsPureTrue (w : List Bool) (h : w.count false = 0) :
    w = List.replicate w.length true := by
  apply List.eq_replicate_of_mem
  intro b hb
  cases b
  · exact (List.count_eq_zero.mp h hb).elim
  · rfl

theorem blockIsPureFalse (w : List Bool) (h : w.count true = 0) :
    w = List.replicate w.length false := by
  apply List.eq_replicate_of_mem
  intro b hb
  cases b
  · rfl
  · exact (List.count_eq_zero.mp h hb).elim

theorem enterGeometry (r : ℕ) :
    good 0 ((List.replicate (r+1) true).map encodeStep ++ [1]) ∧
      endAt 0 ((List.replicate (r+1) true).map encodeStep ++ [1]) = embedded (r,0) := by
  rw [goodAppend 0 _ [1], endAppend 0 _ [1], goodBinary, goodSingleton, endAsCounts]
  simp [cone, endAt, embedded, slackStep, List.count_replicate, Nat.cast_add]
  omega

theorem exitGeometry (s : ℕ) :
    good (embedded (0,s)) ((List.replicate (s+2) false).map encodeStep) ∧
      endAt (embedded (0,s)) ((List.replicate (s+2) false).map encodeStep) = 0 := by
  rw [goodBinary, endAsCounts]
  simp [embedded, List.count_replicate, Nat.cast_add]

def completeWord (r s : ℕ) (blocks : List (List Bool)) :=
  ((List.replicate (r+1) true).map encodeStep ++ [1]) ++
    flatten blocks ++ (List.replicate (s+2) false).map encodeStep

theorem completeGood (r s : ℕ) (blocks : List (List Bool))
    (hb : ValidSegments (r,0) (0,s) blocks) :
    good 0 (completeWord r s blocks) ∧ endAt 0 (completeWord r s blocks) = 0 := by
  obtain ⟨hi, hie⟩ := enterGeometry r
  obtain ⟨hm, hme⟩ := (embeddedChain (r,0) (0,s) blocks).1 hb
  obtain ⟨ho, hoe⟩ := exitGeometry s
  have hc := (goodAppend 0 ((List.replicate (r+1) true).map encodeStep ++ [1]) (flatten blocks)).2
    ⟨hi, hie.symm ▸ hm⟩
  have he : endAt 0 (((List.replicate (r+1) true).map encodeStep ++ [1]) ++ flatten blocks) =
      embedded (0,s) := by
    rw [endAppend, hie, hme]
  refine ⟨(goodAppend _ _ _).2 ⟨hc, he.symm ▸ ho⟩, ?_⟩
  rw [completeWord, endAppend _ (((List.replicate (r+1) true).map encodeStep ++ [1]) ++ flatten blocks), he, hoe]

theorem completeDownCount (r s : ℕ) (blocks : List (List Bool)) :
    (completeWord r s blocks).count 1 = blocks.length + 1 := by
  have h1 := List.count_eq_zero_of_not_mem (noDown (List.replicate (r+1) true))
  have h2 := List.count_eq_zero_of_not_mem (noDown (List.replicate (s+2) false))
  simp only [completeWord, List.count_append, h1, h2, countDownFlatten]
  simp [Nat.add_comm]

theorem splitComplete (r s : ℕ) (blocks : List (List Bool)) :
    (completeWord r s blocks).splitOn 1 =
      (List.replicate (r+1) true).map encodeStep ::
        (blocks.map (List.map encodeStep) ++ [(List.replicate (s+2) false).map encodeStep]) := by
  unfold completeWord
  rw [List.append_assoc ((List.replicate (r+1) true).map encodeStep ++ [1]),
    List.append_assoc ((List.replicate (r+1) true).map encodeStep) [1],
    List.singleton_append, List.splitOn_append_cons_self_of_not_mem (noDown _), splitFlatten]

end A361190Geometry

namespace A361190Geometry

theorem closedSlackCounts (w : List (Fin 3)) (hw : endAt 0 w = 0) :
    w.length = 4 * w.count 1 := by
  have c (v : List (Fin 3)) :
      v.count 0 + v.count 1 + v.count 2 = v.length ∧
      ((v.map slackStep).sum).1 = (v.count 0 : ℤ) - v.count 1 ∧
      ((v.map slackStep).sum).2 = 2 * (v.count 1 : ℤ) - v.count 2 := by
    induction v with
    | nil => simp
    | cons step v ih =>
      fin_cases step <;> simp [slackStep, Nat.cast_add, Prod.fst_add, Prod.snd_add] <;> omega
  obtain ⟨hlen, h1, h2⟩ := c w
  have hz : (w.map slackStep).sum = 0 := by simpa [endAt] using hw
  rw [hz] at h1 h2
  simp at h1 h2
  omega

theorem sumTakeOfFn {A : Type*} [AddCommMonoid A] {L : ℕ} (g : Fin L → A) (k : ℕ) :
    ((List.ofFn g).take k).sum = ∑ i : Fin L, if (i : ℕ) < k then g i else 0 := by
  induction L generalizing k with
  | zero => simp
  | succ L ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.ofFn_succ, List.take_succ_cons, List.sum_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, if_true, Fin.val_succ, Nat.succ_lt_succ_iff]
      rw [ih]

end A361190Geometry

namespace A361190Geometry
open A361190Block A361190Bridge

theorem splitRaw (first last : List Bool) (blocks : List (List Bool)) :
    ((((first.map encodeStep ++ [1]) ++ flatten blocks) ++ last.map encodeStep).splitOn 1) =
      first.map encodeStep :: (blocks.map (List.map encodeStep) ++ [last.map encodeStep]) := by
  rw [List.append_assoc (first.map encodeStep ++ [1]) (flatten blocks),
    List.append_assoc (first.map encodeStep) [1], List.singleton_append,
    List.splitOn_append_cons_self_of_not_mem (noDown first), splitFlatten]

theorem enterNecessary (word : List Bool) (h : good 0 (word.map encodeStep ++ [1])) :
    word = List.replicate (word.count true - 1 + 1) true := by
  rw [goodAppend 0 _ [1], goodBinary, goodSingleton, endAsCounts] at h
  have hwest : word.count false = 0 := by have hh := h.1.2; dsimp at hh; omega
  have hdown : (0 : ℤ) ≤ (word.count true : ℤ) - 1 := by
    simpa [cone, endAt, slackStep, sub_eq_add_neg] using h.2.2.1
  have hlen := binaryCountTotal word
  calc
    word = List.replicate word.length true := blockIsPureTrue word hwest
    _ = _ := by congr 1; omega

theorem exitNecessary (z : ℕ × ℕ) (word : List Bool)
    (h : endAt (embedded z) (word.map encodeStep) = 0) :
    z.1 = 0 ∧ word = List.replicate (z.2 + 2) false := by
  rw [endAsCounts] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp [embedded] at hx hy
  have ht : word.count true = 0 := by omega
  refine ⟨by omega, (blockIsPureFalse word ht).trans ?_⟩
  have hlen := binaryCountTotal word
  congr 1
  omega

theorem complete_unique {r s r' s' : ℕ} {blocks blocks' : List (List Bool)}
    (h : completeWord r s blocks = completeWord r' s' blocks') :
    r = r' ∧ s = s' ∧ blocks = blocks' := by
  have he := congrArg (fun w : List (Fin 3) => w.splitOn 1) h
  rw [splitComplete, splitComplete] at he
  obtain ⟨hf, hr⟩ := List.cons.inj he
  have hf' := congrArg List.length hf
  have hr' := congrArg List.length hr
  simp only [List.length_map, List.length_replicate, List.length_append, List.length_singleton] at hf' hr'
  have ⟨hb, hs⟩ := List.append_inj hr (by simpa using hr')
  have hs' := congrArg (fun w : List (List (Fin 3)) => w.head?.map List.length) hs
  simp at hs'
  refine ⟨by omega, by omega, ?_⟩
  apply List.map_injective_iff.mpr _ hb
  intro v v' hv
  simpa only [decode_encode] using congrArg (List.map decodeStep) hv

/-- Cut an excursion at the southeast steps. Its first block is all northeast
and its last block is all west. -/
theorem complete_exists (word : List (Fin 3)) (n : ℕ)
    (hcount : word.count 1 = n + 1) (hg : good 0 word) (he : endAt 0 word = 0) :
    ∃ r s blocks, blocks.length = n ∧
      ValidSegments (r, 0) (0, s) blocks ∧ completeWord r s blocks = word := by
  have hlen := (splitOnLength word).trans (by rw [hcount])
  obtain ⟨first, tail, hparts⟩ : ∃ first tail, word.splitOn 1 = first :: tail := by
    cases eq : word.splitOn 1 with
    | nil => simp [eq] at hlen
    | cons f t => exact ⟨f, t, rfl⟩
  have htail : tail ≠ [] := by
    intro ht
    simp [hparts, ht] at hlen
  let last := tail.getLast htail
  let middle := tail.dropLast
  have hcut : word.splitOn 1 = first :: (middle ++ [last]) := by
    rw [List.dropLast_append_getLast htail]; try exact hparts
  have hsafe := splitOnNoDown word
  rw [hcut] at hsafe
  let firstB := first.map decodeStep
  let lastB := last.map decodeStep
  let blocks := middle.map (List.map decodeStep)
  have hf : firstB.map encodeStep = first :=
    encode_decode first (hsafe first (by simp))
  have hl : lastB.map encodeStep = last :=
    encode_decode last (hsafe last (by simp))
  have hm : blocks.map (List.map encodeStep) = middle := by
    unfold blocks
    rw [List.map_map]
    conv_rhs => rw [← List.map_id middle]
    apply List.map_congr_left
    intro b hb
    exact encode_decode b (hsafe b (by simp [hb]))
  have hraw : ((firstB.map encodeStep ++ [1]) ++ flatten blocks) ++ lastB.map encodeStep = word := by
    have hs : (((firstB.map encodeStep ++ [1]) ++ flatten blocks) ++ lastB.map encodeStep).splitOn 1 =
        word.splitOn 1 := by rw [splitRaw, hf, hl, hm, hcut]
    simpa only [List.intercalate_splitOn] using congrArg (List.intercalate [(1 : Fin 3)]) hs
  rw [← hraw] at hg he
  have ⟨hgInit, hgLast⟩ := (goodAppend _ _ _).1 hg
  have ⟨hgFirst, hgRest⟩ := (goodAppend _ _ _).1 hgInit
  let r := firstB.count true - 1
  have hfirst := enterNecessary firstB hgFirst
  have henter := (enterGeometry r).2
  rw [hfirst] at hgRest
  rw [henter] at hgRest
  obtain ⟨z, hzvalid, hz⟩ := chainEndpoint (r, 0) blocks hgRest
  rw [endAppend _ ((firstB.map encodeStep ++ [1]) ++ flatten blocks),
    endAppend _ (firstB.map encodeStep ++ [1]), hfirst, henter, hz] at he
  obtain ⟨hz0, hlast⟩ := exitNecessary z lastB he
  let s := z.2
  refine ⟨r, s, blocks, ?_, ?_, ?_⟩
  · rw [hcut] at hlen
    simp [List.length_append] at hlen
    simpa [blocks] using hlen
  · have eq_z : z = (0, s) := Prod.ext hz0 rfl
    rw [eq_z] at hzvalid
    exact hzvalid
  · rw [hfirst, hlast] at hraw
    exact hraw

end A361190Geometry

namespace A361190Geometry
open A361190Bridge

abbrev Closed (n : ℕ) :=
  { word : List (Fin 3) // word.count 1 = n + 1 ∧ good 0 word ∧ endAt 0 word = 0 }

noncomputable def tripToClosed (n N : ℕ) (trip : Trip n N) : Closed n := by
  let r := trip.1.val
  let s := trip.2.1.val
  let cert := bridgeDecode n (r, 0) (0, s) trip.2.2
  exact ⟨completeWord r s cert.1, (completeDownCount r s cert.1).trans (congrArg (· + 1) cert.2.1),
    completeGood r s cert.1 cert.2.2⟩

theorem tripToClosed_bijective (n N : ℕ) (hN : 2 * n + 1 ≤ N) :
    Function.Bijective (tripToClosed n N) := by
  constructor
  · intro a b hab
    rcases a with ⟨r, s, a⟩
    rcases b with ⟨u, v, b⟩
    have h := congrArg Subtype.val hab
    change completeWord r s (bridgeDecode n (r, 0) (0, s) a).1 =
      completeWord u v (bridgeDecode n (u, 0) (0, v) b).1 at h
    obtain ⟨hr, hs, he⟩ := complete_unique h
    have er : r = u := Fin.ext hr
    have es : s = v := Fin.ext hs
    subst u
    subst v
    have e := bridgeDecode_injective n (r, 0) (0, s) (Subtype.ext he)
    rw [e]
  · intro w
    obtain ⟨r, s, blocks, hn, hb, he⟩ := complete_exists w.1 n w.2.1 w.2.2.1 w.2.2.2
    have hr := firstBound (r, 0) (0, s) blocks hb
    have hs := secondBound (r, 0) (0, s) blocks hb
    let r' : Fin N := ⟨r, by dsimp at hr; omega⟩
    let s' : Fin N := ⟨s, by dsimp at hs; omega⟩
    let v : CertifiedSegments n (r, 0) (0, s) := ⟨blocks, hn, hb⟩
    refine ⟨⟨r', s', bridgeEncode n (r, 0) (0, s) v⟩, ?_⟩
    apply Subtype.ext
    change completeWord r s (bridgeDecode n (r, 0) (0, s)
      (bridgeEncode n (r, 0) (0, s) v)).1 = w.1
    rw [bridgeDecode_encode]
    exact he

noncomputable def tripEquiv (n N : ℕ) (hN : 2 * n + 1 ≤ N) :
    Trip n N ≃ Closed n := Equiv.ofBijective (tripToClosed n N) (tripToClosed_bijective n N hN)

end A361190Geometry

namespace A361190Geometry
open A361190Bridge A361190Normalization OMA.S_oeis_a361190

def toSlack : Point →+ Point where
  toFun p := (p.2, p.1 - p.2)
  map_zero' := rfl
  map_add' p q := by
    apply Prod.ext
    · rfl
    · change p.1 + q.1 - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2)
      ring

theorem slack_injective : Function.Injective toSlack := by
  intro p q hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg Prod.snd hp
  change p.2 = q.2 at h1
  change p.1 - p.2 = q.1 - q.2 at h2
  exact Prod.ext (by omega) h1

theorem slackPos {L : ℕ} (w : Fin L → Fin 3) (k : ℕ) :
    endAt 0 ((List.ofFn w).take k) = toSlack (pos w k) := by
  simp only [endAt, zero_add, List.map_take, List.map_ofFn, sumTakeOfFn, pos, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hk : (i : ℕ) < k
  · simp only [hk, if_true]
    change slackStep (w i) = toSlack (step (w i))
    generalize w i = z
    fin_cases z <;> rfl
  · simp only [hk, if_false, map_zero]

theorem canonicalGeometry {L : ℕ} (w : Fin L → Fin 3) :
    ((∀ k ≤ L, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧ pos w L = 0) ↔
      good 0 (List.ofFn w) ∧ endAt 0 (List.ofFn w) = 0 := by
  have hend : endAt 0 (List.ofFn w) = toSlack (pos w L) := by
    have ht : (List.ofFn w).take L = List.ofFn w :=
      List.take_of_length_le (by simp)
    rw [← ht]
    exact slackPos w L
  have hcone (k : ℕ) : cone (endAt 0 ((List.ofFn w).take k)) ↔
      0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1 := by
    rw [slackPos w k]
    change (0 ≤ (pos w k).2 ∧ 0 ≤ (pos w k).1 - (pos w k).2) ↔ _
    rw [sub_nonneg]
  constructor
  · rintro ⟨h, hend0⟩
    refine ⟨fun k hk => (hcone k).2 (h k (by simpa using hk)), ?_⟩
    rw [hend, hend0, map_zero]
  · rintro ⟨h, hend0⟩
    refine ⟨fun k hk => (hcone k).1 (h k (by simpa using hk)), slack_injective ?_⟩
    rw [map_zero, ← hend, hend0]

abbrev Exact (n : ℕ) :=
  { w : Fin (4 * (n + 1)) → Fin 3 //
    (∀ k ≤ 4 * (n + 1), 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧
      pos w (4 * (n + 1)) = 0 }

theorem exactCard (n : ℕ) : Fintype.card (Exact n) = a (n + 1) := by
  rw [Fintype.card_subtype]
  rfl

def exactToClosed (n : ℕ) (w : Exact n) : Closed n := by
  have h := (canonicalGeometry w.1).1 w.2
  have hlen := closedSlackCounts (List.ofFn w.1) h.2
  rw [List.length_ofFn] at hlen
  exact ⟨List.ofFn w.1, by omega, h⟩

theorem exactToClosed_bijective (n : ℕ) : Function.Bijective (exactToClosed n) := by
  constructor
  · intro u v huv
    exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val huv))
  · intro w
    have hlen : w.1.length = 4 * (n + 1) := by
      rw [closedSlackCounts w.1 w.2.2.2, w.2.1]
    let f (i : Fin (4 * (n + 1))) := w.1.get (Fin.cast hlen.symm i)
    have hf : List.ofFn f = w.1 := by
      dsimp [f]
      generalize 4 * (n + 1) = L at hlen ⊢
      subst L
      exact List.ofFn_get w.1
    have h : good 0 (List.ofFn f) ∧ endAt 0 (List.ofFn f) = 0 := hf.symm ▸ w.2.2
    exact ⟨⟨f, (canonicalGeometry f).2 h⟩, Subtype.ext hf⟩

noncomputable def tripToExactEquiv (n N : ℕ) (hN : 2 * n + 1 ≤ N) :
    Trip n N ≃ Exact n :=
  (tripEquiv n N hN).trans (Equiv.ofBijective (exactToClosed n) (exactToClosed_bijective n)).symm

theorem exactWeight (n N : ℕ) (hN : 2 * n + 1 ≤ N) :
    (∑ p ∈ (Finset.range N) ×ˢ (Finset.range N),
      (1 / (4 : ℝ) ^ (p.1 + 2)) * weightKernel n (p.1, 0) (0, p.2) * (1 / (2 : ℝ) ^ (p.2 + 2))) =
      (a (n + 1) : ℝ) / (2 : ℝ) ^ (6 * (n + 1)) := by
  rw [trip_weight, Fintype.card_congr (tripToExactEquiv n N hN), exactCard]

end A361190Geometry

theorem OMA.solution : OMA.R_oeis_a361190_R2_H1_R1.H1 := A361190Geometry.exactWeight
