import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1

/-!
For nine-element sets of maximum 157, a certified rank-window bound forces the
second-largest element to be at least 143. The remaining search splits into
three disjoint ranges for that element.

The rank and envelope bound is adapted from the merged proof of the maximum-158
case, Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H2.R1.H1, and its
shared search infrastructure from PR #75236.
-/

-- Credit: @MasonEAX1337

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

private def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

private def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

private def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

private def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

private def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
private def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

private def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


private def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

private def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


private def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))


private theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

private theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

/-- A lower table for the first envelope layer gives the rank-182 bound. -/
theorem envelope_third_from_stage (first : ℕ → ℕ → ℕ)
    (hfirst : ∀ m b, first m b ≤ bell 7 m b (fun i _ => expand 7 i-i))
    (hfinal : 132 ≤ bell 8 182 157 first) :
    132 ≤ envelope 7 2 182 157 := by
  have h (m b : ℕ) : first m b ≤ envelope 7 1 m b := hfirst m b
  exact hfinal.trans (bell_mono 8 182 157 h)

/-- Lower tables for two envelope layers give the rank-193 bound for six free elements. -/
theorem envelope_fourth_from_stages (first second : ℕ → ℕ → ℕ)
    (hfirst : ∀ m b, first m b ≤ bell 6 m b (fun i _ => expand 6 i-i))
    (hsecond : ∀ m b, second m b ≤ bell 7 m b first)
    (hfinal : 113 ≤ bell 8 193 157 second) :
    113 ≤ envelope 6 3 193 157 := by
  have firstLower (m b : ℕ) : first m b ≤ envelope 6 1 m b := hfirst m b
  have secondLower (m b : ℕ) : second m b ≤ envelope 6 2 m b :=
    (hsecond m b).trans (bell_mono 7 m b firstLower)
  exact hfinal.trans (bell_mono 8 193 157 secondLower)

theorem bell_agrees
    (M : (ℕ → ℕ) → ℕ → ℕ → ℕ)
    (B : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ)
    (E : ℕ → ℕ → ℕ)
    (hzero : ∀ f lo, M f lo 0 = 512)
    (hsucc : ∀ f lo n, M f lo (n+1) = min (f (lo+n)) (M f lo n))
    (hE : ∀ n m, E n m = expand n m)
    (hB : ∀ n m b f, B n m b f =
      M (fun j =>
        let i := m-j
        let lo := E n i-i
        let other := max (i-j) (E n j-j)
        if lo+other ≤ b then M (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
        else 512) (m-2^n) (m/2+1-(m-2^n))) :
    ∀ n m b f, B n m b f = bell n m b f := by
  have hM (f : ℕ → ℕ) (lo n : ℕ) : M f lo n = minFrom f lo n := by
    induction n with
    | zero => exact hzero f lo
    | succ n ih => rw [hsucc, minFrom, ih]
  intro n m b f
  rw [hB]
  simp only [hM, hE, bell]

theorem envelope_third_from_view
    (B : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ) (E : ℕ → ℕ → ℕ)
    (hB : ∀ n m b f, B n m b f = bell n m b f)
    (hE : ∀ n m, E n m = expand n m)
    (first : ℕ → ℕ → ℕ)
    (hfirst : ∀ m b, first m b ≤ B 7 m b (fun i _ => E 7 i-i))
    (hfinal : 132 ≤ B 8 182 157 first) :
    132 ≤ envelope 7 2 182 157 := by
  apply envelope_third_from_stage first
  · intro m b
    simpa only [hB,hE] using hfirst m b
  · simpa only [hB] using hfinal

theorem envelope_fourth_from_view
    (B : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ) (E : ℕ → ℕ → ℕ)
    (hB : ∀ n m b f, B n m b f = bell n m b f)
    (hE : ∀ n m, E n m = expand n m)
    (first second : ℕ → ℕ → ℕ)
    (hfirst : ∀ m b, first m b ≤ B 6 m b (fun i _ => E 6 i-i))
    (hsecond : ∀ m b, second m b ≤ B 7 m b first)
    (hfinal : 113 ≤ B 8 193 157 second) :
    113 ≤ envelope 6 3 193 157 := by
  apply envelope_fourth_from_stages first second
  · intro m b
    simpa only [hB,hE] using hfirst m b
  · intro m b
    simpa only [hB] using hsecond m b
  · simpa only [hB] using hfinal

theorem envelope_fifth_from_view
    (B : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ) (E : ℕ → ℕ → ℕ)
    (hB : ∀ n m b f, B n m b f = bell n m b f)
    (hE : ∀ n m, E n m = expand n m)
    (first second third : ℕ → ℕ → ℕ)
    (hfirst : ∀ m b, first m b ≤ B 5 m b (fun i _ => E 5 i-i))
    (hsecond : ∀ m b, second m b ≤ B 6 m b first)
    (hthird : ∀ m b, third m b ≤ B 7 m b second)
    (hfinal : 92 ≤ B 8 186 157 third) :
    92 ≤ envelope 5 4 186 157 := by
  have firstLower (m b : ℕ) : first m b ≤ envelope 5 1 m b := by
    simpa only [hB,hE,envelope,Nat.add_zero,bell] using hfirst m b
  have secondLower (m b : ℕ) : second m b ≤ envelope 5 2 m b := by
    have h : second m b ≤ bell 6 m b first := by simpa only [hB] using hsecond m b
    exact h.trans (bell_mono 6 m b firstLower)
  have thirdLower (m b : ℕ) : third m b ≤ envelope 5 3 m b := by
    have h : third m b ≤ bell 7 m b second := by simpa only [hB] using hthird m b
    exact h.trans (bell_mono 7 m b secondLower)
  have h : 92 ≤ bell 8 186 157 third := by simpa only [hB] using hfinal
  exact h.trans (bell_mono 8 186 157 thirdLower)

private theorem second_largest_of_bell {N lo8 cut8 : ℕ} (hcut8 : cut8 ≤ 512)
    (hbell8 : lo8 ≤ bell 8 cut8 N (fun i _ => expand 8 i - i))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hcard : A.card = 9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ b, lo8 ≤ b ∧ b < N ∧ b ∈ A ∧ ∀ y ∈ A.erase N, y ≤ b := by
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := A.erase N
  have hc8 : U.card = 8 := by rw [card_erase_of_mem hN, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := exists_rank hsd (m := cut8) (by rw [hcard]; exact hcut8)
  let w := U.max' hne
  have hwm : w ∈ U := max'_mem U hne
  have hwA : w ∈ A := mem_of_mem_erase hwm
  have hw_lt : w < N := lt_of_le_of_ne (mem_Icc.mp (hA hwA)).2 (mem_erase.mp hwm).1
  have hP : ({N} : Finset ℕ) ∪ U = A := by rw [singleton_union, insert_erase hN]
  have hdis : Disjoint ({N} : Finset ℕ) U := disjoint_singleton_left.mpr (notMem_erase N A)
  have hh := envelope_sound {N} U hdis 8 w N hc8 le_rfl
    (fun x hx => le_max' U x hx) (le_of_lt hw_lt)
    (fun x hx => by rw [mem_singleton.mp hx]) (by rw [hP, hcard]) t N
    (by rw [hP]; exact window hsd t N)
  rw [hP, card_singleton, ht] at hh
  have hwinW := window hsd t w
  rw [ht] at hwinW
  have hlo : lo8 ≤ w := by
    have heq : envelope 8 1 cut8 N = bell 8 cut8 N (fun i _ => expand 8 i - i) := rfl
    rw [heq] at hh
    omega
  exact ⟨w, hlo, hw_lt, hwA, fun y hy => le_max' U y hy⟩

/-- Candidates with second-largest element in [143, 145]. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (b : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id →
    2 ≤ (A.filter (96 ≤ ·)).card → ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with second-largest element in [146, 148]. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (b : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    146 ≤ b → b ≤ 148 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id →
    2 ≤ (A.filter (96 ≤ ·)).card → ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with second-largest element in [149, 152]. -/
def H3 : Prop :=
  ∀ (A : Finset ℕ) (b : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    149 ≤ b → b ≤ 152 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id →
    2 ≤ (A.filter (96 ≤ ·)).card → ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id


set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 A hA hmax hrest hcard hsq hsum htwo
  by_contra hno
  obtain ⟨b, h143, hb157, hbA, htop⟩ :=
    second_largest_of_bell (N := 157) (lo8 := 143) (cut8 := 192)
      (by decide) (by decide +kernel) A hA hmax hcard hno
  have hb : b ∈ A.erase 157 := mem_erase.mpr ⟨by omega, hbA⟩
  have h152 : b ≤ 152 := hrest b hb
  rcases le_or_gt b 145 with h145 | hgt145
  · exact hno (h1 A b hA hmax hb h143 h145 htop hcard hsq hsum htwo)
  · rcases le_or_gt b 148 with h148 | hgt148
    · exact hno (h2 A b hA hmax hb (by omega) h148 htop hcard hsq hsum htwo)
    · exact hno (h3 A b hA hmax hb (by omega) h152 htop hcard hsq hsum htwo)

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1
