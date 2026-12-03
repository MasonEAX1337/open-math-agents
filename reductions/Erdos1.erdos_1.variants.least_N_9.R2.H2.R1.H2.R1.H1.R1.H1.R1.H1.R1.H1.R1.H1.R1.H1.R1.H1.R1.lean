import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Sqrt

-- Credit: @MasonEAX1337

/-!
# A finite pair verifier for second-largest element 143

This verifier ranges over the three intermediate large elements, chooses
the two remaining elements of the seven-element prefix using masks of signed
subset-sum differences, and tests both final elements using the moment lower
bound. The low-bit enumeration follows the checked maximum-158 search.
-/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- The bit at the sum of the prefix plus t records the signed difference t. -/
private def extendDiff (mask a : Nat) : Nat :=
  mask ||| (mask <<< a) ||| (mask <<< (2*a))

/-- Positive differences between the two power-of-two endpoints that are unset. -/
private def fopts (l p center mask : Nat) : Nat :=
  let band := p-l
  band ^^^ (band &&& (mask >>> center))

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
private noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

private theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

private theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

private theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
private theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

private theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- Every set bit represents a difference of subset sums, shifted by the prefix sum. -/
private def DiffSound (P : Finset ℕ) (mask : ℕ) : Prop :=
  ∀ n, mask.testBit n = true →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = P.sum id + S.sum id

private theorem diff_empty : DiffSound ∅ 1 := by
  intro n hn
  have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn
  subst n
  simp

private theorem diff_insert {P : Finset ℕ} {D a : ℕ} (h : DiffSound P D) (ha : a ∉ P) :
    DiffSound (insert a P) (extendDiff D a) := by
  intro n hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  simp only [extendDiff, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with (hb | ⟨hle,hb⟩) | ⟨hle,hb⟩
  · obtain ⟨S,hS,T,hT,hst⟩ := h n hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    rw [hs, sum_insert (fun hx => ha (hT hx))]
    change n+(a+T.sum id) = a+P.sum id+S.sum id
    omega
  · obtain ⟨S,hS,T,hT,hst⟩ := h (n-a) hb
    refine ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),?_⟩
    rw [hs]
    omega
  · obtain ⟨S,hS,T,hT,hst⟩ := h (n-2*a) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    rw [hs, sum_insert (fun hx => ha (hS hx))]
    change n+T.sum id = a+P.sum id+(a+S.sum id)
    omega

private theorem fopts_bit {lo hi center D x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : D.testBit (center+x) = false) : (fopts (2^lo) (2^hi) center D).testBit x = true := by
  unfold fopts
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, hf, Bool.and_false,
    Bool.xor_false]
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e2,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
  omega

private def maskSeq : List ℕ → ℕ
  | [] => 1
  | a :: rest => extendDiff (maskSeq rest) a

private theorem maskSeq_sound (xs : List ℕ) (h : xs.Nodup) :
    DiffSound xs.toFinset (maskSeq xs) := by
  induction xs with
  | nil => exact diff_empty
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons]
    exact diff_insert (ih hr) (by simpa using ha)

private def admissible : List ℕ → Bool
  | [] => true
  | a :: rest => admissible rest && !(maskSeq rest).testBit (rest.sum+a)

private noncomputable def anyMask (q : ℕ → Bool) (bits : ℕ) : Bool :=
  pickK (fun p seen => seen || q p.log2) 160 bits false

private theorem anyMask_complete {q : ℕ → Bool} {bits a : ℕ}
    (ha : bits.testBit a = true) (hq : q a = true) : anyMask q bits = true := by
  exact pickK_complete (q := fun p seen => seen || q p.log2) (i := a)
    (by simp) (by intro k; simp [Nat.log2_two_pow,hq]) 160 bits false ha

private def anyIn (q : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => anyIn q lo n || q (lo+n)

private theorem anyIn_complete {q : ℕ → Bool} {lo n a : ℕ}
    (hlo : lo ≤ a) (hhi : a < lo+n) (hq : q a=true) : anyIn q lo n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · simp only [anyIn, Bool.or_eq_true]
      exact Or.inr (h ▸ hq)
    · simp [anyIn,ih (by omega)]

private def lastLo (s q x : ℕ) : ℕ :=
  max 1 (max (511-(s+x)) (if 87381-(q+x^2)=0 then 0 else Nat.sqrt (87381-(q+x^2)-1)+1))

private theorem lastLo_le {s q x y : ℕ} (hy : 1 ≤ y)
    (hs : 511 ≤ s+x+y) (hq : 87381 ≤ q+x^2+y^2) : lastLo s q x ≤ y := by
  unfold lastLo
  refine max_le hy (max_le (by omega) ?_)
  split
  · omega
  · apply Nat.sqrt_lt'.mpr
    omega

private def enoughForPair (bits s q : ℕ) : Bool :=
  let top := bits.log2
  let rest := bits % 2^top
  let next := rest.log2
  !(rest == 0) && decide (511 ≤ s+top+next) && decide (87381 ≤ q+top^2+next^2)

private noncomputable def pairExists (hi F s q : ℕ) : Bool :=
  let bits := fopts 2 (2^hi) s F
  enoughForPair bits s q &&
    anyMask (fun x => !(fopts (2^lastLo s q x) (2^x) (s+x) (extendDiff F x) == 0)) bits

/-- Search one block of eight consecutive choices for the sixth-largest element. -/
private noncomputable def finishSlice (c d e k : ℕ) : Bool :=
  let fixed := [e,d,c,143,157]
  admissible fixed &&
    let F := maskSeq fixed
    let sv := 157+143+c+d+e
    let sq := 157^2+143^2+c^2+d^2+e^2
    anyMask (fun f =>
      let G := extendDiff F f
      anyMask (fun g => pairExists g (extendDiff G g) (sv+f+g) (sq+f^2+g^2))
        (fopts 2 (2^f) (sv+f) G))
      (fopts (2^(1+8*k)) (2^min e (9+8*k)) sv F)

private noncomputable def finish (c d e : ℕ) : Bool :=
  anyIn (finishSlice c d e) 0 15

namespace Certificates

/-- Search the inclusive interval of possible third-largest elements. -/
private noncomputable def survives (lo hi : ℕ) : Bool :=
  anyIn (fun c => anyIn (fun d => anyIn (finish c d) 92 (d-92)) 113 10) lo (hi+1-lo)

end Certificates

export Certificates (survives)

private theorem noDiff_of_distinct {P U : Finset ℕ} {a : ℕ}
    (hd : Erdos1.IsSumDistinctSet P 157) (hU : U ⊆ P) (ha : a ∈ P) (haU : a ∉ U) :
    ∀ S ⊆ U, ∀ T ⊆ U, a+S.sum id ≠ T.sum id := by
  intro S hS T hT heq
  have hsa : insert a S ⊆ P := insert_subset_iff.mpr ⟨ha,hS.trans hU⟩
  have ht : T ⊆ P := hT.trans hU
  have hsum : (insert a S).sum id = T.sum id := by
    rwa [sum_insert (fun h => haU (hS h))]
  have he := congrArg Subtype.val (@hd.2 ⟨insert a S,mem_powerset.mpr hsa⟩
    ⟨T,mem_powerset.mpr ht⟩ hsum)
  change insert a S = T at he
  exact haU (hT (he ▸ mem_insert_self a S))

private theorem bit_pos {P : Finset ℕ} {D a : ℕ} (hD : DiffSound P D)
    (hno : ∀ S ⊆ P, ∀ T ⊆ P, a+S.sum id ≠ T.sum id) :
    D.testBit (P.sum id+a) = false := by
  rcases Bool.eq_false_or_eq_true (D.testBit (P.sum id+a)) with h | h
  · obtain ⟨S,hS,T,hT,hst⟩ := hD _ h
    exact (hno T hT S hS (by omega)).elim
  · exact h

private theorem admissible_of_distinct {P : Finset ℕ} (hDist : Erdos1.IsSumDistinctSet P 157)
    (xs : List ℕ) (h : xs.Nodup) (hSub : xs.toFinset ⊆ P) : admissible xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons] at hSub
    obtain ⟨ha,hxs⟩ := insert_subset_iff.mp hSub
    have hsum : xs.toFinset.sum id = xs.sum := by rw [List.sum_toFinset _ hnd]; simp
    have hb := bit_pos (maskSeq_sound xs hnd)
      (noDiff_of_distinct hDist hxs ha (by simpa using hne))
    rw [hsum] at hb
    simp [admissible, ih hnd hxs, hb]

private theorem bit_neg {P : Finset ℕ} {D a : ℕ} (hD : DiffSound P D)
    (ha : a ≤ P.sum id) (hno : ∀ S ⊆ P, ∀ T ⊆ P, a+S.sum id ≠ T.sum id) :
    D.testBit (P.sum id-a) = false := by
  rcases Bool.eq_false_or_eq_true (D.testBit (P.sum id-a)) with h | h
  · obtain ⟨S,hS,T,hT,hst⟩ := hD _ h
    exact (hno S hS T hT (by omega)).elim
  · exact h

private theorem enoughForPair_of_bits {bits s q x y : ℕ}
    (bx : bits.testBit x = true) (by0 : bits.testBit y = true) (hyx : y < x)
    (hs : 511 ≤ s+x+y) (hq : 87381 ≤ q+x^2+y^2) : enoughForPair bits s q = true := by
  have hp := Nat.ge_two_pow_of_testBit bx
  have htop : x ≤ bits.log2 := (Nat.le_log2 (by have := Nat.two_pow_pos x; omega)).2 hp
  have hlow : y < bits.log2 := lt_of_lt_of_le hyx htop
  have bylow : (bits % 2^bits.log2).testBit y = true := by
    simp [Nat.testBit_mod_two_pow, hlow, by0]
  have hc := Nat.ge_two_pow_of_testBit bylow
  have hrest : bits % 2^bits.log2 ≠ 0 := by
    have := Nat.two_pow_pos y
    omega
  have hnext : y ≤ (bits % 2^bits.log2).log2 := (Nat.le_log2 hrest).2 hc
  have htop2 := Nat.pow_le_pow_left htop 2
  have hnext2 := Nat.pow_le_pow_left hnext 2
  simp [enoughForPair, hrest, show 511 ≤ s+bits.log2+(bits % 2^bits.log2).log2 by omega,
    show 87381 ≤ q+bits.log2^2+(bits % 2^bits.log2).log2^2 by omega]

private theorem pair_complete {P : Finset ℕ} {F q g x y : ℕ}
    (hF : DiffSound P F)
    (hyx : y < x) (hxg : x < g)
    (hy1 : 1 ≤ y) (hs : 511 ≤ P.sum id+x+y) (hq : 87381 ≤ q+x^2+y^2)
    (hx : ∀ S ⊆ P, ∀ T ⊆ P, x+S.sum id ≠ T.sum id)
    (hy : ∀ S ⊆ P, ∀ T ⊆ P, y+S.sum id ≠ T.sum id)
    (hplus : ∀ S ⊆ P, ∀ T ⊆ P, x+y+S.sum id ≠ T.sum id)
    (hminus : ∀ S ⊆ P, ∀ T ⊆ P, x-y+S.sum id ≠ T.sum id) :
    pairExists g F (P.sum id) q = true := by
  have hmin := lastLo_le hy1 hs hq
  have bx := bit_pos hF hx
  have by0 := bit_pos hF hy
  have hxBit := fopts_bit (show 1 ≤ x by omega) hxg bx
  have hyBit := fopts_bit hy1 (hyx.trans hxg) by0
  have henough : enoughForPair (fopts 2 (2^g) (P.sum id) F) (P.sum id) q = true :=
    enoughForPair_of_bits hxBit hyBit hyx hs hq
  unfold pairExists
  simp only [henough, Bool.true_and]
  apply anyMask_complete (a := x)
  · exact hxBit
  · have byp := bit_pos hF hplus
    have shifted : (extendDiff F x).testBit (P.sum id+x+y) = false := by
      have ep : P.sum id+x+y = P.sum id+(x+y) := by omega
      have e0 : P.sum id+x+y-x = P.sum id+y := by omega
      rw [extendDiff]
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      have hl : x ≤ P.sum id+x+y := by omega
      by_cases hm : 2*x ≤ P.sum id+x+y
      · have em : P.sum id+x+y-2*x = P.sum id-(x-y) := by omega
        have bym := bit_neg hF (show x-y ≤ P.sum id by omega) hminus
        simp only [show F.testBit (P.sum id+x+y) = false by rw [ep]; exact byp,
          hl, decide_true, Bool.true_and, e0, by0, hm, em, bym, Bool.false_or]
      · simp only [show F.testBit (P.sum id+x+y) = false by rw [ep]; exact byp,
          hl, decide_true, Bool.true_and, e0, by0, hm, decide_false, Bool.false_and, Bool.false_or]
    have claimed := fopts_bit hmin hyx shifted
    change (!(fopts (2^lastLo (P.sum id) q x) (2^x) (P.sum id+x) (extendDiff F x) == 0)) = true
    have hne : fopts (2^lastLo (P.sum id) q x) (2^x) (P.sum id+x) (extendDiff F x) ≠ 0 := by
      intro hz
      rw [hz] at claimed
      simp at claimed
    rw [Bool.eq_false_iff.mpr (fun hz => hne (beq_iff_eq.mp hz))]
    rfl


private theorem finish_complete {P : Finset ℕ} {c d e x y : ℕ}
    (hP : P ⊆ Icc 1 157) (hc7 : P.card=7) (hsub : {157,143,c,d,e} ⊆ P)
    (hc : 132 ≤ c) (hc' : c≤137) (hd : 113≤d) (hd' : d≤122)
    (he : 92≤e) (hed : e<d)
    (htop : ∀ z∈P, x<z ∧ (e<z → z=157 ∨ z=143 ∨ z=c ∨ z=d))
    (hdist : Erdos1.IsSumDistinctSet P 157)
    (hy1 : 1≤y) (hs : 511≤P.sum id+x+y) (hq : 87381≤(∑ z ∈ P,z^2)+x^2+y^2)
    (hyx : y<x)
    (hx : ∀ S⊆P,∀T⊆P,x+S.sum id≠T.sum id)
    (hy : ∀ S⊆P,∀T⊆P,y+S.sum id≠T.sum id)
    (hplus : ∀ S⊆P,∀T⊆P,x+y+S.sum id≠T.sum id)
    (hminus : ∀ S⊆P,∀T⊆P,x-y+S.sum id≠T.sum id) :
    finish c d e = true := by
  let fixed : List ℕ := [e,d,c,143,157]
  let U := fixed.toFinset
  have hfnd : fixed.Nodup := by
    dsimp [fixed]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true, Nat.reduceEqDiff, not_false_eq_true]
    omega
  have hUeq : U = {157,143,c,d,e} := by
    ext z
    simp [U,fixed, or_left_comm,or_assoc,or_comm]
  have hU : U ⊆ P := hUeq.symm ▸ hsub
  have hcU : U.card=5 := by
    rw [List.toFinset_card_of_nodup hfnd]
    rfl
  let R := P \ U
  have hR : R.card=2 := by rw [card_sdiff_of_subset hU,hc7,hcU]
  have hn : R.Nonempty := card_pos.mp (by omega)
  let f := R.max' hn
  have hfR : f∈R := max'_mem _ _
  have hRest : (R.erase f).card=1 := by rw [card_erase_of_mem hfR,hR]
  obtain ⟨g,hg⟩ := card_eq_one.mp hRest
  have hgR1 : g∈R.erase f := by simp [hg]
  have hgR := mem_of_mem_erase hgR1
  have hgf : g<f := lt_of_le_of_ne (le_max' _ _ hgR) (mem_erase.mp hgR1).1
  obtain ⟨hfP,hfU⟩ := mem_sdiff.mp hfR
  obtain ⟨hgP,hgU⟩ := mem_sdiff.mp hgR
  have hfe : f<e := by
    by_contra! h
    rcases eq_or_lt_of_le h with h | h
    · exact hfU (by simp [hUeq,h])
    · have fcase := (htop f hfP).2 h
      exact hfU (by simpa [hUeq] using (show f=157 ∨ f=143 ∨ f=c ∨ f=d ∨ f=e by tauto))
  have hef : 1≤f := (mem_Icc.mp (hP hfP)).1
  have heg : 1≤g := (mem_Icc.mp (hP hgP)).1
  have hgFU : g∉insert f U := by simp [hgf.ne,hgU]
  have hR' : insert f {g}=R := by rw [← hg,insert_erase hfR]
  have hfull : insert g (insert f U)=P := by
    calc
      insert g (insert f U) = insert f (insert g U) := insert_comm g f U
      _ = insert f {g} ∪ U := by rw [insert_union,singleton_union]
      _ = P := hR' ▸ sdiff_union_of_subset hU
  have hFUsub : insert f U ⊆ P := insert_subset_iff.mpr ⟨hfP,hU⟩
  let F := maskSeq fixed
  let G := extendDiff F f
  let D := extendDiff G g
  have hF : DiffSound U F := maskSeq_sound fixed hfnd
  have hG : DiffSound (insert f U) G := diff_insert hF hfU
  have hD : DiffSound P D := hfull ▸ diff_insert hG hgFU
  have bf := bit_pos hF (noDiff_of_distinct hdist hU hfP hfU)
  have bg := bit_pos hG (noDiff_of_distinct hdist hFUsub hgP hgFU)
  have eN : e≠157 := by omega
  have eB : e≠143 := by omega
  have eC : e≠c := by omega
  have eD : e≠d := by omega
  have dN : d≠157 := by omega
  have dB : d≠143 := by omega
  have dC : d≠c := by omega
  have cN : c≠157 := by omega
  have cB : c≠143 := by omega
  have hUeqSum : U.sum id = 157+143+c+d+e := by
    simp [U,fixed,sum_insert,eN,eB,eC,eD,dN,dB,dC,cN,cB]
    omega
  have hFUeqSum : (insert f U).sum id = (157+143+c+d+e)+f := by
    rw [sum_insert hfU,hUeqSum]
    exact Nat.add_comm _ _
  have hsumEq : P.sum id = (157+143+c+d+e)+f+g := by
    rw [←hfull, sum_insert hgFU,hFUeqSum]
    exact Nat.add_comm _ _
  rw [hUeqSum] at bf
  rw [hFUeqSum] at bg
  have hsqEq : (∑ z∈P,z^2) = (157^2+143^2+c^2+d^2+e^2)+f^2+g^2 := by
    rw [←hfull, sum_insert hgFU,sum_insert hfU]
    simp [U,fixed,sum_insert,eN,eB,eC,eD,dN,dB,dC,cN,cB]
    ring
  rw [hsqEq] at hq
  have hvalid : admissible [e,d,c,143,157] = true :=
    admissible_of_distinct hdist fixed hfnd hU
  let k := (f-1)/8
  have hk : k < 15 := by dsimp [k]; omega
  have hfl : 1+8*k ≤ f := by dsimp [k]; omega
  have hfh : f < min e (9+8*k) := by
    have ht : f < 9+8*k := by dsimp [k]; omega
    omega
  unfold finish
  apply anyIn_complete (a := k) (Nat.zero_le _) (by omega)
  unfold finishSlice
  simp only [hvalid, Bool.true_and]
  apply anyMask_complete (a := f)
  · exact fopts_bit hfl hfh bf
  apply anyMask_complete (a := g)
  · exact fopts_bit heg hgf bg
  rw [←hsumEq]
  exact pair_complete hD hyx (htop g hgP).1 hy1 hs hq hx hy hplus hminus



private theorem anyIn_false {q : ℕ → Bool} {lo n : ℕ}
    (h : ∀ a, lo ≤ a → a < lo+n → q a = false) : anyIn q lo n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [anyIn, ih (fun a ha hb => h a ha (by omega)), h (lo+n) (by omega) (by omega)]
    rfl

/-- Certificates for every fifth element and consecutive sixth-element block cover the search. -/
theorem survives_of_slices {lo hi : ℕ}
    (h : ∀ c ∈ Icc lo hi, ∀ d ∈ Icc 113 122, ∀ e ∈ Ico 92 d,
      ∀ k < 15, finishSlice c d e k = false) : survives lo hi = false := by
  unfold survives
  apply anyIn_false
  intro c hcl hch
  apply anyIn_false
  intro d hdl hdh
  apply anyIn_false
  intro e hel heh
  unfold finish
  apply anyIn_false
  intro k _ hk
  exact h c (mem_Icc.mpr ⟨hcl,by omega⟩) d (mem_Icc.mpr ⟨hdl,by omega⟩)
    e (mem_Ico.mpr ⟨hel,by omega⟩) k (by omega)


/-- Single-value certificates cover an inclusive interval of third-largest elements. -/
theorem survives_cover {lo hi : ℕ}
    (covered : ∀ c ∈ Icc lo hi, survives c c = false) : survives lo hi = false := by
  unfold survives
  apply anyIn_false
  intro c hcl hch
  cases hc : anyIn (fun d => anyIn (finish c d) 92 (d-92)) 113 10 with
  | false => rfl
  | true =>
    have yes : survives c c = true := anyIn_complete (le_refl c) (by omega) hc
    have no := covered c (mem_Icc.mpr ⟨hcl,by omega⟩)
    exact Bool.noConfusion (no.symm.trans yes)


def H1 : Prop := survives 132 133 = false

def H2 : Prop := survives 134 135 = false

def H3 : Prop := survives 136 136 = false

def H4 : Prop := survives 137 137 = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 P b c d e x y hP hc7 hsub hb hc hc' hd hd' he hed htop hdist hmin hyx hxe hx hy hplus hminus
  subst b
  obtain ⟨hy1,hs,hq⟩ := minLast_sound hmin
  have h := finish_complete hP hc7 hsub hc hc' hd hd' he hed htop hdist hy1 hs hq hyx hx hy hplus hminus
  have hds : anyIn (fun d => anyIn (finish c d) 92 (d-92)) 113 10 = true :=
    anyIn_complete hd (by omega) (anyIn_complete he (by omega) h)
  have impossible (lo hi : ℕ) (hl : lo ≤ c) (hh : c ≤ hi)
      (no : survives lo hi = false) : False :=
    Bool.noConfusion (no.symm.trans (anyIn_complete hl (by omega) hds))
  by_cases hc₁ : c ≤ 133
  · exact impossible 132 133 hc hc₁ h1
  by_cases hc₂ : c ≤ 135
  · exact impossible 134 135 (by omega) hc₂ h2
  by_cases hc₃ : c = 136
  · exact impossible 136 136 (by omega) (by omega) h3
  exact impossible 137 137 (by omega) hc' h4

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
