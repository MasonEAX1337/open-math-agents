import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Sqrt

-- Credit: @MasonEAX1337

/-!
# Exact conditions on the two remaining elements

Fix the seven largest elements of a putative maximum-157 example.
The two smallest elements, their sum, and their positive difference
must all avoid the signed subset-sum difference set of the prefix.
The required sum and square sum give a lower endpoint for the smaller
of the two. A search can therefore check an interval of eligible bits
for each choice of the larger element.
-/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset

private def Free (P : Finset ℕ) (a : ℕ) : Prop :=
  ∀ S ⊆ P, ∀ T ⊆ P, a + S.sum id ≠ T.sum id

private def minLast (P : Finset ℕ) (x : ℕ) : ℕ :=
  let q := 87381 - ((∑ z ∈ P, z^2) + x^2)
  max 1 (max (511 - (P.sum id + x)) (if q = 0 then 0 else Nat.sqrt (q-1)+1))

private theorem minLast_le {P : Finset ℕ} {x y : ℕ}
    (hy : 1 ≤ y) (hs : 511 ≤ P.sum id+x+y)
    (hq : 87381 ≤ (∑ z ∈ P, z^2)+x^2+y^2) : minLast P x ≤ y := by
  unfold minLast
  refine max_le hy (max_le (by omega) ?_)
  split
  · omega
  · rename_i h
    apply Nat.sqrt_lt'.mpr
    omega

/-- The lower endpoint certifies both moments for the last element. -/
theorem minLast_sound {P : Finset ℕ} {x y : ℕ} (h : minLast P x ≤ y) :
    1 ≤ y ∧ 511 ≤ P.sum id+x+y ∧ 87381 ≤ (∑ z ∈ P,z^2)+x^2+y^2 := by
  unfold minLast at h
  rcases max_le_iff.mp h with ⟨hy,h⟩
  rcases max_le_iff.mp h with ⟨hs,hq⟩
  refine ⟨hy,by omega,?_⟩
  split at hq
  · omega
  · rename_i hpos
    have hroot : Nat.sqrt (87381 - ((∑ z ∈ P,z^2)+x^2)-1) < y := hq
    have hsq := Nat.sqrt_lt'.mp hroot
    omega

private theorem free_single {A P : Finset ℕ} {z : ℕ} (hP : P ⊆ A)
    (hz : z ∈ A) (hzP : z ∉ P)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) : Free P z := by
  intro S hS T hT hEq
  apply hno
  refine ⟨insert z S, insert_subset_iff.mpr ⟨hz,hS.trans hP⟩, T,hT.trans hP,?_,?_⟩
  · intro same
    exact hzP (hT (same ▸ mem_insert_self z S))
  · rwa [sum_insert (fun hzS => hzP (hS hzS))]

private theorem free_combine {A P : Finset ℕ} {x y : ℕ} (hP : P ⊆ A)
    (hx : x ∈ A) (hy : y ∈ A) (hxP : x ∉ P) (hyP : y ∉ P) (hlt : y < x)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    Free P (x+y) ∧ Free P (x-y) := by
  constructor
  · intro S hS T hT hEq
    apply hno
    refine ⟨insert x (insert y S),
      insert_subset_iff.mpr ⟨hx, insert_subset_iff.mpr ⟨hy,hS.trans hP⟩⟩, T,hT.trans hP,?_,?_⟩
    · intro same
      exact hxP (hT (same ▸ mem_insert_self x (insert y S)))
    · have hxS : x ∉ insert y S := by
        intro h
        rcases mem_insert.mp h with he | he
        · omega
        · exact hxP (hS he)
      rw [sum_insert hxS, sum_insert (fun hyS => hyP (hS hyS))]
      change x + (y + S.sum id) = T.sum id
      omega
  · intro S hS T hT hEq
    apply hno
    refine ⟨insert x S, insert_subset_iff.mpr ⟨hx,hS.trans hP⟩,
      insert y T,insert_subset_iff.mpr ⟨hy,hT.trans hP⟩,?_,?_⟩
    · intro same
      rcases mem_insert.mp (same ▸ mem_insert_self x S) with he | he
      · omega
      · exact hxP (hT he)
    · rw [sum_insert (fun hxS => hxP (hS hxS)),sum_insert (fun hyT => hyP (hT hyT))]
      change x + S.sum id = y + T.sum id
      omega

def H1 : Prop :=
  ∀ (P : Finset ℕ) (b c d e x y : ℕ),
    P ⊆ Icc 1 157 → P.card = 7 → {157,b,c,d,e} ⊆ P →
    b = 143 → 132 ≤ c → c ≤ 137 → 113 ≤ d → d ≤ 122 → 92 ≤ e → e < d →
    (∀ z ∈ P, x < z ∧ (e < z → z = 157 ∨ z = b ∨ z = c ∨ z = d)) →
    Erdos1.IsSumDistinctSet P 157 →
    minLast P x ≤ y → y < x → x < e →
    Free P x → Free P y → Free P (x+y) → Free P (x-y) → False

def H2 : Prop :=
  ∀ (P : Finset ℕ) (b c d e x y : ℕ),
    P ⊆ Icc 1 157 → P.card = 7 → {157,b,c,d,e} ⊆ P →
    144 ≤ b ∧ b ≤ 145 → 132 ≤ c → c ≤ 137 → 113 ≤ d → d ≤ 122 → 92 ≤ e → e < d →
    (∀ z ∈ P, x < z ∧ (e < z → z = 157 ∨ z = b ∨ z = c ∨ z = d)) →
    Erdos1.IsSumDistinctSet P 157 →
    minLast P x ≤ y → y < x → x < e →
    Free P x → Free P y → Free P (x+y) → Free P (x-y) → False

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 A b c d e hA h157 hb hbLo hbHi hbTop hcard hsq hsum htwo
    hc hcLo hcHi hcTop hd hdLo hdHi hdTop he heLo heHi heTop
  by_contra hno
  let R := ((((A.erase 157).erase b).erase c).erase d).erase e
  have hRcard : R.card = 4 := by
    rw [card_erase_of_mem he,card_erase_of_mem hd,card_erase_of_mem hc,card_erase_of_mem hb,
      card_erase_of_mem h157,hcard]
  have hRpos : R.Nonempty := card_pos.mp (by omega)
  let y := R.min' hRpos
  have hyR : y ∈ R := min'_mem _ _
  let R1 := R.erase y
  have hR1card : R1.card = 3 := by rw [card_erase_of_mem hyR,hRcard]
  have hR1pos : R1.Nonempty := card_pos.mp (by omega)
  let x := R1.min' hR1pos
  have hxR1 : x ∈ R1 := min'_mem _ _
  have hxR : x ∈ R := mem_of_mem_erase hxR1
  have hxy : y < x := lt_of_le_of_ne (min'_le _ _ hxR) (Ne.symm (mem_erase.mp hxR1).1)
  have hxe : x < e :=
    lt_of_le_of_ne (heTop _ (mem_of_mem_erase hxR)) (mem_erase.mp hxR).1
  have hRsub : R ⊆ A := by
    intro z hz
    exact mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hz))))
  have hxA := hRsub hxR
  have hyA := hRsub hyR
  let P := (A.erase y).erase x
  have hxP : x ∉ P := notMem_erase _ _
  have hyP : y ∉ P := fun h => notMem_erase _ _ (mem_of_mem_erase h)
  have hPsub : P ⊆ A := fun z hz => mem_of_mem_erase (mem_of_mem_erase hz)
  have hPcard : P.card=7 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.ne.symm,hxA⟩),card_erase_of_mem hyA,hcard]
  have hfixed : ({157,b,c,d,e} : Finset ℕ) ⊆ P := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    have hzA : z ∈ A := by
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact h157
      · exact mem_of_mem_erase hb
      · exact mem_of_mem_erase (mem_of_mem_erase hc)
      · exact mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hd))
      · exact mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase he)))
    have hzE : e ≤ z := by
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> omega
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hzA⟩⟩
  have hclass {z : ℕ} (hz : z ∈ A) : z ∈ R ∨ z=157 ∨ z=b ∨ z=c ∨ z=d ∨ z=e := by
    by_contra! h
    obtain ⟨hR,hn,hb',hc',hd',he'⟩ := h
    exact hR (by simp [R,mem_erase,hz,hn,hb',hc',hd',he'])
  have htopP : ∀ z ∈ P, x < z ∧ (e < z → z=157 ∨ z=b ∨ z=c ∨ z=d) := by
    intro z hz
    rcases hclass (hPsub hz) with hzR | rfl | rfl | rfl | rfl | rfl
    · have hz1 : z ∈ R1 := mem_erase.mpr ⟨fun heq => hyP (heq ▸ hz),hzR⟩
      have hxz := min'_le _ _ hz1
      have hez := heTop _ (mem_of_mem_erase hzR)
      exact ⟨lt_of_le_of_ne hxz (fun heq => hxP (heq.symm ▸ hz)),fun h => by omega⟩
    · exact ⟨by omega,fun _ => Or.inl rfl⟩
    · exact ⟨by omega,fun _ => Or.inr (Or.inl rfl)⟩
    · exact ⟨by omega,fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by omega,fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨hxe,fun h => (Nat.lt_irrefl _ h).elim⟩
  have hinterval : P ⊆ Icc 1 157 := hPsub.trans hA
  have hdistinct : Erdos1.IsSumDistinctSet P 157 := by
    refine ⟨hinterval,?_⟩
    rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S,(mem_powerset.mp hS).trans hPsub,
      T,(mem_powerset.mp hT).trans hPsub,hne,heq⟩
  have hfull : insert y (insert x P) = A := by
    change insert y (insert x ((A.erase y).erase x)) = A
    rw [insert_erase (mem_erase.mpr ⟨hxy.ne.symm,hxA⟩),insert_erase hyA]
  have hys : y ∉ insert x P := by simp [hyP,hxy.ne]
  rw [← hfull,sum_insert hys,sum_insert hxP] at hsum hsq
  have hsum' : 511 ≤ P.sum id+x+y := by
    change 511 ≤ y + (x + P.sum id) at hsum
    omega
  have hsq' : 87381 ≤ (∑ z ∈ P, z^2)+x^2+y^2 := by
    change 87381 ≤ y^2+(x^2+(∑ z ∈ P, z^2)) at hsq
    omega
  have hmin := minLast_le (P := P) (x := x) (y := y) (mem_Icc.mp (hA hyA)).1 hsum' hsq'
  have hfx := free_single hPsub hxA hxP hno
  have hfy := free_single hPsub hyA hyP hno
  obtain ⟨hplus,hminus⟩ := free_combine hPsub hxA hyA hxP hyP hxy hno
  by_cases hb143 : b = 143
  · exact h1 P b c d e x y hinterval hPcard hfixed hb143 hcLo hcHi hdLo hdHi heLo heHi
      htopP hdistinct hmin hxy hxe hfx hfy hplus hminus
  · exact h2 P b c d e x y hinterval hPcard hfixed ⟨by omega,hbHi⟩ hcLo hcHi hdLo hdHi heLo heHi
      htopP hdistinct hmin hxy hxe hfx hfy hplus hminus

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
