import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @MasonEAX1337

/-!
# Third-largest element in the maximum-157 case

At rank 182, the verified envelope with two fixed elements forces the
largest of the remaining seven elements to be at least 132. This cuts
the search with second-largest element in [143, 145] into two ranges for
the third-largest element, with a lower endpoint above 130.
-/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1

private theorem third_largest {A : Finset ℕ} {b : ℕ}
    (hA : A ⊆ Icc 1 157) (hmax : 157 ∈ A) (hb : b ∈ A.erase 157)
    (htop : ∀ y ∈ A.erase 157, y ≤ b) (hcard : A.card=9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ c ∈ (A.erase 157).erase b, 132 ≤ c ∧ c < b ∧
      ∀ y ∈ (A.erase 157).erase b, y ≤ c := by
  have hsd : Erdos1.IsSumDistinctSet A 157 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := (A.erase 157).erase b
  have hU : U.card=7 := by rw [card_erase_of_mem hb, card_erase_of_mem hmax, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  let c := U.max' hne
  have hc : c ∈ U := max'_mem U hne
  have hcTop : ∀ y ∈ U, y ≤ c := fun y hy => le_max' U y hy
  have hcb : c < b := lt_of_le_of_ne (htop _ (mem_of_mem_erase hc)) (mem_erase.mp hc).1
  have hbA : b ∈ A := mem_of_mem_erase hb
  have hbNe : b ≠ 157 := (mem_erase.mp hb).1
  have hbHi : b ≤ 157 := (mem_Icc.mp (hA hbA)).2
  let P : Finset ℕ := {157,b}
  have hPcard : P.card = 2 := by simp [P, card_insert_of_notMem, Ne.symm hbNe]
  have hPbound : ∀ x ∈ P, x ≤ 157 := by
    intro x hx
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  have hcover : P ∪ U = A := by
    change insert 157 {b} ∪ (A.erase 157).erase b = A
    rw [insert_union, singleton_union, insert_erase hb, insert_erase hmax]
  have hdis : Disjoint P U := by
    refine disjoint_left.mpr ?_
    intro x hx hxU
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact notMem_erase 157 A (mem_of_mem_erase hxU)
    · exact notMem_erase _ _ hxU
  obtain ⟨t, ht⟩ := exists_rank hsd (m := 182) (by rw [hcard]; decide)
  have hh := envelope_sound P U hdis 7 c 157 hU (by decide) hcTop
    (hcb.le.trans hbHi) hPbound (by rw [hcover,hcard]) t 157 (by rw [hcover]; exact window hsd t 157)
  rw [hcover, hPcard, ht] at hh
  have hw := window hsd t c
  rw [ht, Nat.add_comm 182 c] at hw
  have hbound := Nat.le_of_add_le_add_right (hh.trans hw)
  refine ⟨c,hc, ?_, hcb,hcTop⟩
  refine Nat.le_trans ?_ hbound
  decide +kernel

def H1 : Prop :=
  ∀ (A : Finset ℕ) (b c : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x^2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    c ∈ (A.erase 157).erase b → 132 ≤ c → c ≤ 137 →
    (∀ y ∈ (A.erase 157).erase b, y ≤ c) →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H2 : Prop :=
  ∀ (A : Finset ℕ) (b c : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x^2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    c ∈ (A.erase 157).erase b → 138 ≤ c → c < b →
    (∀ y ∈ (A.erase 157).erase b, y ≤ c) →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hlo hhi A b hA hmax hb hbLo hbHi htop hcard hsq hsum htwo
  by_contra hno
  obtain ⟨c,hc,hcLo,hcLt,hcTop⟩ := third_largest hA hmax hb htop hcard hno
  rcases le_or_gt c 137 with h | h
  · exact hno (hlo A b c hA hmax hb hbLo hbHi htop hcard hsq hsum htwo hc hcLo h hcTop)
  · exact hno (hhi A b c hA hmax hb hbLo hbHi htop hcard hsq hsum htwo hc h hcLt hcTop)

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
