import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Credit: @MasonEAX1337

/-!
# Fourth-largest element in the maximum-157 case

With three elements fixed, the rank-193 envelope forces the largest of the
six remaining elements to be at least 113. This narrows the search when
the second-largest element lies in [143, 145] and the third in [132, 137].
-/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem fourth_largest {A : Finset ℕ} {b c : ℕ}
    (hA : A ⊆ Icc 1 157) (hmax : 157 ∈ A) (hb : b ∈ A.erase 157)
    (hc : c ∈ (A.erase 157).erase b)
    (htop : ∀ y ∈ (A.erase 157).erase b, y ≤ c) (hcard : A.card=9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ d ∈ ((A.erase 157).erase b).erase c, 113 ≤ d ∧ d < c ∧
      ∀ y ∈ ((A.erase 157).erase b).erase c, y ≤ d := by
  have hsd : Erdos1.IsSumDistinctSet A 157 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := ((A.erase 157).erase b).erase c
  have hU : U.card=6 := by
    rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem hmax, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  let d := U.max' hne
  have hd : d ∈ U := max'_mem U hne
  have hdTop : ∀ y ∈ U, y ≤ d := fun y hy => le_max' U y hy
  have hdc : d < c := lt_of_le_of_ne (htop _ (mem_of_mem_erase hd)) (mem_erase.mp hd).1
  have hbNe : b ≠ 157 := (mem_erase.mp hb).1
  have hcNb : c ≠ b := (mem_erase.mp hc).1
  have hcN157 : c ≠ 157 := (mem_erase.mp (mem_of_mem_erase hc)).1
  have hbHi : b ≤ 157 := (mem_Icc.mp (hA (mem_of_mem_erase hb))).2
  have hcHi : c ≤ 157 := (mem_Icc.mp (hA (mem_of_mem_erase (mem_of_mem_erase hc)))).2
  let P : Finset ℕ := {157,b,c}
  have hPcard : P.card = 3 := by
    simp [P, card_insert_of_notMem, Ne.symm hbNe, Ne.symm hcNb, Ne.symm hcN157]
  have hPbound : ∀ x ∈ P, x ≤ 157 := by
    intro x hx
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hcover : P ∪ U = A := by
    change insert 157 (insert b {c}) ∪ ((A.erase 157).erase b).erase c = A
    rw [insert_union, insert_union, singleton_union, insert_erase hc, insert_erase hb, insert_erase hmax]
  have hdis : Disjoint P U := by
    refine disjoint_left.mpr ?_
    intro x hx hxU
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact notMem_erase 157 A (mem_of_mem_erase (mem_of_mem_erase hxU))
    · exact notMem_erase _ _ (mem_of_mem_erase hxU)
    · exact notMem_erase _ _ hxU
  obtain ⟨t, ht⟩ := exists_rank hsd (m := 193) (by rw [hcard]; decide)
  have hh := envelope_sound P U hdis 6 d 157 hU (by decide) hdTop
    (hdc.le.trans hcHi) hPbound (by rw [hcover,hcard]) t 157
    (by rw [hcover]; exact window hsd t 157)
  rw [hcover, hPcard, ht] at hh
  have hw := window hsd t d
  rw [ht, Nat.add_comm 193 d] at hw
  have hbound := Nat.le_of_add_le_add_right (hh.trans hw)
  refine ⟨d,hd, ?_, hdc,hdTop⟩
  exact envelope_fourth_bound.trans hbound

def H1 : Prop :=
  ∀ (A : Finset ℕ) (b c d : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x^2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    c ∈ (A.erase 157).erase b → 132 ≤ c → c ≤ 137 →
    (∀ y ∈ (A.erase 157).erase b, y ≤ c) →
    d ∈ ((A.erase 157).erase b).erase c →
    113 ≤ d → d ≤ 122 →
    (∀ y ∈ ((A.erase 157).erase b).erase c, y ≤ d) →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H2 : Prop :=
  ∀ (A : Finset ℕ) (b c d : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x^2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    c ∈ (A.erase 157).erase b → 132 ≤ c → c ≤ 137 →
    (∀ y ∈ (A.erase 157).erase b, y ≤ c) →
    d ∈ ((A.erase 157).erase b).erase c →
    123 ≤ d → d < c →
    (∀ y ∈ ((A.erase 157).erase b).erase c, y ≤ d) →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hlo hhi A b c hA hmax hb hbLo hbHi htopB hcard hsq hsum htwo hc hcLo hcHi htopC
  by_contra hno
  obtain ⟨d,hd,hdLo,hdLt,hdTop⟩ := fourth_largest hA hmax hb hc htopC hcard hno
  rcases le_or_gt d 122 with h | h
  · exact hno (hlo A b c d hA hmax hb hbLo hbHi htopB hcard hsq hsum htwo hc hcLo hcHi htopC hd hdLo h hdTop)
  · exact hno (hhi A b c d hA hmax hb hbLo hbHi htopB hcard hsq hsum htwo hc hcLo hcHi htopC hd h hdLt hdTop)

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
