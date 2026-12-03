import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Maximum 157 with second-largest element 143 and third-largest element 137

The fourth, fifth, and sixth elements exhaust the blocks specified by the parent
reduction. Lean's kernel verifies every block within each fourth-element row.
-/

-- Credit: @MasonEAX1337

open Finset OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  apply survives_of_slices (lo := 137) (hi := 137)
  intro c hc d hd
  obtain ⟨hcl, hch⟩ := mem_Icc.mp hc
  obtain ⟨hdl, hdh⟩ := mem_Icc.mp hd
  interval_cases c <;> (interval_cases d <;> (as_aux_lemma =>
    intro e he k hk
    obtain ⟨hel, heh⟩ := mem_Ico.mp he
    interval_cases e <;> (interval_cases k <;> decide +kernel)))
