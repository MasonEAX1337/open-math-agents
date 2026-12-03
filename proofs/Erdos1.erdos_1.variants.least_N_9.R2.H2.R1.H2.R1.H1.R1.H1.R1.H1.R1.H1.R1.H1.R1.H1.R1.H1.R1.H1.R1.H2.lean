import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Maximum 157 with second-largest element 143 and third-largest element 133

Each fourth-element row is checked through the fifth-element and sixth-element
blocks of the finite verifier.
-/

-- Credit: @MasonEAX1337

open Finset OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  apply survives_of_slices (lo := 133) (hi := 133)
  intro a ha d hd
  have ha' : a = 133 := by have := mem_Icc.mp ha; omega
  subst a
  obtain ⟨hdl, hdh⟩ := mem_Icc.mp hd
  interval_cases d <;> (as_aux_lemma =>
    intro e he k hk
    obtain ⟨hel, heh⟩ := mem_Ico.mp he
    interval_cases e <;> (interval_cases k <;> decide +kernel))
