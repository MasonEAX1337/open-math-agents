import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! Kernel check for the rank-182 envelope table. -/

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  apply OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.verify_thirdStage_blocks
  all_goals decide +kernel
