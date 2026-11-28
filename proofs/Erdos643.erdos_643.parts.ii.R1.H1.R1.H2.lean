import OMAReductions.R_Erdos643_erdos_643_parts_ii_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1.H2 := by
  classical
  intro n H _ hHall
  refine (hHall H (fun _ he => he)).trans ?_
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_powersetCard]
