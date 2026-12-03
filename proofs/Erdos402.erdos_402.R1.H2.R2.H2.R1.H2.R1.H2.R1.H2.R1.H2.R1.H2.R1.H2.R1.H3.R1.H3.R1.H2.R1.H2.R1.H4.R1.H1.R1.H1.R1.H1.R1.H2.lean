import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-!
# Prime windows from 104,039,528 through 108,158,981
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_104039528 {n : ℕ} (hlo : 104039528 ≤ n) (hhi : n ≤ 104161797) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 104161797 [22, 6, 2, 14, 8, 22, 12, 10, 26, 4, 46, 6, 2, 12, 38, 0, 18, 6, 36, 36, 4, 30, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_104161798 {n : ℕ} (hlo : 104161798 ≤ n) (hhi : n ≤ 104284086) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 104284086 [6, 20, 32, 34, 8, 2, 0, 8, 30, 2, 12, 98, 28, 52, 10, 28, 0, 6, 32, 0, 4, 30, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_104284087 {n : ℕ} (hlo : 104284087 ≤ n) (hhi : n ≤ 104406526) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 104406526 [12, 28, 2, 0, 14, 20, 40, 32, 10, 2, 6, 10, 26, 18, 4, 34, 6, 0, 6, 10, 18, 2, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_104406527 {n : ℕ} (hlo : 104406527 ≤ n) (hhi : n ≤ 104528943) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 104528943 [2, 40, 18, 10, 14, 38, 42, 2, 30, 22, 4, 52, 46, 14, 16, 6, 24, 6, 24, 12, 40, 14, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_104528944 {n : ℕ} (hlo : 104528944 ≤ n) (hhi : n ≤ 104651496) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 104651496 [50, 12, 4, 0, 32, 20, 16, 26, 4, 32, 10, 22, 10, 0, 40, 8, 14, 0, 4, 30, 2, 18, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_104651497 {n : ℕ} (hlo : 104651497 ≤ n) (hhi : n ≤ 104774148) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 104774148 [12, 14, 14, 22, 2, 20, 0, 20, 4, 28, 30, 4, 4, 8, 6, 14, 30, 12, 14, 18, 12, 6, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_104774149 {n : ℕ} (hlo : 104774149 ≤ n) (hhi : n ≤ 104896827) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 104896827 [8, 6, 16, 2, 0, 22, 8, 14, 26, 0, 32, 12, 8, 6, 26, 6, 0, 28, 26, 42, 36, 30, 46, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_104896828 {n : ℕ} (hlo : 104896828 ≤ n) (hhi : n ≤ 105019570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 105019570 [12, 38, 2, 8, 8, 8, 44, 32, 4, 40, 4, 16, 4, 10, 34, 28, 30, 36, 18, 24, 8, 12, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_105019571 {n : ℕ} (hlo : 105019571 ≤ n) (hhi : n ≤ 105142458) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 105142458 [2, 50, 2, 8, 2, 4, 14, 0, 60, 4, 2, 10, 24, 4, 8, 6, 30, 12, 4, 18, 6, 2, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_105142459 {n : ℕ} (hlo : 105142459 ≤ n) (hhi : n ≤ 105265389) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 105265389 [6, 10, 2, 18, 2, 16, 6, 28, 10, 50, 6, 14, 0, 38, 6, 2, 2, 30, 28, 2, 4, 0, 42, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_105265390 {n : ℕ} (hlo : 105265390 ≤ n) (hhi : n ≤ 105388372) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 105388372 [12, 52, 6, 26, 4, 6, 4, 0, 10, 10, 4, 12, 56, 4, 6, 70, 0, 16, 48, 2, 10, 2, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_105388373 {n : ℕ} (hlo : 105388373 ≤ n) (hhi : n ≤ 105511407) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 105511407 [2, 2, 8, 46, 2, 38, 18, 8, 4, 16, 4, 34, 10, 10, 16, 16, 0, 24, 0, 12, 14, 76, 32, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_105511408 {n : ℕ} (hlo : 105511408 ≤ n) (hhi : n ≤ 105634564) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 105634564 [8, 2, 2, 12, 4, 36, 8, 2, 16, 24, 10, 4, 26, 46, 12, 2, 2, 0, 16, 0, 2, 16, 38, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_105634565 {n : ℕ} (hlo : 105634565 ≤ n) (hhi : n ≤ 105757836) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 105757836 [10, 8, 14, 8, 2, 20, 6, 4, 2, 28, 12, 4, 10, 4, 10, 14, 14, 12, 4, 6, 6, 8, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_105757837 {n : ℕ} (hlo : 105757837 ≤ n) (hhi : n ≤ 105881124) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 105881124 [2, 0, 26, 44, 2, 26, 38, 16, 8, 6, 14, 28, 4, 28, 10, 6, 12, 12, 24, 6, 0, 16, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_105881125 {n : ℕ} (hlo : 105881125 ≤ n) (hhi : n ≤ 106004445) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 106004445 [56, 6, 10, 2, 12, 44, 4, 2, 10, 16, 2, 6, 46, 8, 18, 22, 0, 22, 0, 12, 14, 48, 54, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_106004446 {n : ℕ} (hlo : 106004446 ≤ n) (hhi : n ≤ 106127908) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 106127908 [18, 8, 2, 10, 2, 14, 6, 16, 40, 4, 10, 28, 38, 4, 4, 4, 0, 6, 6, 36, 0, 2, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_106127909 {n : ℕ} (hlo : 106127909 ≤ n) (hhi : n ≤ 106251430) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 106251430 [16, 56, 0, 26, 2, 8, 4, 0, 36, 2, 4, 24, 8, 6, 2, 0, 6, 40, 14, 12, 16, 20, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_106251431 {n : ℕ} (hlo : 106251431 ≤ n) (hhi : n ≤ 106374951) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 106374951 [68, 2, 38, 14, 2, 38, 16, 30, 24, 10, 32, 18, 70, 32, 4, 18, 4, 2, 6, 4, 14, 6, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_106374952 {n : ℕ} (hlo : 106374952 ≤ n) (hhi : n ≤ 106498644) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 106498644 [24, 8, 14, 2, 10, 8, 0, 2, 16, 34, 4, 12, 10, 8, 36, 4, 0, 6, 4, 0, 30, 14, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_106498645 {n : ℕ} (hlo : 106498645 ≤ n) (hhi : n ≤ 106622334) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 106622334 [0, 22, 14, 2, 6, 2, 8, 20, 6, 20, 12, 34, 38, 4, 0, 28, 4, 18, 78, 2, 10, 24, 6, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_106622335 {n : ℕ} (hlo : 106622335 ≤ n) (hhi : n ≤ 106746102) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 106746102 [2, 84, 20, 10, 42, 14, 4, 2, 34, 20, 16, 0, 8, 28, 0, 22, 18, 6, 18, 16, 2, 10, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_106746103 {n : ℕ} (hlo : 106746103 ≤ n) (hhi : n ≤ 106869855) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 106869855 [2, 20, 60, 8, 8, 14, 70, 44, 52, 44, 0, 16, 16, 4, 28, 4, 16, 0, 36, 32, 36, 22, 8, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_106869856 {n : ℕ} (hlo : 106869856 ≤ n) (hhi : n ≤ 106993738) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 106993738 [14, 14, 2, 0, 2, 28, 0, 8, 4, 82, 10, 22, 6, 8, 28, 40, 12, 38, 22, 0, 18, 2, 46, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_106993739 {n : ℕ} (hlo : 106993739 ≤ n) (hhi : n ≤ 107117727) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 107117727 [10, 0, 10, 8, 0, 38, 20, 10, 44, 12, 8, 0, 2, 12, 4, 2, 20, 16, 48, 42, 6, 24, 8, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_107117728 {n : ℕ} (hlo : 107117728 ≤ n) (hhi : n ≤ 107241817) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 107241817 [26, 32, 0, 4, 20, 2, 14, 30, 24, 14, 22, 10, 4, 22, 10, 6, 4, 6, 0, 12, 12, 36, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_107241818 {n : ℕ} (hlo : 107241818 ≤ n) (hhi : n ≤ 107365915) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 107365915 [4, 2, 36, 20, 62, 4, 26, 6, 4, 58, 36, 4, 32, 4, 0, 14, 20, 0, 16, 38, 22, 14, 4, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_107365916 {n : ℕ} (hlo : 107365916 ≤ n) (hhi : n ≤ 107490114) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 107490114 [10, 6, 4, 0, 4, 18, 62, 32, 0, 26, 12, 22, 14, 4, 28, 18, 14, 0, 48, 12, 12, 8, 28, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_107490115 {n : ℕ} (hlo : 107490115 ≤ n) (hhi : n ≤ 107614425) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 107614425 [6, 46, 0, 26, 8, 10, 0, 10, 24, 52, 0, 14, 0, 14, 12, 20, 0, 16, 6, 2, 4, 26, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_107614426 {n : ℕ} (hlo : 107614426 ≤ n) (hhi : n ≤ 107738753) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 107738753 [20, 20, 6, 2, 8, 26, 22, 2, 24, 4, 58, 4, 6, 4, 8, 58, 52, 12, 54, 2, 12, 0, 6, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_107738754 {n : ℕ} (hlo : 107738754 ≤ n) (hhi : n ≤ 107863211) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 107863211 [34, 26, 20, 2, 14, 2, 2, 4, 18, 4, 46, 0, 20, 0, 14, 16, 10, 20, 16, 12, 2, 0, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_107863212 {n : ℕ} (hlo : 107863212 ≤ n) (hhi : n ≤ 107987712) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 107987712 [6, 14, 2, 38, 2, 8, 2, 6, 10, 20, 6, 26, 6, 22, 28, 4, 40, 12, 16, 26, 18, 36, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_107987713 {n : ℕ} (hlo : 107987713 ≤ n) (hhi : n ≤ 108112284) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 108112284 [2, 0, 10, 36, 2, 46, 0, 16, 48, 10, 10, 4, 24, 2, 4, 18, 4, 28, 0, 2, 10, 26, 40, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_108112285 {n : ℕ} (hlo : 108112285 ≤ n) (hhi : n ≤ 108158981) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 108158981 [20, 2, 30, 14, 62, 20, 32, 26, 2] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h104039528 : n ≤ 104161797
  · exact covered_104039528 (by omega) h104039528
  by_cases h104161798 : n ≤ 104284086
  · exact covered_104161798 (by omega) h104161798
  by_cases h104284087 : n ≤ 104406526
  · exact covered_104284087 (by omega) h104284087
  by_cases h104406527 : n ≤ 104528943
  · exact covered_104406527 (by omega) h104406527
  by_cases h104528944 : n ≤ 104651496
  · exact covered_104528944 (by omega) h104528944
  by_cases h104651497 : n ≤ 104774148
  · exact covered_104651497 (by omega) h104651497
  by_cases h104774149 : n ≤ 104896827
  · exact covered_104774149 (by omega) h104774149
  by_cases h104896828 : n ≤ 105019570
  · exact covered_104896828 (by omega) h104896828
  by_cases h105019571 : n ≤ 105142458
  · exact covered_105019571 (by omega) h105019571
  by_cases h105142459 : n ≤ 105265389
  · exact covered_105142459 (by omega) h105142459
  by_cases h105265390 : n ≤ 105388372
  · exact covered_105265390 (by omega) h105265390
  by_cases h105388373 : n ≤ 105511407
  · exact covered_105388373 (by omega) h105388373
  by_cases h105511408 : n ≤ 105634564
  · exact covered_105511408 (by omega) h105511408
  by_cases h105634565 : n ≤ 105757836
  · exact covered_105634565 (by omega) h105634565
  by_cases h105757837 : n ≤ 105881124
  · exact covered_105757837 (by omega) h105757837
  by_cases h105881125 : n ≤ 106004445
  · exact covered_105881125 (by omega) h105881125
  by_cases h106004446 : n ≤ 106127908
  · exact covered_106004446 (by omega) h106004446
  by_cases h106127909 : n ≤ 106251430
  · exact covered_106127909 (by omega) h106127909
  by_cases h106251431 : n ≤ 106374951
  · exact covered_106251431 (by omega) h106251431
  by_cases h106374952 : n ≤ 106498644
  · exact covered_106374952 (by omega) h106374952
  by_cases h106498645 : n ≤ 106622334
  · exact covered_106498645 (by omega) h106498645
  by_cases h106622335 : n ≤ 106746102
  · exact covered_106622335 (by omega) h106622335
  by_cases h106746103 : n ≤ 106869855
  · exact covered_106746103 (by omega) h106746103
  by_cases h106869856 : n ≤ 106993738
  · exact covered_106869856 (by omega) h106869856
  by_cases h106993739 : n ≤ 107117727
  · exact covered_106993739 (by omega) h106993739
  by_cases h107117728 : n ≤ 107241817
  · exact covered_107117728 (by omega) h107117728
  by_cases h107241818 : n ≤ 107365915
  · exact covered_107241818 (by omega) h107241818
  by_cases h107365916 : n ≤ 107490114
  · exact covered_107365916 (by omega) h107365916
  by_cases h107490115 : n ≤ 107614425
  · exact covered_107490115 (by omega) h107490115
  by_cases h107614426 : n ≤ 107738753
  · exact covered_107614426 (by omega) h107614426
  by_cases h107738754 : n ≤ 107863211
  · exact covered_107738754 (by omega) h107738754
  by_cases h107863212 : n ≤ 107987712
  · exact covered_107863212 (by omega) h107863212
  by_cases h107987713 : n ≤ 108112284
  · exact covered_107987713 (by omega) h107987713
  exact covered_108112285 (by omega) hhi
