import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1

/-!
# Prime windows from 687,257,440 through 697,790,093
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_687257440 {n : ℕ} (hlo : 687257440 ≤ n) (hhi : n ≤ 687571920) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 687571920 [8, 2, 4, 10, 6, 10, 98, 0, 28, 0, 24, 16, 18, 8, 18, 0, 22, 16, 0, 8, 4, 2, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_687571921 {n : ℕ} (hlo : 687571921 ≤ n) (hhi : n ≤ 687886395) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 687886395 [0, 28, 42, 52, 22, 34, 8, 0, 4, 46, 42, 2, 0, 0, 0, 42, 12, 26, 8, 30, 22, 8, 18, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_687886396 {n : ℕ} (hlo : 687886396 ≤ n) (hhi : n ≤ 688201002) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 688201002 [0, 4, 54, 10, 4, 20, 0, 16, 10, 42, 4, 0, 36, 42, 0, 0, 2, 6, 2, 14, 44, 16, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_688201003 {n : ℕ} (hlo : 688201003 ≤ n) (hhi : n ≤ 688515646) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 688515646 [78, 52, 24, 8, 0, 50, 22, 0, 8, 2, 16, 0, 8, 4, 0, 24, 24, 4, 6, 34, 32, 0, 22, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_688515647 {n : ℕ} (hlo : 688515647 ≤ n) (hhi : n ≤ 688830337) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 688830337 [2, 10, 16, 22, 12, 62, 10, 4, 22, 20, 30, 34, 20, 6, 0, 48, 34, 32, 10, 38, 0, 28, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_688830338 {n : ℕ} (hlo : 688830338 ≤ n) (hhi : n ≤ 689145145) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 689145145 [26, 16, 28, 16, 4, 24, 40, 4, 8, 50, 0, 0, 4, 6, 36, 6, 0, 10, 6, 10, 20, 42, 16, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_689145146 {n : ℕ} (hlo : 689145146 ≤ n) (hhi : n ≤ 689460060) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 689460060 [20, 34, 22, 10, 10, 4, 4, 12, 10, 12, 6, 0, 0, 6, 40, 2, 40, 8, 4, 32, 0, 16, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_689460061 {n : ℕ} (hlo : 689460061 ≤ n) (hhi : n ≤ 689775018) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 689775018 [2, 26, 36, 16, 4, 16, 8, 4, 42, 28, 26, 16, 8, 70, 0, 2, 22, 4, 6, 2, 8, 4, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_689775019 {n : ℕ} (hlo : 689775019 ≤ n) (hhi : n ≤ 690090069) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 690090069 [6, 10, 12, 8, 18, 4, 14, 0, 20, 0, 2, 48, 6, 34, 20, 18, 10, 2, 26, 14, 46, 2, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_690090070 {n : ℕ} (hlo : 690090070 ≤ n) (hhi : n ≤ 690405136) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 690405136 [32, 10, 50, 10, 34, 30, 14, 30, 46, 12, 16, 12, 2, 6, 24, 16, 6, 16, 12, 40, 12, 4, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_690405137 {n : ℕ} (hlo : 690405137 ≤ n) (hhi : n ≤ 690720247) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 690720247 [2, 30, 4, 40, 50, 58, 18, 14, 12, 16, 2, 24, 6, 22, 36, 30, 0, 26, 10, 24, 4, 2, 36, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_690720248 {n : ℕ} (hlo : 690720248 ≤ n) (hhi : n ≤ 691035498) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 691035498 [2, 0, 20, 22, 36, 26, 10, 0, 58, 6, 0, 24, 6, 0, 0, 58, 0, 4, 30, 8, 8, 10, 18, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_691035499 {n : ℕ} (hlo : 691035499 ≤ n) (hhi : n ≤ 691350745) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 691350745 [24, 6, 8, 96, 26, 28, 28, 10, 12, 40, 12, 6, 12, 36, 14, 4, 30, 22, 26, 14, 12, 28, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_691350746 {n : ℕ} (hlo : 691350746 ≤ n) (hhi : n ≤ 691666174) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 691666174 [4, 16, 4, 16, 26, 16, 12, 2, 6, 22, 32, 4, 24, 26, 6, 10, 0, 10, 6, 22, 0, 8, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_691666175 {n : ℕ} (hlo : 691666175 ≤ n) (hhi : n ≤ 691981563) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 691981563 [10, 34, 2, 0, 44, 10, 4, 70, 34, 42, 0, 0, 30, 6, 26, 0, 36, 6, 2, 26, 10, 56, 54, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_691981564 {n : ℕ} (hlo : 691981564 ≤ n) (hhi : n ≤ 692297097) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 692297097 [6, 16, 24, 22, 2, 0, 8, 22, 0, 0, 28, 54, 2, 10, 6, 0, 12, 20, 2, 4, 0, 122, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_692297098 {n : ℕ} (hlo : 692297098 ≤ n) (hhi : n ≤ 692612695) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 692612695 [2, 8, 16, 18, 10, 4, 62, 12, 2, 12, 12, 24, 38, 16, 18, 2, 0, 0, 14, 10, 26, 56, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_692612696 {n : ℕ} (hlo : 692612696 ≤ n) (hhi : n ≤ 692928327) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 692928327 [2, 40, 12, 46, 4, 28, 2, 0, 14, 2, 6, 30, 10, 2, 52, 24, 72, 26, 2, 16, 26, 12, 10, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_692928328 {n : ℕ} (hlo : 692928328 ≤ n) (hhi : n ≤ 693244006) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 693244006 [104, 40, 14, 18, 14, 18, 2, 4, 28, 0, 60, 12, 48, 38, 22, 0, 2, 12, 2, 16, 12, 44, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_693244007 {n : ℕ} (hlo : 693244007 ≤ n) (hhi : n ≤ 693559747) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 693559747 [32, 4, 78, 34, 10, 2, 58, 12, 20, 26, 22, 0, 6, 2, 18, 34, 80, 12, 2, 10, 32, 8, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_693559748 {n : ℕ} (hlo : 693559748 ≤ n) (hhi : n ≤ 693875547) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 693875547 [16, 4, 44, 12, 28, 14, 54, 38, 18, 24, 0, 40, 30, 0, 20, 16, 2, 38, 48, 8, 34, 60, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_693875548 {n : ℕ} (hlo : 693875548 ≤ n) (hhi : n ≤ 694191448) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 694191448 [14, 46, 16, 8, 46, 4, 4, 18, 2, 78, 14, 4, 20, 0, 30, 12, 0, 8, 8, 96, 8, 50, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_694191449 {n : ℕ} (hlo : 694191449 ≤ n) (hhi : n ≤ 694507467) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 694507467 [14, 72, 14, 16, 18, 32, 4, 48, 8, 56, 6, 6, 0, 6, 0, 10, 2, 6, 50, 4, 18, 10, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_694507468 {n : ℕ} (hlo : 694507468 ≤ n) (hhi : n ≤ 694823515) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 694823515 [6, 4, 4, 28, 64, 12, 2, 16, 60, 6, 58, 0, 2, 10, 2, 18, 52, 2, 10, 0, 124, 6, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_694823516 {n : ℕ} (hlo : 694823516 ≤ n) (hhi : n ≤ 695139678) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 695139678 [2, 24, 50, 24, 32, 12, 50, 4, 6, 0, 10, 2, 6, 48, 0, 28, 18, 32, 2, 16, 14, 8, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_695139679 {n : ℕ} (hlo : 695139679 ≤ n) (hhi : n ≤ 695455852) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 695455852 [0, 36, 56, 0, 10, 26, 0, 34, 2, 0, 18, 48, 14, 30, 36, 12, 36, 30, 8, 12, 68, 22, 24, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_695455853 {n : ℕ} (hlo : 695455853 ≤ n) (hhi : n ≤ 695772069) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 695772069 [34, 24, 72, 2, 16, 6, 16, 2, 46, 72, 16, 6, 32, 16, 26, 16, 30, 36, 58, 14, 2, 6, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_695772070 {n : ℕ} (hlo : 695772070 ≤ n) (hhi : n ≤ 696088488) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 696088488 [8, 12, 16, 0, 2, 6, 2, 18, 4, 8, 2, 42, 10, 2, 6, 4, 12, 96, 26, 14, 8, 8, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_696088489 {n : ℕ} (hlo : 696088489 ≤ n) (hhi : n ≤ 696404925) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 696404925 [0, 20, 16, 16, 64, 16, 22, 10, 16, 0, 0, 28, 26, 6, 0, 16, 68, 42, 14, 0, 26, 14, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_696404926 {n : ℕ} (hlo : 696404926 ≤ n) (hhi : n ≤ 696721459) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 696721459 [14, 14, 32, 16, 22, 78, 14, 0, 2, 64, 6, 24, 2, 4, 6, 12, 8, 18, 12, 4, 26, 2, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_696721460 {n : ℕ} (hlo : 696721460 ≤ n) (hhi : n ≤ 697037971) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 697037971 [100, 14, 26, 40, 22, 18, 34, 20, 36, 2, 48, 6, 30, 12, 8, 6, 60, 10, 16, 12, 4, 6, 28, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_697037972 {n : ℕ} (hlo : 697037972 ≤ n) (hhi : n ≤ 697354638) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 697354638 [10, 26, 64, 10, 20, 4, 10, 12, 8, 22, 36, 6, 14, 82, 30, 2, 12, 0, 12, 10, 0, 8, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_697354639 {n : ℕ} (hlo : 697354639 ≤ n) (hhi : n ≤ 697671310) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 697671310 [6, 56, 24, 20, 42, 14, 6, 20, 18, 68, 2, 46, 20, 24, 6, 28, 6, 24, 22, 8, 14, 6, 34, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_697671311 {n : ℕ} (hlo : 697671311 ≤ n) (hhi : n ≤ 697790093) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 697790093 [4, 2, 14, 10, 16, 30, 82, 14, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro n hlo hhi
  by_cases h687257440 : n ≤ 687571920
  · exact covered_687257440 (by omega) h687257440
  by_cases h687571921 : n ≤ 687886395
  · exact covered_687571921 (by omega) h687571921
  by_cases h687886396 : n ≤ 688201002
  · exact covered_687886396 (by omega) h687886396
  by_cases h688201003 : n ≤ 688515646
  · exact covered_688201003 (by omega) h688201003
  by_cases h688515647 : n ≤ 688830337
  · exact covered_688515647 (by omega) h688515647
  by_cases h688830338 : n ≤ 689145145
  · exact covered_688830338 (by omega) h688830338
  by_cases h689145146 : n ≤ 689460060
  · exact covered_689145146 (by omega) h689145146
  by_cases h689460061 : n ≤ 689775018
  · exact covered_689460061 (by omega) h689460061
  by_cases h689775019 : n ≤ 690090069
  · exact covered_689775019 (by omega) h689775019
  by_cases h690090070 : n ≤ 690405136
  · exact covered_690090070 (by omega) h690090070
  by_cases h690405137 : n ≤ 690720247
  · exact covered_690405137 (by omega) h690405137
  by_cases h690720248 : n ≤ 691035498
  · exact covered_690720248 (by omega) h690720248
  by_cases h691035499 : n ≤ 691350745
  · exact covered_691035499 (by omega) h691035499
  by_cases h691350746 : n ≤ 691666174
  · exact covered_691350746 (by omega) h691350746
  by_cases h691666175 : n ≤ 691981563
  · exact covered_691666175 (by omega) h691666175
  by_cases h691981564 : n ≤ 692297097
  · exact covered_691981564 (by omega) h691981564
  by_cases h692297098 : n ≤ 692612695
  · exact covered_692297098 (by omega) h692297098
  by_cases h692612696 : n ≤ 692928327
  · exact covered_692612696 (by omega) h692612696
  by_cases h692928328 : n ≤ 693244006
  · exact covered_692928328 (by omega) h692928328
  by_cases h693244007 : n ≤ 693559747
  · exact covered_693244007 (by omega) h693244007
  by_cases h693559748 : n ≤ 693875547
  · exact covered_693559748 (by omega) h693559748
  by_cases h693875548 : n ≤ 694191448
  · exact covered_693875548 (by omega) h693875548
  by_cases h694191449 : n ≤ 694507467
  · exact covered_694191449 (by omega) h694191449
  by_cases h694507468 : n ≤ 694823515
  · exact covered_694507468 (by omega) h694507468
  by_cases h694823516 : n ≤ 695139678
  · exact covered_694823516 (by omega) h694823516
  by_cases h695139679 : n ≤ 695455852
  · exact covered_695139679 (by omega) h695139679
  by_cases h695455853 : n ≤ 695772069
  · exact covered_695455853 (by omega) h695455853
  by_cases h695772070 : n ≤ 696088488
  · exact covered_695772070 (by omega) h695772070
  by_cases h696088489 : n ≤ 696404925
  · exact covered_696088489 (by omega) h696088489
  by_cases h696404926 : n ≤ 696721459
  · exact covered_696404926 (by omega) h696404926
  by_cases h696721460 : n ≤ 697037971
  · exact covered_696721460 (by omega) h696721460
  by_cases h697037972 : n ≤ 697354638
  · exact covered_697037972 (by omega) h697037972
  by_cases h697354639 : n ≤ 697671310
  · exact covered_697354639 (by omega) h697354639
  exact covered_697671311 (by omega) hhi
