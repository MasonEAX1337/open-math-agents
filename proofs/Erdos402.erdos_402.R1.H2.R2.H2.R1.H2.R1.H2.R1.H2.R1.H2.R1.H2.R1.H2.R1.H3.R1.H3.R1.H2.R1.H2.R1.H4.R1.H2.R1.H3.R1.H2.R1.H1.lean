import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
# Prime windows from 511,265,772 through 520,355,192
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_511265772 {n : ℕ} (hlo : 511265772 ≤ n) (hhi : n ≤ 511536877) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 511536877 [16, 0, 94, 4, 0, 14, 48, 10, 56, 4, 0, 10, 12, 2, 74, 64, 0, 34, 8, 16, 34, 50, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_511536878 {n : ℕ} (hlo : 511536878 ≤ n) (hhi : n ≤ 511808096) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 511808096 [64, 8, 0, 6, 6, 0, 0, 10, 6, 0, 30, 34, 18, 34, 90, 26, 2, 14, 32, 0, 8, 30, 38, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_511808097 {n : ℕ} (hlo : 511808097 ≤ n) (hhi : n ≤ 512079433) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 512079433 [22, 34, 16, 2, 16, 32, 12, 16, 8, 4, 14, 12, 10, 18, 26, 26, 52, 8, 18, 4, 4, 0, 20, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_512079434 {n : ℕ} (hlo : 512079434 ≤ n) (hhi : n ≤ 512350912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 512350912 [10, 8, 0, 0, 6, 6, 6, 0, 30, 12, 4, 2, 46, 44, 8, 2, 6, 8, 14, 0, 8, 12, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_512350913 {n : ℕ} (hlo : 512350913 ≤ n) (hhi : n ≤ 512622404) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 512622404 [2, 48, 8, 0, 6, 38, 64, 2, 6, 6, 4, 28, 0, 8, 4, 0, 16, 30, 4, 40, 2, 0, 40, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_512622405 {n : ℕ} (hlo : 512622405 ≤ n) (hhi : n ≤ 512893904) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 512893904 [0, 14, 6, 28, 6, 20, 28, 32, 40, 56, 18, 2, 6, 16, 38, 2, 8, 36, 20, 4, 28, 42, 34, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_512893905 {n : ℕ} (hlo : 512893905 ≤ n) (hhi : n ≤ 513165493) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 513165493 [0, 26, 30, 28, 14, 30, 4, 0, 12, 0, 14, 30, 14, 26, 38, 20, 8, 46, 8, 14, 30, 10, 52, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_513165494 {n : ℕ} (hlo : 513165494 ≤ n) (hhi : n ≤ 513437179) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 513437179 [14, 4, 16, 36, 6, 0, 30, 2, 6, 6, 0, 38, 30, 46, 2, 0, 22, 20, 0, 16, 6, 20, 46, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_513437180 {n : ℕ} (hlo : 513437180 ≤ n) (hhi : n ≤ 513708923) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 513708923 [8, 34, 24, 6, 12, 12, 34, 18, 24, 32, 22, 14, 4, 26, 2, 14, 14, 14, 0, 0, 58, 10, 40, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_513708924 {n : ℕ} (hlo : 513708924 ≤ n) (hhi : n ≤ 513980765) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 513980765 [0, 32, 24, 12, 34, 0, 0, 8, 0, 22, 8, 20, 24, 32, 8, 20, 20, 2, 4, 4, 40, 2, 64, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_513980766 {n : ℕ} (hlo : 513980766 ≤ n) (hhi : n ≤ 514252633) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 514252633 [0, 40, 14, 2, 18, 24, 10, 14, 16, 14, 4, 14, 10, 56, 32, 120, 8, 10, 2, 8, 24, 10, 14, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_514252634 {n : ℕ} (hlo : 514252634 ≤ n) (hhi : n ≤ 514524692) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 514524692 [28, 8, 0, 4, 0, 0, 6, 8, 10, 6, 24, 10, 20, 6, 10, 0, 4, 0, 2, 34, 4, 24, 26, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_514524693 {n : ℕ} (hlo : 514524693 ≤ n) (hhi : n ≤ 514796644) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 514796644 [24, 28, 2, 6, 24, 18, 12, 66, 2, 10, 26, 18, 2, 8, 16, 18, 26, 34, 36, 16, 24, 38, 22, 120] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_514796645 {n : ℕ} (hlo : 514796645 ≤ n) (hhi : n ≤ 515068816) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 515068816 [8, 12, 20, 14, 18, 0, 6, 0, 22, 0, 8, 8, 6, 2, 4, 8, 0, 8, 2, 24, 32, 60, 16, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_515068817 {n : ℕ} (hlo : 515068817 ≤ n) (hhi : n ≤ 515341076) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 515341076 [2, 4, 6, 48, 12, 10, 2, 30, 6, 18, 28, 10, 0, 2, 2, 2, 8, 2, 8, 0, 14, 18, 32, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_515341077 {n : ℕ} (hlo : 515341077 ≤ n) (hhi : n ≤ 515613334) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 515613334 [34, 0, 2, 38, 4, 38, 10, 2, 46, 2, 10, 20, 28, 2, 26, 78, 2, 16, 0, 30, 14, 0, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_515613335 {n : ℕ} (hlo : 515613335 ≤ n) (hhi : n ≤ 515885602) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 515885602 [8, 76, 0, 4, 6, 48, 12, 2, 52, 24, 60, 8, 86, 8, 8, 22, 0, 14, 26, 4, 0, 44, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_515885603 {n : ℕ} (hlo : 515885603 ≤ n) (hhi : n ≤ 516158003) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 516158003 [2, 10, 34, 20, 6, 12, 22, 6, 6, 18, 8, 18, 4, 8, 18, 26, 2, 58, 26, 4, 38, 0, 20, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_516158004 {n : ℕ} (hlo : 516158004 ≤ n) (hhi : n ≤ 516430496) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 516430496 [24, 34, 8, 6, 20, 10, 0, 12, 6, 14, 12, 2, 2, 44, 32, 26, 12, 4, 8, 38, 4, 34, 18, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_516430497 {n : ℕ} (hlo : 516430497 ≤ n) (hhi : n ≤ 516703036) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 516703036 [6, 46, 56, 26, 10, 38, 18, 22, 2, 10, 36, 32, 20, 4, 12, 4, 8, 8, 32, 20, 4, 10, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_516703037 {n : ℕ} (hlo : 516703037 ≤ n) (hhi : n ≤ 516975700) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 516975700 [4, 4, 2, 20, 6, 4, 26, 10, 18, 0, 2, 12, 20, 26, 20, 8, 50, 16, 6, 0, 2, 16, 10, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_516975701 {n : ℕ} (hlo : 516975701 ≤ n) (hhi : n ≤ 517248422) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 517248422 [4, 8, 24, 30, 4, 18, 12, 44, 12, 28, 2, 0, 4, 12, 4, 38, 18, 8, 14, 0, 28, 10, 20, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_517248423 {n : ℕ} (hlo : 517248423 ≤ n) (hhi : n ≤ 517521190) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 517521190 [6, 44, 42, 24, 18, 18, 36, 4, 30, 0, 6, 68, 2, 4, 20, 18, 10, 20, 2, 14, 12, 4, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_517521191 {n : ℕ} (hlo : 517521191 ≤ n) (hhi : n ≤ 517794049) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 517794049 [4, 4, 4, 10, 2, 10, 24, 2, 12, 4, 0, 82, 20, 0, 22, 18, 2, 52, 26, 4, 2, 36, 22, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_517794050 {n : ℕ} (hlo : 517794050 ≤ n) (hhi : n ≤ 518066945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 518066945 [8, 4, 30, 16, 0, 14, 34, 26, 30, 42, 10, 14, 10, 18, 10, 12, 38, 10, 36, 6, 10, 26, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_518066946 {n : ℕ} (hlo : 518066946 ≤ n) (hhi : n ≤ 518339944) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 518339944 [4, 12, 26, 0, 0, 8, 22, 32, 24, 18, 4, 20, 8, 4, 0, 4, 18, 26, 58, 14, 22, 6, 38, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_518339945 {n : ℕ} (hlo : 518339945 ≤ n) (hhi : n ≤ 518613010) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 518613010 [20, 4, 0, 22, 32, 28, 32, 10, 18, 18, 44, 2, 18, 2, 14, 32, 20, 10, 6, 12, 8, 28, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_518613011 {n : ℕ} (hlo : 518613011 ≤ n) (hhi : n ≤ 518886110) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 518886110 [2, 24, 26, 30, 26, 30, 16, 6, 2, 36, 0, 24, 10, 0, 20, 98, 2, 32, 10, 16, 14, 0, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_518886111 {n : ℕ} (hlo : 518886111 ≤ n) (hhi : n ≤ 519159278) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 519159278 [34, 16, 12, 52, 12, 62, 42, 10, 12, 20, 4, 16, 14, 2, 8, 2, 26, 8, 26, 16, 4, 20, 12, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_519159279 {n : ℕ} (hlo : 519159279 ≤ n) (hhi : n ≤ 519432542) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 519432542 [46, 10, 36, 12, 10, 18, 8, 18, 0, 4, 32, 12, 4, 24, 20, 22, 6, 22, 12, 72, 20, 10, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_519432543 {n : ℕ} (hlo : 519432543 ≤ n) (hhi : n ≤ 519705880) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 519705880 [46, 0, 4, 4, 24, 0, 38, 36, 58, 26, 22, 16, 6, 8, 20, 4, 18, 2, 8, 4, 0, 52, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_519705881 {n : ℕ} (hlo : 519705881 ≤ n) (hhi : n ≤ 519979232) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 519979232 [2, 10, 76, 2, 6, 4, 8, 48, 60, 0, 0, 26, 6, 28, 42, 136, 18, 10, 0, 16, 16, 4, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_519979233 {n : ℕ} (hlo : 519979233 ≤ n) (hhi : n ≤ 520252660) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 520252660 [4, 16, 6, 16, 42, 6, 14, 22, 12, 38, 28, 28, 96, 20, 8, 8, 4, 0, 4, 2, 72, 50, 18, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_520252661 {n : ℕ} (hlo : 520252661 ≤ n) (hhi : n ≤ 520355192) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 520355192 [52, 50, 22, 12, 20, 10, 6, 12, 56] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h511265772 : n ≤ 511536877
  · exact covered_511265772 (by omega) h511265772
  by_cases h511536878 : n ≤ 511808096
  · exact covered_511536878 (by omega) h511536878
  by_cases h511808097 : n ≤ 512079433
  · exact covered_511808097 (by omega) h511808097
  by_cases h512079434 : n ≤ 512350912
  · exact covered_512079434 (by omega) h512079434
  by_cases h512350913 : n ≤ 512622404
  · exact covered_512350913 (by omega) h512350913
  by_cases h512622405 : n ≤ 512893904
  · exact covered_512622405 (by omega) h512622405
  by_cases h512893905 : n ≤ 513165493
  · exact covered_512893905 (by omega) h512893905
  by_cases h513165494 : n ≤ 513437179
  · exact covered_513165494 (by omega) h513165494
  by_cases h513437180 : n ≤ 513708923
  · exact covered_513437180 (by omega) h513437180
  by_cases h513708924 : n ≤ 513980765
  · exact covered_513708924 (by omega) h513708924
  by_cases h513980766 : n ≤ 514252633
  · exact covered_513980766 (by omega) h513980766
  by_cases h514252634 : n ≤ 514524692
  · exact covered_514252634 (by omega) h514252634
  by_cases h514524693 : n ≤ 514796644
  · exact covered_514524693 (by omega) h514524693
  by_cases h514796645 : n ≤ 515068816
  · exact covered_514796645 (by omega) h514796645
  by_cases h515068817 : n ≤ 515341076
  · exact covered_515068817 (by omega) h515068817
  by_cases h515341077 : n ≤ 515613334
  · exact covered_515341077 (by omega) h515341077
  by_cases h515613335 : n ≤ 515885602
  · exact covered_515613335 (by omega) h515613335
  by_cases h515885603 : n ≤ 516158003
  · exact covered_515885603 (by omega) h515885603
  by_cases h516158004 : n ≤ 516430496
  · exact covered_516158004 (by omega) h516158004
  by_cases h516430497 : n ≤ 516703036
  · exact covered_516430497 (by omega) h516430497
  by_cases h516703037 : n ≤ 516975700
  · exact covered_516703037 (by omega) h516703037
  by_cases h516975701 : n ≤ 517248422
  · exact covered_516975701 (by omega) h516975701
  by_cases h517248423 : n ≤ 517521190
  · exact covered_517248423 (by omega) h517248423
  by_cases h517521191 : n ≤ 517794049
  · exact covered_517521191 (by omega) h517521191
  by_cases h517794050 : n ≤ 518066945
  · exact covered_517794050 (by omega) h517794050
  by_cases h518066946 : n ≤ 518339944
  · exact covered_518066946 (by omega) h518066946
  by_cases h518339945 : n ≤ 518613010
  · exact covered_518339945 (by omega) h518339945
  by_cases h518613011 : n ≤ 518886110
  · exact covered_518613011 (by omega) h518613011
  by_cases h518886111 : n ≤ 519159278
  · exact covered_518886111 (by omega) h518886111
  by_cases h519159279 : n ≤ 519432542
  · exact covered_519159279 (by omega) h519159279
  by_cases h519432543 : n ≤ 519705880
  · exact covered_519432543 (by omega) h519432543
  by_cases h519705881 : n ≤ 519979232
  · exact covered_519705881 (by omega) h519705881
  by_cases h519979233 : n ≤ 520252660
  · exact covered_519979233 (by omega) h519979233
  exact covered_520252661 (by omega) hhi
