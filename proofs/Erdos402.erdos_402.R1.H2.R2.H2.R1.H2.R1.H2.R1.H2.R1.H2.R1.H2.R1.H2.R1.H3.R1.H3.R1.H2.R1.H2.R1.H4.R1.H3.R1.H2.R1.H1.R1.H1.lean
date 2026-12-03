import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
# Prime windows from 719,123,718 through 729,896,985
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_719123718 {n : ℕ} (hlo : 719123718 ≤ n) (hhi : n ≤ 719445280) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 719445280 [6, 26, 30, 56, 36, 38, 66, 6, 14, 18, 0, 12, 36, 4, 16, 14, 2, 20, 14, 30, 76, 14, 4, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_719445281 {n : ℕ} (hlo : 719445281 ≤ n) (hhi : n ≤ 719766913) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 719766913 [32, 10, 0, 20, 6, 16, 22, 0, 2, 6, 66, 4, 12, 14, 6, 106, 0, 2, 22, 32, 74, 74, 16, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_719766914 {n : ℕ} (hlo : 719766914 ≤ n) (hhi : n ≤ 720088717) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 720088717 [26, 34, 4, 36, 4, 2, 14, 24, 18, 22, 20, 16, 0, 6, 58, 6, 14, 8, 14, 8, 4, 26, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_720088718 {n : ℕ} (hlo : 720088718 ≤ n) (hhi : n ≤ 720410582) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 720410582 [14, 6, 4, 8, 24, 20, 50, 4, 8, 12, 16, 0, 12, 20, 18, 2, 4, 84, 4, 6, 10, 26, 8, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_720410583 {n : ℕ} (hlo : 720410583 ≤ n) (hhi : n ≤ 720732425) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 720732425 [16, 4, 18, 14, 10, 10, 26, 12, 4, 44, 16, 26, 4, 12, 8, 106, 26, 56, 2, 26, 56, 68, 2, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_720732426 {n : ℕ} (hlo : 720732426 ≤ n) (hhi : n ≤ 721054400) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 721054400 [30, 32, 16, 0, 64, 38, 8, 0, 30, 16, 6, 54, 20, 4, 16, 0, 46, 38, 12, 10, 14, 2, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_721054401 {n : ℕ} (hlo : 721054401 ≤ n) (hhi : n ≤ 721376419) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 721376419 [10, 88, 42, 10, 64, 26, 60, 2, 6, 34, 0, 26, 36, 12, 2, 6, 8, 22, 2, 8, 20, 30, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_721376420 {n : ℕ} (hlo : 721376420 ≤ n) (hhi : n ≤ 721698521) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 721698521 [2, 0, 26, 22, 60, 2, 2, 66, 18, 48, 46, 2, 0, 10, 4, 32, 48, 32, 4, 6, 4, 14, 34, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_721698522 {n : ℕ} (hlo : 721698522 ≤ n) (hhi : n ≤ 722020736) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 722020736 [16, 6, 20, 10, 4, 10, 6, 38, 10, 62, 4, 6, 26, 0, 8, 38, 24, 8, 2, 2, 16, 38, 32, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_722020737 {n : ℕ} (hlo : 722020737 ≤ n) (hhi : n ≤ 722342950) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 722342950 [22, 24, 28, 8, 60, 32, 6, 42, 62, 6, 6, 0, 6, 60, 6, 22, 26, 0, 62, 2, 38, 2, 12, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_722342951 {n : ℕ} (hlo : 722342951 ≤ n) (hhi : n ≤ 722665351) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 722665351 [2, 6, 16, 4, 4, 20, 60, 20, 16, 12, 14, 0, 10, 18, 28, 42, 4, 0, 2, 28, 8, 2, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_722665352 {n : ℕ} (hlo : 722665352 ≤ n) (hhi : n ≤ 722987720) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 722987720 [16, 32, 24, 16, 8, 10, 12, 48, 14, 6, 10, 2, 34, 0, 8, 50, 4, 8, 2, 128, 18, 4, 52, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_722987721 {n : ℕ} (hlo : 722987721 ≤ n) (hhi : n ≤ 723310219) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 723310219 [4, 34, 6, 56, 0, 2, 18, 2, 6, 10, 54, 14, 16, 6, 4, 32, 18, 2, 2, 82, 8, 12, 10, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_723310220 {n : ℕ} (hlo : 723310220 ≤ n) (hhi : n ≤ 723632734) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 723632734 [2, 22, 16, 96, 14, 0, 18, 0, 24, 10, 0, 36, 26, 30, 30, 20, 40, 18, 8, 10, 0, 70, 46, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_723632735 {n : ℕ} (hlo : 723632735 ≤ n) (hhi : n ≤ 723955400) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 723955400 [16, 4, 20, 22, 16, 18, 0, 18, 40, 18, 24, 6, 14, 12, 0, 2, 38, 20, 2, 28, 26, 12, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_723955401 {n : ℕ} (hlo : 723955401 ≤ n) (hhi : n ≤ 724278110) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 724278110 [0, 98, 6, 20, 0, 28, 16, 20, 4, 26, 0, 0, 6, 4, 2, 2, 38, 80, 22, 42, 10, 2, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_724278111 {n : ℕ} (hlo : 724278111 ≤ n) (hhi : n ≤ 724600850) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 724600850 [12, 10, 8, 60, 16, 4, 36, 34, 12, 2, 4, 12, 50, 48, 8, 26, 12, 20, 38, 14, 38, 2, 40, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_724600851 {n : ℕ} (hlo : 724600851 ≤ n) (hhi : n ≤ 724923649) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 724923649 [4, 24, 14, 22, 28, 0, 22, 18, 24, 44, 90, 90, 6, 18, 20, 30, 2, 4, 20, 0, 2, 40, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_724923650 {n : ℕ} (hlo : 724923650 ≤ n) (hhi : n ≤ 725246659) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 725246659 [16, 10, 14, 0, 4, 4, 0, 4, 0, 6, 2, 4, 18, 0, 4, 8, 6, 10, 2, 8, 32, 30, 40, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_725246660 {n : ℕ} (hlo : 725246660 ≤ n) (hhi : n ≤ 725569705) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 725569705 [8, 6, 40, 22, 2, 4, 18, 6, 6, 26, 24, 10, 14, 24, 14, 12, 2, 10, 24, 26, 22, 8, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_725569706 {n : ℕ} (hlo : 725569706 ≤ n) (hhi : n ≤ 725892767) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 725892767 [32, 100, 18, 22, 4, 26, 36, 0, 14, 16, 0, 0, 20, 12, 0, 4, 14, 20, 0, 38, 20, 4, 8, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_725892768 {n : ℕ} (hlo : 725892768 ≤ n) (hhi : n ≤ 726215939) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 726215939 [22, 6, 2, 0, 8, 28, 6, 36, 12, 18, 20, 6, 40, 8, 18, 26, 10, 26, 2, 26, 20, 26, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_726215940 {n : ℕ} (hlo : 726215940 ≤ n) (hhi : n ≤ 726539209) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 726539209 [0, 22, 106, 10, 8, 6, 6, 4, 14, 28, 24, 14, 12, 22, 4, 0, 8, 4, 2, 2, 6, 4, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_726539210 {n : ℕ} (hlo : 726539210 ≤ n) (hhi : n ≤ 726862469) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 726862469 [68, 40, 16, 0, 2, 34, 8, 24, 22, 38, 4, 0, 2, 16, 82, 0, 28, 0, 46, 12, 14, 4, 4, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_726862470 {n : ℕ} (hlo : 726862470 ≤ n) (hhi : n ≤ 727185872) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 727185872 [22, 0, 10, 32, 4, 52, 24, 14, 4, 2, 64, 6, 6, 0, 26, 4, 2, 30, 32, 4, 2, 2, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_727185873 {n : ℕ} (hlo : 727185873 ≤ n) (hhi : n ≤ 727509347) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 727509347 [4, 6, 32, 18, 4, 38, 42, 0, 18, 6, 8, 10, 0, 32, 0, 2, 28, 2, 18, 2, 10, 30, 24, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_727509348 {n : ℕ} (hlo : 727509348 ≤ n) (hhi : n ≤ 727832843) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 727832843 [16, 16, 12, 56, 30, 4, 36, 10, 14, 4, 18, 42, 0, 12, 2, 26, 56, 4, 8, 12, 28, 2, 20, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_727832844 {n : ℕ} (hlo : 727832844 ≤ n) (hhi : n ≤ 728156456) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 728156456 [4, 34, 12, 16, 4, 46, 4, 0, 26, 22, 0, 54, 0, 12, 14, 22, 6, 2, 2, 26, 4, 6, 42, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_728156457 {n : ℕ} (hlo : 728156457 ≤ n) (hhi : n ≤ 728480095) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 728480095 [4, 6, 14, 4, 22, 4, 14, 4, 6, 14, 48, 0, 6, 12, 56, 0, 50, 32, 4, 44, 0, 14, 24, 70] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_728480096 {n : ℕ} (hlo : 728480096 ≤ n) (hhi : n ≤ 728803877) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 728803877 [4, 8, 4, 10, 12, 16, 4, 0, 8, 10, 2, 6, 16, 20, 38, 26, 14, 8, 38, 6, 16, 12, 24, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_728803878 {n : ℕ} (hlo : 728803878 ≤ n) (hhi : n ≤ 729127718) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 729127718 [4, 16, 4, 28, 28, 4, 2, 16, 2, 28, 12, 0, 2, 16, 68, 8, 2, 14, 22, 14, 8, 12, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_729127719 {n : ℕ} (hlo : 729127719 ≤ n) (hhi : n ≤ 729451573) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 729451573 [24, 10, 10, 4, 22, 50, 36, 2, 36, 54, 12, 4, 18, 2, 12, 4, 8, 32, 2, 38, 48, 20, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_729451574 {n : ℕ} (hlo : 729451574 ≤ n) (hhi : n ≤ 729775529) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 729775529 [28, 10, 16, 4, 10, 2, 8, 16, 8, 34, 72, 2, 10, 12, 22, 20, 12, 2, 22, 6, 4, 12, 30, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_729775530 {n : ℕ} (hlo : 729775530 ≤ n) (hhi : n ≤ 729896985) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 729896985 [42, 64, 8, 4, 16, 12, 10, 2, 82] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h719123718 : n ≤ 719445280
  · exact covered_719123718 (by omega) h719123718
  by_cases h719445281 : n ≤ 719766913
  · exact covered_719445281 (by omega) h719445281
  by_cases h719766914 : n ≤ 720088717
  · exact covered_719766914 (by omega) h719766914
  by_cases h720088718 : n ≤ 720410582
  · exact covered_720088718 (by omega) h720088718
  by_cases h720410583 : n ≤ 720732425
  · exact covered_720410583 (by omega) h720410583
  by_cases h720732426 : n ≤ 721054400
  · exact covered_720732426 (by omega) h720732426
  by_cases h721054401 : n ≤ 721376419
  · exact covered_721054401 (by omega) h721054401
  by_cases h721376420 : n ≤ 721698521
  · exact covered_721376420 (by omega) h721376420
  by_cases h721698522 : n ≤ 722020736
  · exact covered_721698522 (by omega) h721698522
  by_cases h722020737 : n ≤ 722342950
  · exact covered_722020737 (by omega) h722020737
  by_cases h722342951 : n ≤ 722665351
  · exact covered_722342951 (by omega) h722342951
  by_cases h722665352 : n ≤ 722987720
  · exact covered_722665352 (by omega) h722665352
  by_cases h722987721 : n ≤ 723310219
  · exact covered_722987721 (by omega) h722987721
  by_cases h723310220 : n ≤ 723632734
  · exact covered_723310220 (by omega) h723310220
  by_cases h723632735 : n ≤ 723955400
  · exact covered_723632735 (by omega) h723632735
  by_cases h723955401 : n ≤ 724278110
  · exact covered_723955401 (by omega) h723955401
  by_cases h724278111 : n ≤ 724600850
  · exact covered_724278111 (by omega) h724278111
  by_cases h724600851 : n ≤ 724923649
  · exact covered_724600851 (by omega) h724600851
  by_cases h724923650 : n ≤ 725246659
  · exact covered_724923650 (by omega) h724923650
  by_cases h725246660 : n ≤ 725569705
  · exact covered_725246660 (by omega) h725246660
  by_cases h725569706 : n ≤ 725892767
  · exact covered_725569706 (by omega) h725569706
  by_cases h725892768 : n ≤ 726215939
  · exact covered_725892768 (by omega) h725892768
  by_cases h726215940 : n ≤ 726539209
  · exact covered_726215940 (by omega) h726215940
  by_cases h726539210 : n ≤ 726862469
  · exact covered_726539210 (by omega) h726539210
  by_cases h726862470 : n ≤ 727185872
  · exact covered_726862470 (by omega) h726862470
  by_cases h727185873 : n ≤ 727509347
  · exact covered_727185873 (by omega) h727185873
  by_cases h727509348 : n ≤ 727832843
  · exact covered_727509348 (by omega) h727509348
  by_cases h727832844 : n ≤ 728156456
  · exact covered_727832844 (by omega) h727832844
  by_cases h728156457 : n ≤ 728480095
  · exact covered_728156457 (by omega) h728156457
  by_cases h728480096 : n ≤ 728803877
  · exact covered_728480096 (by omega) h728480096
  by_cases h728803878 : n ≤ 729127718
  · exact covered_728803878 (by omega) h728803878
  by_cases h729127719 : n ≤ 729451573
  · exact covered_729127719 (by omega) h729127719
  by_cases h729451574 : n ≤ 729775529
  · exact covered_729451574 (by omega) h729451574
  exact covered_729775530 (by omega) hhi
