import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1

/-!
# Prime windows from 937,665,626 through 949,962,936
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_937665626 {n : ℕ} (hlo : 937665626 ≤ n) (hhi : n ≤ 938032970) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 938032970 [4, 28, 6, 52, 8, 4, 0, 14, 12, 6, 8, 14, 6, 4, 0, 38, 2, 20, 4, 46, 18, 14, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_938032971 {n : ℕ} (hlo : 938032971 ≤ n) (hhi : n ≤ 938400311) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 938400311 [4, 16, 6, 20, 40, 2, 0, 40, 0, 12, 28, 18, 28, 42, 32, 4, 62, 14, 40, 34, 4, 14, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_938400312 {n : ℕ} (hlo : 938400312 ≤ n) (hhi : n ≤ 938767796) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 938767796 [10, 30, 4, 8, 4, 12, 6, 8, 4, 0, 4, 0, 40, 20, 6, 26, 2, 4, 2, 12, 16, 10, 22, 86] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_938767797 {n : ℕ} (hlo : 938767797 ≤ n) (hhi : n ≤ 939135292) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 939135292 [12, 4, 0, 0, 30, 16, 8, 12, 42, 36, 2, 54, 4, 6, 20, 34, 44, 68, 16, 2, 10, 22, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_939135293 {n : ℕ} (hlo : 939135293 ≤ n) (hhi : n ≤ 939502856) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 939502856 [56, 12, 12, 4, 0, 2, 6, 36, 6, 22, 2, 4, 30, 22, 30, 32, 38, 20, 42, 2, 6, 46, 32, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_939502857 {n : ℕ} (hlo : 939502857 ≤ n) (hhi : n ≤ 939870532) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 939870532 [34, 10, 48, 2, 0, 16, 2, 24, 40, 0, 8, 2, 8, 14, 20, 34, 0, 20, 0, 56, 10, 16, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_939870533 {n : ℕ} (hlo : 939870533 ≤ n) (hhi : n ≤ 940238201) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 940238201 [8, 6, 100, 12, 8, 12, 0, 30, 34, 56, 0, 10, 6, 112, 0, 2, 10, 54, 10, 0, 14, 12, 32, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_940238202 {n : ℕ} (hlo : 940238202 ≤ n) (hhi : n ≤ 940605934) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 940605934 [40, 6, 40, 2, 16, 0, 14, 24, 46, 6, 8, 2, 44, 22, 6, 64, 8, 24, 4, 100, 22, 4, 48, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_940605935 {n : ℕ} (hlo : 940605935 ≤ n) (hhi : n ≤ 940973896) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 940973896 [16, 2, 6, 2, 12, 12, 10, 0, 14, 22, 4, 20, 24, 10, 12, 4, 0, 10, 14, 24, 10, 14, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_940973897 {n : ℕ} (hlo : 940973897 ≤ n) (hhi : n ≤ 941341852) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 941341852 [56, 4, 26, 18, 12, 58, 6, 6, 8, 10, 32, 10, 24, 2, 22, 2, 6, 4, 22, 2, 16, 12, 2, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_941341853 {n : ℕ} (hlo : 941341853 ≤ n) (hhi : n ≤ 941709802) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 941709802 [26, 40, 32, 10, 30, 2, 28, 44, 12, 6, 48, 26, 4, 26, 78, 10, 6, 32, 28, 24, 2, 4, 28, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_941709803 {n : ℕ} (hlo : 941709803 ≤ n) (hhi : n ≤ 942077917) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 942077917 [8, 22, 12, 32, 16, 54, 18, 0, 20, 28, 8, 28, 30, 4, 6, 8, 4, 2, 14, 0, 4, 8, 24, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_942077918 {n : ℕ} (hlo : 942077918 ≤ n) (hhi : n ≤ 942446071) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 942446071 [8, 54, 30, 12, 16, 14, 48, 10, 36, 6, 4, 12, 4, 14, 42, 2, 34, 12, 12, 4, 46, 10, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_942446072 {n : ℕ} (hlo : 942446072 ≤ n) (hhi : n ≤ 942814228) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 942814228 [10, 20, 62, 16, 48, 12, 8, 46, 14, 54, 0, 26, 22, 30, 2, 10, 26, 66, 4, 24, 16, 46, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_942814229 {n : ℕ} (hlo : 942814229 ≤ n) (hhi : n ≤ 943182545) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 943182545 [16, 14, 8, 0, 22, 38, 18, 22, 0, 2, 36, 4, 6, 20, 14, 10, 54, 32, 0, 4, 22, 10, 14, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_943182546 {n : ℕ} (hlo : 943182546 ≤ n) (hhi : n ≤ 943550953) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 943550953 [18, 26, 14, 4, 2, 12, 0, 12, 4, 26, 20, 8, 38, 12, 26, 20, 16, 24, 0, 8, 4, 22, 16, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_943550954 {n : ℕ} (hlo : 943550954 ≤ n) (hhi : n ≤ 943919428) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 943919428 [14, 58, 12, 12, 18, 18, 26, 10, 26, 4, 2, 38, 2, 10, 6, 10, 12, 22, 4, 4, 4, 2, 28, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_943919429 {n : ℕ} (hlo : 943919429 ≤ n) (hhi : n ≤ 944287954) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 944287954 [28, 22, 16, 8, 6, 42, 0, 6, 16, 8, 14, 0, 26, 22, 14, 20, 8, 6, 4, 6, 2, 70, 36, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_944287955 {n : ℕ} (hlo : 944287955 ≤ n) (hhi : n ≤ 944656571) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 944656571 [62, 6, 4, 20, 10, 8, 6, 36, 0, 16, 4, 14, 30, 14, 2, 10, 12, 2, 28, 42, 8, 16, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_944656572 {n : ℕ} (hlo : 944656572 ≤ n) (hhi : n ≤ 945025207) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 945025207 [6, 44, 86, 12, 4, 8, 12, 16, 14, 24, 0, 16, 24, 38, 28, 24, 4, 36, 0, 38, 6, 22, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_945025208 {n : ℕ} (hlo : 945025208 ≤ n) (hhi : n ≤ 945393952) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 945393952 [4, 32, 2, 6, 36, 6, 22, 20, 28, 26, 30, 16, 42, 14, 4, 6, 14, 2, 6, 20, 4, 18, 16, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_945393953 {n : ℕ} (hlo : 945393953 ≤ n) (hhi : n ≤ 945762815) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 945762815 [4, 8, 14, 16, 12, 0, 18, 8, 34, 6, 4, 12, 4, 12, 32, 10, 0, 4, 44, 4, 12, 20, 22, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_945762816 {n : ℕ} (hlo : 945762816 ≤ n) (hhi : n ≤ 946131676) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 946131676 [0, 8, 54, 26, 6, 18, 6, 12, 0, 0, 18, 182, 14, 10, 0, 16, 2, 38, 14, 6, 8, 6, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_946131677 {n : ℕ} (hlo : 946131677 ≤ n) (hhi : n ≤ 946500683) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 946500683 [4, 16, 4, 20, 36, 54, 10, 0, 2, 0, 6, 16, 14, 2, 8, 30, 4, 8, 2, 4, 30, 22, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_946500684 {n : ℕ} (hlo : 946500684 ≤ n) (hhi : n ≤ 946869686) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 946869686 [0, 26, 6, 44, 12, 4, 8, 10, 0, 38, 2, 14, 60, 10, 30, 22, 12, 46, 42, 6, 22, 38, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_946869687 {n : ℕ} (hlo : 946869687 ≤ n) (hhi : n ≤ 947238764) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 947238764 [24, 2, 42, 22, 18, 12, 12, 66, 0, 18, 6, 22, 0, 4, 14, 0, 50, 38, 44, 0, 8, 0, 26, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_947238765 {n : ℕ} (hlo : 947238765 ≤ n) (hhi : n ≤ 947607860) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 947607860 [36, 2, 66, 4, 48, 26, 42, 18, 10, 86, 0, 8, 24, 8, 68, 8, 10, 26, 14, 8, 6, 2, 16, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_947607861 {n : ℕ} (hlo : 947607861 ≤ n) (hhi : n ≤ 947977090) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 947977090 [40, 64, 42, 16, 36, 0, 6, 12, 20, 28, 14, 26, 0, 10, 6, 4, 18, 34, 8, 34, 16, 4, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_947977091 {n : ℕ} (hlo : 947977091 ≤ n) (hhi : n ≤ 948346412) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 948346412 [20, 10, 0, 16, 2, 12, 0, 0, 24, 28, 8, 20, 62, 66, 28, 2, 6, 40, 12, 6, 16, 2, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_948346413 {n : ℕ} (hlo : 948346413 ≤ n) (hhi : n ≤ 948715766) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 948715766 [72, 20, 36, 0, 4, 32, 6, 6, 12, 18, 4, 32, 2, 26, 32, 40, 6, 32, 14, 0, 10, 16, 38, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_948715767 {n : ℕ} (hlo : 948715767 ≤ n) (hhi : n ≤ 949085243) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 949085243 [6, 32, 0, 24, 16, 32, 22, 6, 14, 6, 28, 2, 14, 4, 6, 14, 20, 28, 0, 10, 6, 28, 2, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_949085244 {n : ℕ} (hlo : 949085244 ≤ n) (hhi : n ≤ 949454767) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 949454767 [0, 22, 2, 20, 36, 34, 0, 8, 0, 24, 36, 0, 22, 12, 4, 80, 36, 14, 38, 6, 2, 22, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_949454768 {n : ℕ} (hlo : 949454768 ≤ n) (hhi : n ≤ 949824293) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 949824293 [8, 48, 106, 0, 12, 0, 16, 6, 12, 24, 0, 16, 32, 84, 22, 6, 8, 58, 26, 22, 22, 10, 10, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_949824294 {n : ℕ} (hlo : 949824294 ≤ n) (hhi : n ≤ 949962936) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 949962936 [0, 4, 10, 4, 6, 38, 4, 42, 0] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n hlo hhi
  by_cases h937665626 : n ≤ 938032970
  · exact covered_937665626 (by omega) h937665626
  by_cases h938032971 : n ≤ 938400311
  · exact covered_938032971 (by omega) h938032971
  by_cases h938400312 : n ≤ 938767796
  · exact covered_938400312 (by omega) h938400312
  by_cases h938767797 : n ≤ 939135292
  · exact covered_938767797 (by omega) h938767797
  by_cases h939135293 : n ≤ 939502856
  · exact covered_939135293 (by omega) h939135293
  by_cases h939502857 : n ≤ 939870532
  · exact covered_939502857 (by omega) h939502857
  by_cases h939870533 : n ≤ 940238201
  · exact covered_939870533 (by omega) h939870533
  by_cases h940238202 : n ≤ 940605934
  · exact covered_940238202 (by omega) h940238202
  by_cases h940605935 : n ≤ 940973896
  · exact covered_940605935 (by omega) h940605935
  by_cases h940973897 : n ≤ 941341852
  · exact covered_940973897 (by omega) h940973897
  by_cases h941341853 : n ≤ 941709802
  · exact covered_941341853 (by omega) h941341853
  by_cases h941709803 : n ≤ 942077917
  · exact covered_941709803 (by omega) h941709803
  by_cases h942077918 : n ≤ 942446071
  · exact covered_942077918 (by omega) h942077918
  by_cases h942446072 : n ≤ 942814228
  · exact covered_942446072 (by omega) h942446072
  by_cases h942814229 : n ≤ 943182545
  · exact covered_942814229 (by omega) h942814229
  by_cases h943182546 : n ≤ 943550953
  · exact covered_943182546 (by omega) h943182546
  by_cases h943550954 : n ≤ 943919428
  · exact covered_943550954 (by omega) h943550954
  by_cases h943919429 : n ≤ 944287954
  · exact covered_943919429 (by omega) h943919429
  by_cases h944287955 : n ≤ 944656571
  · exact covered_944287955 (by omega) h944287955
  by_cases h944656572 : n ≤ 945025207
  · exact covered_944656572 (by omega) h944656572
  by_cases h945025208 : n ≤ 945393952
  · exact covered_945025208 (by omega) h945025208
  by_cases h945393953 : n ≤ 945762815
  · exact covered_945393953 (by omega) h945393953
  by_cases h945762816 : n ≤ 946131676
  · exact covered_945762816 (by omega) h945762816
  by_cases h946131677 : n ≤ 946500683
  · exact covered_946131677 (by omega) h946131677
  by_cases h946500684 : n ≤ 946869686
  · exact covered_946500684 (by omega) h946500684
  by_cases h946869687 : n ≤ 947238764
  · exact covered_946869687 (by omega) h946869687
  by_cases h947238765 : n ≤ 947607860
  · exact covered_947238765 (by omega) h947238765
  by_cases h947607861 : n ≤ 947977090
  · exact covered_947607861 (by omega) h947607861
  by_cases h947977091 : n ≤ 948346412
  · exact covered_947977091 (by omega) h947977091
  by_cases h948346413 : n ≤ 948715766
  · exact covered_948346413 (by omega) h948346413
  by_cases h948715767 : n ≤ 949085243
  · exact covered_948715767 (by omega) h948715767
  by_cases h949085244 : n ≤ 949454767
  · exact covered_949085244 (by omega) h949085244
  by_cases h949454768 : n ≤ 949824293
  · exact covered_949454768 (by omega) h949454768
  exact covered_949824294 (by omega) hhi
