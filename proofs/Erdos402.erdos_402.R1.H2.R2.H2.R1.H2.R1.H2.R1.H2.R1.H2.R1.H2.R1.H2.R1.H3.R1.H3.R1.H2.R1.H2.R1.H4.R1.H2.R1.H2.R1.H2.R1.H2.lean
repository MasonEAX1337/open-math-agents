import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Prime windows from 416,508,090 through 424,725,839
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_416508090 {n : ℕ} (hlo : 416508090 ≤ n) (hhi : n ≤ 416752793) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 416752793 [0, 10, 10, 38, 42, 0, 22, 62, 36, 22, 26, 12, 12, 14, 8, 20, 36, 44, 4, 36, 2, 0, 46, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_416752794 {n : ℕ} (hlo : 416752794 ≤ n) (hhi : n ≤ 416997647) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 416997647 [4, 0, 4, 4, 22, 34, 38, 0, 4, 2, 66, 6, 12, 6, 4, 2, 14, 0, 32, 2, 22, 46, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_416997648 {n : ℕ} (hlo : 416997648 ≤ n) (hhi : n ≤ 417242533) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 417242533 [22, 24, 26, 36, 52, 6, 6, 0, 10, 18, 18, 24, 36, 4, 2, 8, 48, 22, 0, 22, 30, 0, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_417242534 {n : ℕ} (hlo : 417242534 ≤ n) (hhi : n ≤ 417487526) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 417487526 [8, 0, 64, 2, 4, 18, 24, 20, 10, 2, 24, 6, 34, 14, 2, 22, 26, 0, 8, 22, 2, 10, 10, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_417487527 {n : ℕ} (hlo : 417487527 ≤ n) (hhi : n ≤ 417732490) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 417732490 [30, 20, 70, 4, 18, 34, 36, 18, 2, 16, 18, 8, 6, 2, 12, 8, 10, 2, 108, 80, 2, 24, 10, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_417732491 {n : ℕ} (hlo : 417732491 ≤ n) (hhi : n ≤ 417977663) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 417977663 [20, 0, 34, 14, 4, 32, 12, 12, 18, 22, 2, 24, 22, 4, 2, 20, 0, 2, 8, 2, 2, 10, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_417977664 {n : ℕ} (hlo : 417977664 ≤ n) (hhi : n ≤ 418222925) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 418222925 [6, 10, 2, 10, 22, 6, 0, 0, 0, 8, 6, 24, 22, 8, 4, 6, 10, 0, 20, 14, 14, 4, 34, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_418222926 {n : ℕ} (hlo : 418222926 ≤ n) (hhi : n ≤ 418468135) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 418468135 [0, 16, 28, 4, 4, 38, 42, 6, 36, 56, 52, 20, 4, 8, 12, 20, 2, 50, 22, 0, 8, 4, 16, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_418468136 {n : ℕ} (hlo : 418468136 ≤ n) (hhi : n ≤ 418713433) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 418713433 [62, 4, 0, 58, 2, 6, 6, 42, 52, 0, 12, 0, 0, 14, 12, 2, 8, 46, 36, 10, 6, 40, 26, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_418713434 {n : ℕ} (hlo : 418713434 ≤ n) (hhi : n ≤ 418958756) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 418958756 [38, 64, 4, 6, 34, 4, 16, 20, 10, 12, 0, 18, 0, 12, 58, 6, 8, 14, 44, 4, 60, 80, 16, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_418958757 {n : ℕ} (hlo : 418958757 ≤ n) (hhi : n ≤ 419204204) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 419204204 [16, 10, 6, 28, 16, 14, 2, 6, 10, 0, 14, 12, 30, 6, 14, 56, 72, 2, 22, 20, 30, 22, 16, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_419204205 {n : ℕ} (hlo : 419204205 ≤ n) (hhi : n ≤ 419449745) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 419449745 [22, 22, 10, 6, 4, 14, 30, 8, 6, 18, 6, 10, 6, 14, 6, 14, 4, 32, 12, 68, 34, 26, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_419449746 {n : ℕ} (hlo : 419449746 ≤ n) (hhi : n ≤ 419695369) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 419695369 [18, 4, 20, 34, 22, 0, 28, 20, 18, 16, 24, 44, 12, 16, 22, 18, 26, 2, 2, 2, 4, 2, 16, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_419695370 {n : ℕ} (hlo : 419695370 ≤ n) (hhi : n ≤ 419941028) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 419941028 [16, 4, 62, 0, 76, 20, 0, 24, 24, 24, 20, 22, 18, 8, 14, 0, 4, 12, 8, 8, 16, 42, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_419941029 {n : ℕ} (hlo : 419941029 ≤ n) (hhi : n ≤ 420186815) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 420186815 [10, 12, 32, 28, 58, 24, 6, 0, 18, 24, 24, 4, 6, 0, 4, 14, 6, 4, 2, 8, 20, 12, 4, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_420186816 {n : ℕ} (hlo : 420186816 ≤ n) (hhi : n ≤ 420432649) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 420432649 [4, 10, 4, 6, 8, 0, 52, 30, 26, 12, 22, 32, 18, 30, 6, 4, 18, 8, 8, 32, 22, 36, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_420432650 {n : ℕ} (hlo : 420432650 ≤ n) (hhi : n ≤ 420678554) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 420678554 [46, 22, 4, 4, 20, 0, 12, 0, 6, 16, 8, 22, 8, 12, 0, 26, 28, 48, 2, 16, 12, 20, 22, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_420678555 {n : ℕ} (hlo : 420678555 ≤ n) (hhi : n ≤ 420924524) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 420924524 [36, 8, 30, 8, 16, 0, 16, 2, 22, 0, 12, 6, 12, 24, 2, 2, 26, 14, 56, 32, 8, 28, 50, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_420924525 {n : ℕ} (hlo : 420924525 ≤ n) (hhi : n ≤ 421170568) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 421170568 [88, 16, 4, 16, 18, 20, 8, 0, 10, 36, 12, 20, 0, 42, 12, 8, 2, 34, 2, 2, 24, 4, 4, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_421170569 {n : ℕ} (hlo : 421170569 ≤ n) (hhi : n ≤ 421416734) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 421416734 [10, 50, 16, 0, 8, 0, 88, 0, 2, 18, 28, 2, 0, 4, 10, 2, 2, 14, 12, 10, 6, 20, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_421416735 {n : ℕ} (hlo : 421416735 ≤ n) (hhi : n ≤ 421662953) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 421662953 [12, 4, 10, 20, 42, 4, 6, 4, 14, 40, 2, 0, 22, 6, 50, 4, 6, 22, 0, 44, 28, 0, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_421662954 {n : ℕ} (hlo : 421662954 ≤ n) (hhi : n ≤ 421909214) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 421909214 [0, 10, 26, 30, 26, 24, 30, 4, 2, 6, 6, 24, 28, 6, 8, 64, 30, 8, 2, 10, 20, 6, 16, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_421909215 {n : ℕ} (hlo : 421909215 ≤ n) (hhi : n ≤ 422155568) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 422155568 [40, 10, 12, 4, 14, 0, 0, 4, 60, 2, 40, 6, 12, 14, 2, 26, 24, 14, 4, 8, 0, 32, 0, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_422155569 {n : ℕ} (hlo : 422155569 ≤ n) (hhi : n ≤ 422401937) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 422401937 [16, 0, 34, 8, 0, 8, 18, 0, 12, 8, 90, 12, 34, 20, 2, 0, 38, 16, 42, 8, 22, 68, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_422401938 {n : ℕ} (hlo : 422401938 ≤ n) (hhi : n ≤ 422648441) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 422648441 [12, 4, 34, 8, 0, 4, 10, 6, 18, 0, 6, 32, 6, 4, 14, 20, 22, 38, 26, 8, 30, 2, 30, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_422648442 {n : ℕ} (hlo : 422648442 ≤ n) (hhi : n ≤ 422894899) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 422894899 [16, 4, 90, 32, 0, 2, 80, 4, 54, 2, 10, 2, 52, 20, 8, 48, 8, 16, 0, 38, 8, 40, 20, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_422894900 {n : ℕ} (hlo : 422894900 ≤ n) (hhi : n ≤ 423141485) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 423141485 [26, 72, 2, 0, 10, 26, 8, 12, 6, 10, 8, 0, 54, 12, 66, 32, 8, 8, 10, 24, 20, 2, 16, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_423141486 {n : ℕ} (hlo : 423141486 ≤ n) (hhi : n ≤ 423388193) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 423388193 [22, 48, 4, 14, 12, 28, 30, 10, 12, 14, 16, 2, 10, 8, 32, 2, 14, 2, 12, 44, 8, 8, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_423388194 {n : ℕ} (hlo : 423388194 ≤ n) (hhi : n ≤ 423634991) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 423634991 [4, 28, 4, 6, 10, 2, 60, 0, 54, 0, 50, 18, 0, 24, 6, 2, 22, 8, 0, 2, 2, 20, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_423634992 {n : ℕ} (hlo : 423634992 ≤ n) (hhi : n ≤ 423881881) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 423881881 [34, 6, 34, 28, 4, 4, 16, 0, 6, 6, 26, 16, 18, 2, 0, 8, 28, 20, 12, 8, 4, 12, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_423881882 {n : ℕ} (hlo : 423881882 ≤ n) (hhi : n ≤ 424128764) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 424128764 [4, 8, 0, 38, 12, 22, 54, 18, 34, 8, 4, 2, 16, 36, 14, 28, 42, 4, 2, 36, 8, 20, 0, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_424128765 {n : ℕ} (hlo : 424128765 ≤ n) (hhi : n ≤ 424375792) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 424375792 [16, 12, 10, 22, 2, 28, 20, 4, 0, 20, 16, 6, 2, 6, 6, 14, 10, 0, 56, 4, 32, 18, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_424375793 {n : ℕ} (hlo : 424375793 ≤ n) (hhi : n ≤ 424622858) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 424622858 [16, 8, 66, 4, 28, 10, 4, 8, 16, 12, 0, 6, 6, 32, 0, 26, 44, 14, 28, 26, 6, 2, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_424622859 {n : ℕ} (hlo : 424622859 ≤ n) (hhi : n ≤ 424725839) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 424725839 [6, 46, 22, 16, 22, 4, 4, 0, 0, 8] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hlo hhi
  by_cases h416508090 : n ≤ 416752793
  · exact covered_416508090 (by omega) h416508090
  by_cases h416752794 : n ≤ 416997647
  · exact covered_416752794 (by omega) h416752794
  by_cases h416997648 : n ≤ 417242533
  · exact covered_416997648 (by omega) h416997648
  by_cases h417242534 : n ≤ 417487526
  · exact covered_417242534 (by omega) h417242534
  by_cases h417487527 : n ≤ 417732490
  · exact covered_417487527 (by omega) h417487527
  by_cases h417732491 : n ≤ 417977663
  · exact covered_417732491 (by omega) h417732491
  by_cases h417977664 : n ≤ 418222925
  · exact covered_417977664 (by omega) h417977664
  by_cases h418222926 : n ≤ 418468135
  · exact covered_418222926 (by omega) h418222926
  by_cases h418468136 : n ≤ 418713433
  · exact covered_418468136 (by omega) h418468136
  by_cases h418713434 : n ≤ 418958756
  · exact covered_418713434 (by omega) h418713434
  by_cases h418958757 : n ≤ 419204204
  · exact covered_418958757 (by omega) h418958757
  by_cases h419204205 : n ≤ 419449745
  · exact covered_419204205 (by omega) h419204205
  by_cases h419449746 : n ≤ 419695369
  · exact covered_419449746 (by omega) h419449746
  by_cases h419695370 : n ≤ 419941028
  · exact covered_419695370 (by omega) h419695370
  by_cases h419941029 : n ≤ 420186815
  · exact covered_419941029 (by omega) h419941029
  by_cases h420186816 : n ≤ 420432649
  · exact covered_420186816 (by omega) h420186816
  by_cases h420432650 : n ≤ 420678554
  · exact covered_420432650 (by omega) h420432650
  by_cases h420678555 : n ≤ 420924524
  · exact covered_420678555 (by omega) h420678555
  by_cases h420924525 : n ≤ 421170568
  · exact covered_420924525 (by omega) h420924525
  by_cases h421170569 : n ≤ 421416734
  · exact covered_421170569 (by omega) h421170569
  by_cases h421416735 : n ≤ 421662953
  · exact covered_421416735 (by omega) h421416735
  by_cases h421662954 : n ≤ 421909214
  · exact covered_421662954 (by omega) h421662954
  by_cases h421909215 : n ≤ 422155568
  · exact covered_421909215 (by omega) h421909215
  by_cases h422155569 : n ≤ 422401937
  · exact covered_422155569 (by omega) h422155569
  by_cases h422401938 : n ≤ 422648441
  · exact covered_422401938 (by omega) h422401938
  by_cases h422648442 : n ≤ 422894899
  · exact covered_422648442 (by omega) h422648442
  by_cases h422894900 : n ≤ 423141485
  · exact covered_422894900 (by omega) h422894900
  by_cases h423141486 : n ≤ 423388193
  · exact covered_423141486 (by omega) h423141486
  by_cases h423388194 : n ≤ 423634991
  · exact covered_423388194 (by omega) h423388194
  by_cases h423634992 : n ≤ 423881881
  · exact covered_423634992 (by omega) h423634992
  by_cases h423881882 : n ≤ 424128764
  · exact covered_423881882 (by omega) h423881882
  by_cases h424128765 : n ≤ 424375792
  · exact covered_424128765 (by omega) h424128765
  by_cases h424375793 : n ≤ 424622858
  · exact covered_424375793 (by omega) h424375793
  exact covered_424622859 (by omega) hhi
