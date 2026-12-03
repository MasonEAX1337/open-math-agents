import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1

/-!
# Prime windows from 475,687,123 through 484,467,034
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_475687123 {n : ℕ} (hlo : 475687123 ≤ n) (hhi : n ≤ 475948774) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 475948774 [2, 2, 18, 8, 14, 4, 4, 2, 0, 10, 34, 2, 0, 4, 18, 46, 8, 4, 50, 0, 12, 4, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_475948775 {n : ℕ} (hlo : 475948775 ≤ n) (hhi : n ≤ 476210392) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 476210392 [2, 14, 2, 14, 10, 8, 6, 42, 20, 22, 16, 42, 22, 4, 20, 48, 6, 2, 42, 46, 12, 42, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_476210393 {n : ℕ} (hlo : 476210393 ≤ n) (hhi : n ≤ 476472174) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 476472174 [28, 8, 6, 22, 0, 22, 2, 4, 10, 4, 4, 22, 2, 0, 4, 24, 4, 12, 18, 14, 16, 26, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_476472175 {n : ℕ} (hlo : 476472175 ≤ n) (hhi : n ≤ 476733952) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 476733952 [20, 18, 22, 26, 26, 8, 50, 4, 8, 24, 4, 22, 26, 6, 10, 4, 14, 4, 48, 8, 4, 0, 42, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_476733953 {n : ℕ} (hlo : 476733953 ≤ n) (hhi : n ≤ 476995816) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 476995816 [2, 22, 42, 16, 14, 0, 52, 2, 6, 28, 2, 4, 0, 4, 10, 102, 12, 24, 16, 24, 0, 2, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_476995817 {n : ℕ} (hlo : 476995817 ≤ n) (hhi : n ≤ 477257745) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 477257745 [26, 16, 8, 6, 38, 26, 14, 4, 16, 6, 4, 14, 28, 34, 36, 10, 30, 2, 22, 8, 46, 2, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_477257746 {n : ℕ} (hlo : 477257746 ≤ n) (hhi : n ≤ 477519742) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 477519742 [0, 46, 14, 2, 30, 28, 36, 22, 18, 52, 2, 6, 4, 20, 16, 14, 10, 6, 2, 22, 20, 34, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_477519743 {n : ℕ} (hlo : 477519743 ≤ n) (hhi : n ≤ 477781803) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 477781803 [16, 36, 2, 2, 32, 34, 20, 2, 6, 40, 10, 2, 4, 28, 4, 18, 60, 18, 6, 14, 0, 10, 38, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_477781804 {n : ℕ} (hlo : 477781804 ≤ n) (hhi : n ≤ 478043943) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 478043943 [14, 24, 58, 2, 2, 18, 2, 12, 40, 14, 30, 8, 4, 22, 22, 26, 10, 18, 24, 0, 26, 6, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_478043944 {n : ℕ} (hlo : 478043944 ≤ n) (hhi : n ≤ 478306195) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 478306195 [0, 22, 24, 2, 10, 6, 16, 10, 20, 48, 10, 34, 22, 32, 0, 4, 8, 0, 6, 4, 6, 12, 18, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_478306196 {n : ℕ} (hlo : 478306196 ≤ n) (hhi : n ≤ 478568524) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 478568524 [10, 6, 2, 26, 38, 26, 34, 8, 30, 28, 2, 4, 6, 52, 2, 14, 6, 6, 10, 2, 6, 0, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_478568525 {n : ℕ} (hlo : 478568525 ≤ n) (hhi : n ≤ 478830886) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 478830886 [2, 62, 50, 10, 24, 4, 12, 6, 10, 14, 12, 14, 6, 14, 16, 14, 12, 30, 30, 6, 30, 6, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_478830887 {n : ℕ} (hlo : 478830887 ≤ n) (hhi : n ≤ 479093344) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 479093344 [34, 2, 14, 2, 8, 30, 44, 28, 18, 28, 46, 26, 0, 2, 0, 0, 16, 30, 0, 8, 18, 0, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_479093345 {n : ℕ} (hlo : 479093345 ≤ n) (hhi : n ≤ 479355862) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 479355862 [8, 2, 2, 14, 20, 4, 0, 0, 4, 2, 4, 6, 2, 24, 100, 78, 4, 20, 10, 0, 18, 8, 34, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_479355863 {n : ℕ} (hlo : 479355863 ≤ n) (hhi : n ≤ 479618415) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 479618415 [8, 4, 24, 14, 10, 68, 26, 46, 8, 6, 2, 16, 4, 4, 16, 30, 0, 50, 16, 20, 0, 4, 32, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_479618416 {n : ℕ} (hlo : 479618416 ≤ n) (hhi : n ≤ 479881123) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 479881123 [2, 30, 2, 10, 2, 18, 2, 18, 28, 22, 2, 18, 2, 4, 34, 26, 0, 34, 2, 18, 10, 0, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_479881124 {n : ℕ} (hlo : 479881124 ≤ n) (hhi : n ≤ 480143842) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 480143842 [68, 4, 8, 12, 4, 8, 14, 4, 14, 6, 26, 24, 10, 4, 20, 50, 54, 12, 30, 12, 6, 22, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_480143843 {n : ℕ} (hlo : 480143843 ≤ n) (hhi : n ≤ 480406603) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 480406603 [26, 16, 18, 16, 2, 56, 32, 2, 16, 34, 28, 6, 26, 16, 0, 22, 8, 16, 20, 28, 48, 38, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_480406604 {n : ℕ} (hlo : 480406604 ≤ n) (hhi : n ≤ 480669484) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 480669484 [10, 14, 12, 10, 2, 0, 38, 34, 0, 2, 10, 18, 46, 2, 16, 6, 12, 14, 10, 26, 34, 32, 30, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_480669485 {n : ℕ} (hlo : 480669485 ≤ n) (hhi : n ≤ 480932425) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 480932425 [20, 14, 76, 8, 2, 0, 22, 14, 4, 6, 14, 12, 4, 28, 22, 0, 40, 0, 24, 62, 4, 12, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_480932426 {n : ℕ} (hlo : 480932426 ≤ n) (hhi : n ≤ 481195453) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 481195453 [4, 2, 30, 28, 2, 8, 0, 0, 14, 6, 16, 46, 28, 8, 34, 2, 0, 12, 6, 48, 40, 2, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_481195454 {n : ℕ} (hlo : 481195454 ≤ n) (hhi : n ≤ 481458465) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 481458465 [8, 26, 46, 0, 2, 26, 10, 4, 22, 40, 4, 38, 18, 4, 20, 78, 14, 64, 8, 16, 6, 8, 30, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_481458466 {n : ℕ} (hlo : 481458466 ≤ n) (hhi : n ≤ 481721595) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 481721595 [44, 12, 4, 54, 2, 8, 40, 44, 18, 4, 16, 8, 6, 34, 8, 26, 4, 8, 52, 20, 6, 28, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_481721596 {n : ℕ} (hlo : 481721596 ≤ n) (hhi : n ≤ 481984797) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 481984797 [72, 22, 14, 12, 8, 16, 6, 16, 58, 46, 0, 28, 4, 14, 18, 0, 0, 4, 42, 20, 28, 6, 14, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_481984798 {n : ℕ} (hlo : 481984798 ≤ n) (hhi : n ≤ 482248084) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 482248084 [2, 32, 36, 26, 4, 6, 2, 18, 34, 22, 4, 14, 0, 58, 10, 24, 12, 12, 0, 22, 18, 38, 4, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_482248085 {n : ℕ} (hlo : 482248085 ≤ n) (hhi : n ≤ 482511444) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 482511444 [16, 14, 56, 2, 30, 14, 16, 44, 0, 38, 34, 16, 4, 18, 4, 22, 18, 12, 18, 6, 14, 6, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_482511445 {n : ℕ} (hlo : 482511445 ≤ n) (hhi : n ≤ 482774902) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 482774902 [8, 12, 2, 28, 72, 8, 4, 4, 2, 18, 26, 12, 40, 2, 10, 12, 2, 18, 64, 2, 10, 6, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_482774903 {n : ℕ} (hlo : 482774903 ≤ n) (hhi : n ≤ 483038428) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 483038428 [46, 6, 32, 26, 14, 4, 8, 20, 4, 0, 32, 24, 8, 4, 6, 22, 6, 12, 32, 22, 30, 14, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_483038429 {n : ℕ} (hlo : 483038429 ≤ n) (hhi : n ≤ 483301983) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 483301983 [10, 14, 2, 14, 56, 38, 2, 16, 92, 30, 2, 22, 4, 18, 14, 20, 0, 24, 4, 12, 26, 40, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_483301984 {n : ℕ} (hlo : 483301984 ≤ n) (hhi : n ≤ 483565576) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 483565576 [6, 4, 80, 24, 14, 2, 14, 18, 10, 44, 42, 2, 42, 100, 4, 34, 6, 2, 16, 0, 0, 12, 8, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_483565577 {n : ℕ} (hlo : 483565577 ≤ n) (hhi : n ≤ 483829255) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 483829255 [62, 2, 14, 4, 0, 34, 6, 0, 2, 36, 8, 54, 124, 26, 6, 28, 24, 8, 42, 4, 12, 2, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_483829256 {n : ℕ} (hlo : 483829256 ≤ n) (hhi : n ≤ 484093108) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 484093108 [10, 12, 16, 14, 20, 0, 4, 10, 4, 20, 0, 46, 2, 4, 4, 42, 2, 4, 0, 2, 46, 30, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_484093109 {n : ℕ} (hlo : 484093109 ≤ n) (hhi : n ≤ 484357041) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 484357041 [4, 6, 28, 24, 2, 4, 0, 52, 12, 14, 12, 14, 24, 14, 6, 4, 6, 6, 8, 18, 6, 4, 14, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_484357042 {n : ℕ} (hlo : 484357042 ≤ n) (hhi : n ≤ 484467034) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 484467034 [32, 8, 6, 4, 14, 6, 14, 30, 2, 6] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro n hlo hhi
  by_cases h475687123 : n ≤ 475948774
  · exact covered_475687123 (by omega) h475687123
  by_cases h475948775 : n ≤ 476210392
  · exact covered_475948775 (by omega) h475948775
  by_cases h476210393 : n ≤ 476472174
  · exact covered_476210393 (by omega) h476210393
  by_cases h476472175 : n ≤ 476733952
  · exact covered_476472175 (by omega) h476472175
  by_cases h476733953 : n ≤ 476995816
  · exact covered_476733953 (by omega) h476733953
  by_cases h476995817 : n ≤ 477257745
  · exact covered_476995817 (by omega) h476995817
  by_cases h477257746 : n ≤ 477519742
  · exact covered_477257746 (by omega) h477257746
  by_cases h477519743 : n ≤ 477781803
  · exact covered_477519743 (by omega) h477519743
  by_cases h477781804 : n ≤ 478043943
  · exact covered_477781804 (by omega) h477781804
  by_cases h478043944 : n ≤ 478306195
  · exact covered_478043944 (by omega) h478043944
  by_cases h478306196 : n ≤ 478568524
  · exact covered_478306196 (by omega) h478306196
  by_cases h478568525 : n ≤ 478830886
  · exact covered_478568525 (by omega) h478568525
  by_cases h478830887 : n ≤ 479093344
  · exact covered_478830887 (by omega) h478830887
  by_cases h479093345 : n ≤ 479355862
  · exact covered_479093345 (by omega) h479093345
  by_cases h479355863 : n ≤ 479618415
  · exact covered_479355863 (by omega) h479355863
  by_cases h479618416 : n ≤ 479881123
  · exact covered_479618416 (by omega) h479618416
  by_cases h479881124 : n ≤ 480143842
  · exact covered_479881124 (by omega) h479881124
  by_cases h480143843 : n ≤ 480406603
  · exact covered_480143843 (by omega) h480143843
  by_cases h480406604 : n ≤ 480669484
  · exact covered_480406604 (by omega) h480406604
  by_cases h480669485 : n ≤ 480932425
  · exact covered_480669485 (by omega) h480669485
  by_cases h480932426 : n ≤ 481195453
  · exact covered_480932426 (by omega) h480932426
  by_cases h481195454 : n ≤ 481458465
  · exact covered_481195454 (by omega) h481195454
  by_cases h481458466 : n ≤ 481721595
  · exact covered_481458466 (by omega) h481458466
  by_cases h481721596 : n ≤ 481984797
  · exact covered_481721596 (by omega) h481721596
  by_cases h481984798 : n ≤ 482248084
  · exact covered_481984798 (by omega) h481984798
  by_cases h482248085 : n ≤ 482511444
  · exact covered_482248085 (by omega) h482248085
  by_cases h482511445 : n ≤ 482774902
  · exact covered_482511445 (by omega) h482511445
  by_cases h482774903 : n ≤ 483038428
  · exact covered_482774903 (by omega) h482774903
  by_cases h483038429 : n ≤ 483301983
  · exact covered_483038429 (by omega) h483038429
  by_cases h483301984 : n ≤ 483565576
  · exact covered_483301984 (by omega) h483301984
  by_cases h483565577 : n ≤ 483829255
  · exact covered_483565577 (by omega) h483565577
  by_cases h483829256 : n ≤ 484093108
  · exact covered_483829256 (by omega) h483829256
  by_cases h484093109 : n ≤ 484357041
  · exact covered_484093109 (by omega) h484093109
  exact covered_484357042 (by omega) hhi
