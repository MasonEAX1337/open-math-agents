import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-!
# Prime windows from 368,918,264 through 376,654,463
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_368918264 {n : ℕ} (hlo : 368918264 ≤ n) (hhi : n ≤ 369148507) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 369148507 [56, 10, 18, 36, 10, 16, 70, 28, 2, 18, 50, 0, 2, 6, 36, 58, 32, 6, 54, 8, 2, 12, 44, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_369148508 {n : ℕ} (hlo : 369148508 ≤ n) (hhi : n ≤ 369378925) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 369378925 [34, 68, 20, 26, 16, 0, 4, 8, 0, 20, 22, 12, 26, 0, 0, 34, 6, 0, 20, 26, 6, 8, 20, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_369378926 {n : ℕ} (hlo : 369378926 ≤ n) (hhi : n ≤ 369609424) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 369609424 [38, 34, 30, 0, 2, 4, 4, 0, 4, 2, 58, 2, 4, 0, 2, 0, 78, 22, 8, 30, 2, 2, 26, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_369609425 {n : ℕ} (hlo : 369609425 ≤ n) (hhi : n ≤ 369839946) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 369839946 [32, 14, 4, 8, 0, 68, 6, 26, 12, 38, 4, 80, 10, 6, 8, 10, 8, 18, 22, 16, 30, 2, 32, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_369839947 {n : ℕ} (hlo : 369839947 ≤ n) (hhi : n ≤ 370070560) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 370070560 [2, 0, 32, 24, 20, 78, 28, 20, 4, 4, 4, 2, 10, 26, 12, 10, 6, 8, 10, 34, 2, 54, 2, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_370070561 {n : ℕ} (hlo : 370070561 ≤ n) (hhi : n ≤ 370301293) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 370301293 [4, 2, 12, 16, 0, 14, 46, 22, 0, 10, 2, 14, 28, 24, 8, 6, 4, 32, 12, 32, 6, 14, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_370301294 {n : ℕ} (hlo : 370301294 ≤ n) (hhi : n ≤ 370531944) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 370531944 [14, 20, 2, 12, 26, 28, 30, 2, 4, 42, 20, 32, 54, 54, 28, 18, 42, 20, 16, 10, 50, 44, 68, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_370531945 {n : ℕ} (hlo : 370531945 ≤ n) (hhi : n ≤ 370762786) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 370762786 [18, 10, 0, 6, 80, 0, 14, 18, 2, 22, 36, 34, 30, 18, 0, 14, 4, 0, 32, 24, 8, 16, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_370762787 {n : ℕ} (hlo : 370762787 ≤ n) (hhi : n ≤ 370993699) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 370993699 [2, 26, 28, 8, 10, 6, 8, 34, 18, 8, 12, 42, 24, 24, 12, 6, 10, 0, 0, 34, 42, 28, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_370993700 {n : ℕ} (hlo : 370993700 ≤ n) (hhi : n ≤ 371224707) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 371224707 [2, 8, 4, 4, 2, 16, 24, 16, 8, 36, 16, 12, 18, 58, 14, 0, 10, 18, 20, 8, 6, 20, 28, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_371224708 {n : ℕ} (hlo : 371224708 ≤ n) (hhi : n ≤ 371455825) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 371455825 [12, 4, 8, 28, 8, 0, 4, 14, 4, 0, 22, 0, 10, 26, 28, 0, 6, 24, 8, 12, 4, 14, 8, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_371455826 {n : ℕ} (hlo : 371455826 ≤ n) (hhi : n ≤ 371686930) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 371686930 [38, 4, 8, 4, 14, 30, 34, 4, 16, 8, 96, 10, 6, 12, 18, 36, 6, 8, 0, 0, 56, 32, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_371686931 {n : ℕ} (hlo : 371686931 ≤ n) (hhi : n ≤ 371918143) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 371918143 [4, 0, 4, 2, 6, 2, 34, 10, 10, 4, 4, 2, 22, 2, 60, 30, 42, 6, 82, 8, 14, 22, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_371918144 {n : ℕ} (hlo : 371918144 ≤ n) (hhi : n ≤ 372149421) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 372149421 [20, 4, 6, 0, 34, 10, 16, 26, 10, 30, 10, 40, 0, 24, 2, 40, 0, 8, 4, 28, 6, 4, 18, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_372149422 {n : ℕ} (hlo : 372149422 ≤ n) (hhi : n ≤ 372380754) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 372380754 [14, 0, 4, 10, 38, 16, 10, 18, 14, 30, 44, 24, 8, 4, 38, 16, 50, 0, 0, 38, 18, 4, 8, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_372380755 {n : ℕ} (hlo : 372380755 ≤ n) (hhi : n ≤ 372612202) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 372612202 [0, 14, 40, 8, 60, 4, 10, 8, 28, 12, 2, 8, 12, 12, 28, 0, 0, 12, 14, 0, 4, 8, 0, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_372612203 {n : ℕ} (hlo : 372612203 ≤ n) (hhi : n ≤ 372843709) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 372843709 [14, 2, 20, 0, 2, 0, 28, 4, 16, 32, 10, 0, 2, 16, 30, 6, 0, 8, 42, 2, 32, 60, 8, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_372843710 {n : ℕ} (hlo : 372843710 ≤ n) (hhi : n ≤ 373075324) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 373075324 [28, 0, 10, 2, 0, 16, 2, 4, 6, 2, 4, 44, 12, 4, 26, 4, 8, 0, 16, 14, 8, 52, 8, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_373075325 {n : ℕ} (hlo : 373075325 ≤ n) (hhi : n ≤ 373307005) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 373307005 [22, 20, 0, 4, 22, 18, 10, 22, 20, 12, 4, 12, 6, 10, 0, 6, 6, 24, 50, 12, 20, 4, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_373307006 {n : ℕ} (hlo : 373307006 ≤ n) (hhi : n ≤ 373538694) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 373538694 [28, 8, 0, 16, 52, 4, 10, 6, 4, 16, 32, 0, 56, 12, 10, 6, 44, 48, 0, 54, 2, 10, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_373538695 {n : ℕ} (hlo : 373538695 ≤ n) (hhi : n ≤ 373770415) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 373770415 [12, 16, 6, 24, 4, 50, 6, 38, 36, 2, 10, 26, 58, 24, 60, 20, 6, 12, 12, 30, 14, 14, 16, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_373770416 {n : ℕ} (hlo : 373770416 ≤ n) (hhi : n ≤ 374002315) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 374002315 [20, 4, 2, 2, 10, 6, 26, 0, 4, 8, 54, 0, 4, 12, 0, 14, 10, 14, 18, 12, 32, 2, 34, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_374002316 {n : ℕ} (hlo : 374002316 ≤ n) (hhi : n ≤ 374234238) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 374234238 [40, 62, 2, 22, 8, 4, 54, 16, 14, 4, 10, 2, 0, 10, 8, 60, 4, 2, 10, 4, 14, 14, 0, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_374234239 {n : ℕ} (hlo : 374234239 ≤ n) (hhi : n ≤ 374466240) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 374466240 [0, 10, 2, 2, 54, 26, 6, 10, 4, 32, 18, 6, 94, 0, 30, 38, 18, 0, 0, 2, 2, 6, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_374466241 {n : ℕ} (hlo : 374466241 ≤ n) (hhi : n ≤ 374698312) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 374698312 [54, 8, 14, 66, 20, 16, 0, 4, 4, 16, 8, 12, 6, 8, 4, 8, 36, 58, 6, 8, 16, 0, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_374698313 {n : ℕ} (hlo : 374698313 ≤ n) (hhi : n ≤ 374930523) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 374930523 [4, 20, 6, 10, 12, 22, 14, 16, 18, 2, 6, 4, 2, 0, 16, 2, 6, 48, 0, 32, 6, 2, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_374930524 {n : ℕ} (hlo : 374930524 ≤ n) (hhi : n ≤ 375162681) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 375162681 [20, 14, 2, 2, 88, 24, 20, 42, 16, 2, 34, 18, 6, 20, 48, 4, 72, 24, 0, 8, 4, 12, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_375162682 {n : ℕ} (hlo : 375162682 ≤ n) (hhi : n ≤ 375394984) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 375394984 [12, 20, 40, 2, 0, 14, 16, 6, 38, 0, 10, 36, 24, 12, 6, 0, 0, 0, 12, 0, 14, 38, 56, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_375394985 {n : ℕ} (hlo : 375394985 ≤ n) (hhi : n ≤ 375627399) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 375627399 [16, 0, 14, 12, 2, 0, 2, 4, 18, 40, 38, 2, 0, 0, 0, 0, 54, 6, 16, 2, 4, 14, 8, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_375627400 {n : ℕ} (hlo : 375627400 ≤ n) (hhi : n ≤ 375859827) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 375859827 [6, 32, 2, 6, 8, 10, 24, 38, 10, 4, 4, 0, 56, 10, 8, 60, 4, 6, 8, 26, 8, 18, 40, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_375859828 {n : ℕ} (hlo : 375859828 ≤ n) (hhi : n ≤ 376092348) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 376092348 [14, 26, 24, 4, 22, 0, 34, 8, 6, 64, 2, 0, 12, 0, 24, 0, 32, 6, 6, 26, 2, 8, 20, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_376092349 {n : ℕ} (hlo : 376092349 ≤ n) (hhi : n ≤ 376324984) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 376324984 [8, 12, 16, 8, 4, 16, 6, 4, 16, 4, 26, 24, 12, 8, 10, 12, 32, 0, 16, 2, 8, 14, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_376324985 {n : ℕ} (hlo : 376324985 ≤ n) (hhi : n ≤ 376557502) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 376557502 [52, 14, 14, 20, 34, 10, 0, 22, 8, 48, 110, 14, 4, 8, 36, 12, 52, 32, 28, 2, 50, 38, 20, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_376557503 {n : ℕ} (hlo : 376557503 ≤ n) (hhi : n ≤ 376654463) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 376654463 [2, 28, 26, 16, 20, 10, 6, 28, 8, 10] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro n hlo hhi
  by_cases h368918264 : n ≤ 369148507
  · exact covered_368918264 (by omega) h368918264
  by_cases h369148508 : n ≤ 369378925
  · exact covered_369148508 (by omega) h369148508
  by_cases h369378926 : n ≤ 369609424
  · exact covered_369378926 (by omega) h369378926
  by_cases h369609425 : n ≤ 369839946
  · exact covered_369609425 (by omega) h369609425
  by_cases h369839947 : n ≤ 370070560
  · exact covered_369839947 (by omega) h369839947
  by_cases h370070561 : n ≤ 370301293
  · exact covered_370070561 (by omega) h370070561
  by_cases h370301294 : n ≤ 370531944
  · exact covered_370301294 (by omega) h370301294
  by_cases h370531945 : n ≤ 370762786
  · exact covered_370531945 (by omega) h370531945
  by_cases h370762787 : n ≤ 370993699
  · exact covered_370762787 (by omega) h370762787
  by_cases h370993700 : n ≤ 371224707
  · exact covered_370993700 (by omega) h370993700
  by_cases h371224708 : n ≤ 371455825
  · exact covered_371224708 (by omega) h371224708
  by_cases h371455826 : n ≤ 371686930
  · exact covered_371455826 (by omega) h371455826
  by_cases h371686931 : n ≤ 371918143
  · exact covered_371686931 (by omega) h371686931
  by_cases h371918144 : n ≤ 372149421
  · exact covered_371918144 (by omega) h371918144
  by_cases h372149422 : n ≤ 372380754
  · exact covered_372149422 (by omega) h372149422
  by_cases h372380755 : n ≤ 372612202
  · exact covered_372380755 (by omega) h372380755
  by_cases h372612203 : n ≤ 372843709
  · exact covered_372612203 (by omega) h372612203
  by_cases h372843710 : n ≤ 373075324
  · exact covered_372843710 (by omega) h372843710
  by_cases h373075325 : n ≤ 373307005
  · exact covered_373075325 (by omega) h373075325
  by_cases h373307006 : n ≤ 373538694
  · exact covered_373307006 (by omega) h373307006
  by_cases h373538695 : n ≤ 373770415
  · exact covered_373538695 (by omega) h373538695
  by_cases h373770416 : n ≤ 374002315
  · exact covered_373770416 (by omega) h373770416
  by_cases h374002316 : n ≤ 374234238
  · exact covered_374002316 (by omega) h374002316
  by_cases h374234239 : n ≤ 374466240
  · exact covered_374234239 (by omega) h374234239
  by_cases h374466241 : n ≤ 374698312
  · exact covered_374466241 (by omega) h374466241
  by_cases h374698313 : n ≤ 374930523
  · exact covered_374698313 (by omega) h374698313
  by_cases h374930524 : n ≤ 375162681
  · exact covered_374930524 (by omega) h374930524
  by_cases h375162682 : n ≤ 375394984
  · exact covered_375162682 (by omega) h375162682
  by_cases h375394985 : n ≤ 375627399
  · exact covered_375394985 (by omega) h375394985
  by_cases h375627400 : n ≤ 375859827
  · exact covered_375627400 (by omega) h375627400
  by_cases h375859828 : n ≤ 376092348
  · exact covered_375859828 (by omega) h375859828
  by_cases h376092349 : n ≤ 376324984
  · exact covered_376092349 (by omega) h376092349
  by_cases h376324985 : n ≤ 376557502
  · exact covered_376324985 (by omega) h376324985
  exact covered_376557503 (by omega) hhi
