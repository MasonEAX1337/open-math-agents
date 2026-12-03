import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
# Prime windows from 309,956,245 through 317,050,307
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_309956245 {n : ℕ} (hlo : 309956245 ≤ n) (hhi : n ≤ 310167381) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 310167381 [6, 24, 16, 8, 40, 46, 24, 20, 0, 28, 20, 0, 0, 4, 24, 20, 6, 38, 0, 2, 8, 8, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_310167382 {n : ℕ} (hlo : 310167382 ≤ n) (hhi : n ≤ 310378483) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 310378483 [0, 16, 28, 12, 62, 4, 48, 22, 2, 54, 12, 6, 0, 20, 6, 12, 40, 16, 50, 30, 4, 8, 0, 128] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_310378484 {n : ℕ} (hlo : 310378484 ≤ n) (hhi : n ≤ 310589781) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 310589781 [14, 24, 2, 40, 0, 10, 20, 6, 32, 20, 0, 4, 44, 4, 26, 4, 0, 8, 10, 6, 22, 14, 14, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_310589782 {n : ℕ} (hlo : 310589782 ≤ n) (hhi : n ≤ 310801155) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 310801155 [12, 0, 16, 14, 16, 36, 14, 10, 24, 6, 6, 4, 42, 0, 6, 0, 0, 26, 2, 70, 0, 8, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_310801156 {n : ℕ} (hlo : 310801156 ≤ n) (hhi : n ≤ 311012557) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 311012557 [38, 14, 30, 44, 6, 8, 10, 16, 0, 6, 16, 2, 6, 18, 0, 18, 6, 44, 6, 10, 6, 26, 8, 74] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_311012558 {n : ℕ} (hlo : 311012558 ≤ n) (hhi : n ≤ 311224066) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 311224066 [14, 12, 26, 0, 14, 18, 2, 16, 0, 4, 12, 12, 18, 48, 20, 66, 10, 2, 2, 20, 2, 8, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_311224067 {n : ℕ} (hlo : 311224067 ≤ n) (hhi : n ≤ 311435653) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 311435653 [40, 8, 10, 6, 44, 28, 12, 4, 4, 6, 4, 8, 6, 4, 0, 24, 2, 8, 12, 38, 26, 2, 32, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_311435654 {n : ℕ} (hlo : 311435654 ≤ n) (hhi : n ≤ 311647231) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 311647231 [34, 16, 34, 76, 4, 2, 10, 0, 44, 20, 4, 8, 12, 40, 8, 18, 34, 4, 14, 32, 6, 14, 2, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_311647232 {n : ℕ} (hlo : 311647232 ≤ n) (hhi : n ≤ 311858914) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 311858914 [2, 4, 12, 22, 40, 32, 0, 4, 22, 10, 8, 36, 52, 14, 40, 26, 28, 10, 36, 4, 6, 4, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_311858915 {n : ℕ} (hlo : 311858915 ≤ n) (hhi : n ≤ 312070744) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 312070744 [2, 16, 6, 52, 8, 6, 10, 10, 4, 12, 16, 6, 6, 18, 44, 6, 4, 4, 2, 6, 2, 4, 6, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_312070745 {n : ℕ} (hlo : 312070745 ≤ n) (hhi : n ≤ 312282589) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 312282589 [2, 6, 14, 22, 30, 8, 4, 10, 6, 52, 32, 4, 14, 18, 40, 12, 26, 18, 26, 28, 0, 2, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_312282590 {n : ℕ} (hlo : 312282590 ≤ n) (hhi : n ≤ 312494560) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 312494560 [52, 2, 4, 0, 10, 20, 12, 8, 6, 4, 42, 30, 14, 30, 0, 0, 24, 6, 2, 4, 0, 2, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_312494561 {n : ℕ} (hlo : 312494561 ≤ n) (hhi : n ≤ 312706563) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 312706563 [28, 2, 42, 8, 10, 12, 22, 26, 34, 0, 0, 0, 84, 14, 0, 0, 16, 20, 4, 0, 2, 10, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_312706564 {n : ℕ} (hlo : 312706564 ≤ n) (hhi : n ≤ 312918666) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 312918666 [30, 22, 34, 0, 8, 0, 26, 6, 16, 10, 2, 6, 6, 16, 0, 2, 6, 38, 50, 2, 0, 10, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_312918667 {n : ℕ} (hlo : 312918667 ≤ n) (hhi : n ≤ 313130791) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 313130791 [14, 52, 28, 26, 0, 46, 2, 0, 4, 0, 6, 0, 6, 4, 2, 28, 14, 6, 22, 6, 86, 20, 28, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_313130792 {n : ℕ} (hlo : 313130792 ≤ n) (hhi : n ≤ 313342951) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 313342951 [16, 2, 22, 34, 48, 8, 0, 28, 32, 16, 12, 26, 12, 10, 12, 24, 24, 30, 2, 38, 22, 8, 2, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_313342952 {n : ℕ} (hlo : 313342952 ≤ n) (hhi : n ≤ 313555227) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 313555227 [14, 4, 74, 22, 6, 38, 34, 10, 24, 14, 2, 16, 24, 8, 10, 0, 0, 12, 28, 0, 10, 26, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_313555228 {n : ℕ} (hlo : 313555228 ≤ n) (hhi : n ≤ 313767603) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 313767603 [12, 14, 4, 4, 0, 2, 4, 10, 60, 4, 10, 12, 20, 54, 12, 10, 8, 22, 22, 0, 4, 36, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_313767604 {n : ℕ} (hlo : 313767604 ≤ n) (hhi : n ≤ 313980070) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 313980070 [20, 0, 60, 20, 0, 2, 6, 8, 0, 16, 12, 10, 2, 4, 12, 2, 34, 8, 36, 4, 20, 0, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_313980071 {n : ℕ} (hlo : 313980071 ≤ n) (hhi : n ≤ 314192556) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 314192556 [10, 0, 42, 22, 2, 36, 20, 28, 16, 12, 0, 30, 10, 26, 0, 4, 14, 0, 14, 12, 68, 28, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_314192557 {n : ℕ} (hlo : 314192557 ≤ n) (hhi : n ≤ 314405082) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 314405082 [0, 16, 2, 0, 4, 38, 16, 24, 32, 22, 12, 0, 50, 4, 12, 50, 12, 28, 14, 4, 26, 8, 50, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_314405083 {n : ℕ} (hlo : 314405083 ≤ n) (hhi : n ≤ 314617734) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 314617734 [8, 6, 0, 10, 8, 4, 28, 4, 18, 2, 18, 12, 0, 32, 18, 30, 12, 10, 34, 48, 2, 2, 14, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_314617735 {n : ℕ} (hlo : 314617735 ≤ n) (hhi : n ≤ 314830455) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 314830455 [26, 14, 26, 40, 10, 0, 10, 8, 0, 4, 0, 4, 20, 6, 18, 22, 0, 26, 0, 4, 20, 38, 24, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_314830456 {n : ℕ} (hlo : 314830456 ≤ n) (hhi : n ≤ 315043155) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 315043155 [14, 44, 14, 22, 22, 6, 14, 24, 10, 4, 96, 22, 8, 12, 64, 24, 2, 6, 20, 6, 10, 36, 10, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_315043156 {n : ℕ} (hlo : 315043156 ≤ n) (hhi : n ≤ 315255966) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 315255966 [18, 82, 20, 24, 4, 4, 16, 16, 8, 4, 2, 0, 40, 68, 0, 4, 2, 64, 2, 26, 14, 2, 10, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_315255967 {n : ℕ} (hlo : 315255967 ≤ n) (hhi : n ≤ 315468912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 315468912 [36, 2, 6, 8, 4, 4, 12, 4, 2, 22, 26, 10, 8, 0, 12, 10, 6, 14, 42, 38, 10, 14, 50, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_315468913 {n : ℕ} (hlo : 315468913 ≤ n) (hhi : n ≤ 315681870) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 315681870 [44, 0, 4, 4, 16, 28, 0, 16, 104, 12, 6, 4, 12, 12, 24, 26, 0, 72, 8, 32, 20, 8, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_315681871 {n : ℕ} (hlo : 315681871 ≤ n) (hhi : n ≤ 315895002) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 315895002 [0, 8, 4, 18, 16, 16, 20, 6, 10, 2, 8, 6, 10, 0, 12, 6, 0, 14, 2, 24, 28, 14, 2, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_315895003 {n : ℕ} (hlo : 315895003 ≤ n) (hhi : n ≤ 316108083) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 316108083 [6, 62, 66, 10, 56, 0, 10, 14, 4, 6, 22, 14, 60, 10, 24, 2, 6, 40, 20, 20, 10, 6, 4, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_316108084 {n : ℕ} (hlo : 316108084 ≤ n) (hhi : n ≤ 316321269) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 316321269 [6, 2, 0, 20, 46, 22, 12, 8, 16, 102, 16, 18, 8, 16, 0, 18, 20, 24, 44, 12, 2, 4, 20, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_316321270 {n : ℕ} (hlo : 316321270 ≤ n) (hhi : n ≤ 316534537) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 316534537 [6, 50, 6, 8, 46, 40, 12, 28, 14, 0, 12, 0, 28, 2, 18, 28, 2, 28, 10, 18, 26, 26, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_316534538 {n : ℕ} (hlo : 316534538 ≤ n) (hhi : n ≤ 316747917) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 316747917 [4, 26, 20, 4, 18, 8, 36, 2, 10, 10, 8, 16, 2, 28, 44, 10, 8, 16, 26, 4, 0, 2, 34, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_316747918 {n : ℕ} (hlo : 316747918 ≤ n) (hhi : n ≤ 316961361) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 316961361 [8, 2, 10, 2, 48, 2, 24, 16, 2, 12, 10, 8, 22, 6, 0, 14, 12, 4, 52, 14, 0, 10, 44, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_316961362 {n : ℕ} (hlo : 316961362 ≤ n) (hhi : n ≤ 317050307) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 317050307 [2, 18, 4, 76, 6, 4, 10, 22, 20, 6] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro n hlo hhi
  by_cases h309956245 : n ≤ 310167381
  · exact covered_309956245 (by omega) h309956245
  by_cases h310167382 : n ≤ 310378483
  · exact covered_310167382 (by omega) h310167382
  by_cases h310378484 : n ≤ 310589781
  · exact covered_310378484 (by omega) h310378484
  by_cases h310589782 : n ≤ 310801155
  · exact covered_310589782 (by omega) h310589782
  by_cases h310801156 : n ≤ 311012557
  · exact covered_310801156 (by omega) h310801156
  by_cases h311012558 : n ≤ 311224066
  · exact covered_311012558 (by omega) h311012558
  by_cases h311224067 : n ≤ 311435653
  · exact covered_311224067 (by omega) h311224067
  by_cases h311435654 : n ≤ 311647231
  · exact covered_311435654 (by omega) h311435654
  by_cases h311647232 : n ≤ 311858914
  · exact covered_311647232 (by omega) h311647232
  by_cases h311858915 : n ≤ 312070744
  · exact covered_311858915 (by omega) h311858915
  by_cases h312070745 : n ≤ 312282589
  · exact covered_312070745 (by omega) h312070745
  by_cases h312282590 : n ≤ 312494560
  · exact covered_312282590 (by omega) h312282590
  by_cases h312494561 : n ≤ 312706563
  · exact covered_312494561 (by omega) h312494561
  by_cases h312706564 : n ≤ 312918666
  · exact covered_312706564 (by omega) h312706564
  by_cases h312918667 : n ≤ 313130791
  · exact covered_312918667 (by omega) h312918667
  by_cases h313130792 : n ≤ 313342951
  · exact covered_313130792 (by omega) h313130792
  by_cases h313342952 : n ≤ 313555227
  · exact covered_313342952 (by omega) h313342952
  by_cases h313555228 : n ≤ 313767603
  · exact covered_313555228 (by omega) h313555228
  by_cases h313767604 : n ≤ 313980070
  · exact covered_313767604 (by omega) h313767604
  by_cases h313980071 : n ≤ 314192556
  · exact covered_313980071 (by omega) h313980071
  by_cases h314192557 : n ≤ 314405082
  · exact covered_314192557 (by omega) h314192557
  by_cases h314405083 : n ≤ 314617734
  · exact covered_314405083 (by omega) h314405083
  by_cases h314617735 : n ≤ 314830455
  · exact covered_314617735 (by omega) h314617735
  by_cases h314830456 : n ≤ 315043155
  · exact covered_314830456 (by omega) h314830456
  by_cases h315043156 : n ≤ 315255966
  · exact covered_315043156 (by omega) h315043156
  by_cases h315255967 : n ≤ 315468912
  · exact covered_315255967 (by omega) h315255967
  by_cases h315468913 : n ≤ 315681870
  · exact covered_315468913 (by omega) h315468913
  by_cases h315681871 : n ≤ 315895002
  · exact covered_315681871 (by omega) h315681871
  by_cases h315895003 : n ≤ 316108083
  · exact covered_315895003 (by omega) h315895003
  by_cases h316108084 : n ≤ 316321269
  · exact covered_316108084 (by omega) h316108084
  by_cases h316321270 : n ≤ 316534537
  · exact covered_316321270 (by omega) h316321270
  by_cases h316534538 : n ≤ 316747917
  · exact covered_316534538 (by omega) h316534538
  by_cases h316747918 : n ≤ 316961361
  · exact covered_316747918 (by omega) h316747918
  exact covered_316961362 (by omega) hhi
