import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1

/-!
# Prime windows from 134,573,622 through 139,259,474
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_134573622 {n : ℕ} (hlo : 134573622 ≤ n) (hhi : n ≤ 134712679) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 134712679 [0, 8, 0, 4, 46, 6, 4, 12, 6, 24, 8, 34, 18, 8, 16, 14, 36, 8, 8, 56, 8, 22, 28, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_134712680 {n : ℕ} (hlo : 134712680 ≤ n) (hhi : n ≤ 134851826) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 134851826 [22, 14, 6, 40, 2, 8, 52, 0, 8, 18, 0, 12, 22, 22, 2, 6, 8, 8, 4, 2, 50, 2, 40, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_134851827 {n : ℕ} (hlo : 134851827 ≤ n) (hhi : n ≤ 134991014) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 134991014 [6, 28, 10, 28, 14, 6, 2, 30, 16, 2, 6, 0, 40, 4, 38, 12, 110, 2, 4, 24, 8, 34, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_134991015 {n : ℕ} (hlo : 134991015 ≤ n) (hhi : n ≤ 135130292) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 135130292 [6, 2, 12, 2, 16, 12, 2, 0, 16, 24, 32, 28, 36, 50, 14, 4, 24, 2, 14, 28, 2, 26, 30, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_135130293 {n : ℕ} (hlo : 135130293 ≤ n) (hhi : n ≤ 135269579) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 135269579 [46, 18, 10, 38, 40, 8, 24, 0, 10, 48, 66, 30, 6, 22, 18, 16, 30, 26, 16, 12, 10, 10, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_135269580 {n : ℕ} (hlo : 135269580 ≤ n) (hhi : n ≤ 135409045) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 135409045 [12, 10, 2, 4, 0, 0, 18, 16, 12, 24, 6, 12, 30, 26, 2, 4, 18, 26, 20, 16, 8, 2, 24, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_135409046 {n : ℕ} (hlo : 135409046 ≤ n) (hhi : n ≤ 135548570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 135548570 [10, 8, 0, 46, 8, 20, 28, 14, 12, 30, 4, 50, 4, 2, 28, 12, 2, 14, 10, 8, 0, 12, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_135548571 {n : ℕ} (hlo : 135548571 ≤ n) (hhi : n ≤ 135688169) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 135688169 [78, 10, 22, 2, 6, 6, 16, 18, 44, 4, 30, 6, 0, 4, 8, 2, 12, 10, 2, 2, 0, 6, 28, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_135688170 {n : ℕ} (hlo : 135688170 ≤ n) (hhi : n ≤ 135827789) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 135827789 [22, 24, 4, 32, 16, 26, 36, 6, 28, 2, 4, 36, 36, 14, 10, 44, 12, 2, 2, 8, 44, 4, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_135827790 {n : ℕ} (hlo : 135827790 ≤ n) (hhi : n ≤ 135967460) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 135967460 [18, 20, 10, 0, 38, 6, 14, 0, 16, 0, 6, 14, 72, 24, 20, 76, 2, 2, 26, 54, 10, 40, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_135967461 {n : ℕ} (hlo : 135967461 ≤ n) (hhi : n ≤ 136107275) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 136107275 [0, 4, 4, 8, 0, 4, 24, 0, 2, 4, 26, 10, 24, 8, 2, 8, 34, 30, 2, 70, 6, 48, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_136107276 {n : ℕ} (hlo : 136107276 ≤ n) (hhi : n ≤ 136247158) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 136247158 [18, 68, 12, 8, 6, 10, 12, 6, 20, 4, 2, 4, 26, 4, 8, 2, 20, 28, 6, 2, 34, 26, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_136247159 {n : ℕ} (hlo : 136247159 ≤ n) (hhi : n ≤ 136387154) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 136387154 [14, 0, 4, 34, 10, 14, 24, 36, 2, 0, 16, 0, 26, 18, 12, 4, 6, 4, 8, 8, 2, 0, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_136387155 {n : ℕ} (hlo : 136387155 ≤ n) (hhi : n ≤ 136527187) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 136527187 [0, 26, 0, 16, 4, 34, 60, 4, 12, 0, 14, 4, 6, 6, 4, 0, 4, 24, 4, 18, 10, 24, 28, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_136527188 {n : ℕ} (hlo : 136527188 ≤ n) (hhi : n ≤ 136667179) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 136667179 [28, 4, 2, 28, 30, 74, 24, 8, 0, 6, 90, 36, 30, 0, 0, 26, 40, 24, 8, 50, 4, 6, 16, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_136667180 {n : ℕ} (hlo : 136667180 ≤ n) (hhi : n ≤ 136807333) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 136807333 [22, 28, 32, 22, 0, 16, 4, 2, 18, 4, 0, 54, 2, 0, 20, 0, 34, 18, 2, 16, 20, 8, 14, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_136807334 {n : ℕ} (hlo : 136807334 ≤ n) (hhi : n ≤ 136947550) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 136947550 [10, 32, 10, 28, 10, 6, 18, 4, 32, 16, 14, 10, 6, 18, 64, 12, 44, 4, 2, 2, 12, 22, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_136947551 {n : ℕ} (hlo : 136947551 ≤ n) (hhi : n ≤ 137087833) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 137087833 [2, 24, 10, 28, 2, 12, 42, 6, 12, 24, 18, 10, 6, 0, 14, 26, 4, 18, 2, 74, 20, 8, 22, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_137087834 {n : ℕ} (hlo : 137087834 ≤ n) (hhi : n ≤ 137228108) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 137228108 [14, 12, 44, 34, 16, 30, 46, 62, 4, 0, 6, 32, 4, 32, 12, 10, 110, 8, 18, 4, 30, 4, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_137228109 {n : ℕ} (hlo : 137228109 ≤ n) (hhi : n ≤ 137368535) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 137368535 [4, 0, 32, 10, 12, 8, 0, 6, 38, 22, 32, 10, 6, 8, 72, 4, 8, 8, 38, 24, 22, 0, 28, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_137368536 {n : ℕ} (hlo : 137368536 ≤ n) (hhi : n ≤ 137509069) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 137509069 [18, 88, 2, 18, 14, 24, 4, 8, 6, 6, 4, 2, 6, 16, 2, 28, 24, 10, 2, 24, 2, 4, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_137509070 {n : ℕ} (hlo : 137509070 ≤ n) (hhi : n ≤ 137649692) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 137649692 [38, 10, 6, 2, 4, 6, 4, 2, 0, 6, 4, 8, 28, 38, 12, 34, 24, 4, 2, 20, 32, 2, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_137649693 {n : ℕ} (hlo : 137649693 ≤ n) (hhi : n ≤ 137790389) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 137790389 [22, 18, 20, 18, 2, 6, 4, 0, 12, 0, 0, 2, 6, 24, 20, 38, 32, 12, 14, 2, 20, 2, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_137790390 {n : ℕ} (hlo : 137790390 ≤ n) (hhi : n ≤ 137931077) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 137931077 [36, 14, 0, 46, 50, 0, 4, 14, 18, 12, 24, 0, 4, 14, 0, 28, 26, 42, 44, 4, 6, 2, 42, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_137931078 {n : ℕ} (hlo : 137931078 ≤ n) (hhi : n ≤ 138071890) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 138071890 [12, 8, 16, 18, 14, 30, 22, 14, 4, 2, 4, 0, 14, 4, 10, 18, 26, 34, 2, 18, 10, 2, 16, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_138071891 {n : ℕ} (hlo : 138071891 ≤ n) (hhi : n ≤ 138212665) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 138212665 [40, 2, 12, 16, 8, 6, 4, 92, 34, 30, 6, 36, 60, 24, 68, 8, 14, 34, 2, 14, 2, 0, 48, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_138212666 {n : ℕ} (hlo : 138212666 ≤ n) (hhi : n ≤ 138353638) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 138353638 [34, 14, 28, 6, 2, 0, 30, 0, 6, 0, 0, 12, 0, 16, 4, 0, 8, 40, 20, 0, 28, 0, 22, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_138353639 {n : ℕ} (hlo : 138353639 ≤ n) (hhi : n ≤ 138494606) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 138494606 [16, 26, 40, 6, 2, 30, 10, 32, 4, 26, 4, 6, 6, 36, 52, 24, 22, 32, 20, 8, 12, 32, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_138494607 {n : ℕ} (hlo : 138494607 ≤ n) (hhi : n ≤ 138635663) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 138635663 [42, 40, 10, 10, 4, 14, 6, 68, 12, 16, 2, 12, 10, 14, 24, 46, 14, 0, 8, 32, 2, 4, 38, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_138635664 {n : ℕ} (hlo : 138635664 ≤ n) (hhi : n ≤ 138776809) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 138776809 [6, 10, 2, 0, 2, 0, 22, 20, 10, 6, 0, 6, 8, 40, 20, 8, 20, 4, 36, 28, 12, 32, 22, 84] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_138776810 {n : ℕ} (hlo : 138776810 ≤ n) (hhi : n ≤ 138917987) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 138917987 [10, 14, 16, 58, 12, 2, 44, 10, 6, 42, 8, 0, 18, 4, 4, 6, 22, 12, 56, 22, 68, 12, 18, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_138917988 {n : ℕ} (hlo : 138917988 ≤ n) (hhi : n ≤ 139059251) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 139059251 [16, 24, 22, 64, 8, 12, 36, 0, 16, 8, 12, 30, 0, 76, 52, 0, 4, 0, 4, 2, 0, 14, 46, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_139059252 {n : ℕ} (hlo : 139059252 ≤ n) (hhi : n ≤ 139200545) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 139200545 [4, 4, 40, 6, 8, 42, 84, 4, 6, 8, 4, 26, 0, 48, 6, 14, 40, 32, 36, 8, 4, 18, 34, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_139200546 {n : ℕ} (hlo : 139200546 ≤ n) (hhi : n ≤ 139259474) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 139259474 [4, 10, 30, 38, 12, 16, 4, 8, 12, 18] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro n hlo hhi
  by_cases h134573622 : n ≤ 134712679
  · exact covered_134573622 (by omega) h134573622
  by_cases h134712680 : n ≤ 134851826
  · exact covered_134712680 (by omega) h134712680
  by_cases h134851827 : n ≤ 134991014
  · exact covered_134851827 (by omega) h134851827
  by_cases h134991015 : n ≤ 135130292
  · exact covered_134991015 (by omega) h134991015
  by_cases h135130293 : n ≤ 135269579
  · exact covered_135130293 (by omega) h135130293
  by_cases h135269580 : n ≤ 135409045
  · exact covered_135269580 (by omega) h135269580
  by_cases h135409046 : n ≤ 135548570
  · exact covered_135409046 (by omega) h135409046
  by_cases h135548571 : n ≤ 135688169
  · exact covered_135548571 (by omega) h135548571
  by_cases h135688170 : n ≤ 135827789
  · exact covered_135688170 (by omega) h135688170
  by_cases h135827790 : n ≤ 135967460
  · exact covered_135827790 (by omega) h135827790
  by_cases h135967461 : n ≤ 136107275
  · exact covered_135967461 (by omega) h135967461
  by_cases h136107276 : n ≤ 136247158
  · exact covered_136107276 (by omega) h136107276
  by_cases h136247159 : n ≤ 136387154
  · exact covered_136247159 (by omega) h136247159
  by_cases h136387155 : n ≤ 136527187
  · exact covered_136387155 (by omega) h136387155
  by_cases h136527188 : n ≤ 136667179
  · exact covered_136527188 (by omega) h136527188
  by_cases h136667180 : n ≤ 136807333
  · exact covered_136667180 (by omega) h136667180
  by_cases h136807334 : n ≤ 136947550
  · exact covered_136807334 (by omega) h136807334
  by_cases h136947551 : n ≤ 137087833
  · exact covered_136947551 (by omega) h136947551
  by_cases h137087834 : n ≤ 137228108
  · exact covered_137087834 (by omega) h137087834
  by_cases h137228109 : n ≤ 137368535
  · exact covered_137228109 (by omega) h137228109
  by_cases h137368536 : n ≤ 137509069
  · exact covered_137368536 (by omega) h137368536
  by_cases h137509070 : n ≤ 137649692
  · exact covered_137509070 (by omega) h137509070
  by_cases h137649693 : n ≤ 137790389
  · exact covered_137649693 (by omega) h137649693
  by_cases h137790390 : n ≤ 137931077
  · exact covered_137790390 (by omega) h137790390
  by_cases h137931078 : n ≤ 138071890
  · exact covered_137931078 (by omega) h137931078
  by_cases h138071891 : n ≤ 138212665
  · exact covered_138071891 (by omega) h138071891
  by_cases h138212666 : n ≤ 138353638
  · exact covered_138212666 (by omega) h138212666
  by_cases h138353639 : n ≤ 138494606
  · exact covered_138353639 (by omega) h138353639
  by_cases h138494607 : n ≤ 138635663
  · exact covered_138494607 (by omega) h138494607
  by_cases h138635664 : n ≤ 138776809
  · exact covered_138635664 (by omega) h138635664
  by_cases h138776810 : n ≤ 138917987
  · exact covered_138776810 (by omega) h138776810
  by_cases h138917988 : n ≤ 139059251
  · exact covered_138917988 (by omega) h138917988
  by_cases h139059252 : n ≤ 139200545
  · exact covered_139059252 (by omega) h139059252
  exact covered_139200546 (by omega) hhi
