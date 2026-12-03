import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-!
# Prime windows from 493,316,091 through 502,245,156
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_493316091 {n : ℕ} (hlo : 493316091 ≤ n) (hhi : n ≤ 493582475) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 493582475 [4, 18, 6, 0, 54, 2, 14, 10, 24, 34, 38, 14, 20, 10, 8, 52, 0, 4, 28, 16, 4, 0, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_493582476 {n : ℕ} (hlo : 493582476 ≤ n) (hhi : n ≤ 493848962) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 493848962 [18, 0, 28, 0, 14, 0, 16, 44, 26, 6, 28, 0, 22, 2, 0, 38, 16, 4, 30, 2, 4, 8, 12, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_493848963 {n : ℕ} (hlo : 493848963 ≤ n) (hhi : n ≤ 494115366) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 494115366 [28, 32, 46, 24, 2, 26, 2, 6, 10, 8, 0, 46, 0, 154, 48, 4, 2, 42, 46, 16, 32, 0, 2, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_494115367 {n : ℕ} (hlo : 494115367 ≤ n) (hhi : n ≤ 494381958) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 494381958 [12, 12, 66, 42, 8, 18, 8, 14, 4, 26, 14, 50, 2, 38, 6, 4, 14, 4, 4, 12, 26, 0, 18, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_494381959 {n : ℕ} (hlo : 494381959 ≤ n) (hhi : n ≤ 494648642) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 494648642 [0, 2, 10, 0, 8, 2, 6, 10, 26, 6, 40, 0, 34, 32, 0, 50, 10, 6, 26, 6, 10, 10, 48, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_494648643 {n : ℕ} (hlo : 494648643 ≤ n) (hhi : n ≤ 494915393) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 494915393 [6, 10, 0, 14, 4, 16, 0, 4, 36, 20, 26, 2, 10, 16, 16, 46, 70, 10, 22, 2, 22, 12, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_494915394 {n : ℕ} (hlo : 494915394 ≤ n) (hhi : n ≤ 495182132) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 495182132 [6, 12, 34, 2, 76, 22, 56, 0, 4, 0, 20, 10, 18, 0, 32, 30, 38, 22, 22, 46, 6, 36, 4, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_495182133 {n : ℕ} (hlo : 495182133 ≤ n) (hhi : n ≤ 495449015) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 495449015 [6, 24, 6, 24, 0, 8, 6, 2, 2, 10, 26, 6, 2, 6, 16, 8, 0, 4, 32, 48, 50, 60, 38, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_495449016 {n : ℕ} (hlo : 495449016 ≤ n) (hhi : n ≤ 495715938) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 495715938 [0, 0, 72, 22, 48, 2, 28, 8, 12, 22, 8, 0, 112, 14, 4, 34, 10, 4, 18, 4, 4, 18, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_495715939 {n : ℕ} (hlo : 495715939 ≤ n) (hhi : n ≤ 495982899) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 495982899 [0, 12, 20, 24, 18, 42, 2, 10, 26, 0, 44, 8, 56, 36, 86, 28, 16, 10, 0, 10, 40, 36, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_495982900 {n : ℕ} (hlo : 495982900 ≤ n) (hhi : n ≤ 496250010) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 496250010 [50, 4, 8, 0, 28, 2, 16, 8, 6, 76, 14, 2, 12, 0, 4, 14, 52, 12, 20, 30, 2, 12, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_496250011 {n : ℕ} (hlo : 496250011 ≤ n) (hhi : n ≤ 496517165) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 496517165 [0, 30, 54, 32, 34, 2, 2, 10, 2, 18, 20, 28, 0, 6, 16, 8, 16, 4, 12, 2, 52, 32, 4, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_496517166 {n : ℕ} (hlo : 496517166 ≤ n) (hhi : n ≤ 496784399) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 496784399 [0, 28, 2, 34, 26, 12, 4, 12, 2, 4, 0, 46, 6, 34, 4, 4, 6, 38, 22, 4, 28, 24, 0, 80] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_496784400 {n : ℕ} (hlo : 496784400 ≤ n) (hhi : n ≤ 497051679) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 497051679 [16, 54, 36, 12, 74, 6, 14, 22, 0, 4, 2, 0, 8, 64, 10, 4, 46, 0, 16, 38, 22, 6, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_497051680 {n : ℕ} (hlo : 497051680 ≤ n) (hhi : n ≤ 497319089) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 497319089 [0, 14, 0, 10, 18, 20, 26, 10, 54, 2, 34, 12, 10, 4, 2, 0, 22, 2, 6, 8, 54, 10, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_497319090 {n : ℕ} (hlo : 497319090 ≤ n) (hhi : n ≤ 497586548) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 497586548 [6, 34, 24, 12, 2, 12, 38, 2, 32, 14, 16, 2, 36, 12, 10, 14, 6, 34, 22, 26, 16, 12, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_497586549 {n : ℕ} (hlo : 497586549 ≤ n) (hhi : n ≤ 497854098) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 497854098 [0, 34, 12, 12, 12, 8, 32, 2, 4, 12, 4, 14, 62, 14, 30, 14, 0, 4, 8, 34, 4, 26, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_497854099 {n : ℕ} (hlo : 497854099 ≤ n) (hhi : n ≤ 498121721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 498121721 [14, 0, 22, 12, 6, 4, 0, 10, 0, 34, 6, 28, 12, 0, 46, 4, 4, 52, 2, 28, 10, 30, 20, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_498121722 {n : ℕ} (hlo : 498121722 ≤ n) (hhi : n ≤ 498389432) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 498389432 [10, 26, 16, 12, 2, 0, 4, 0, 62, 2, 2, 20, 14, 0, 16, 14, 12, 8, 16, 60, 4, 16, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_498389433 {n : ℕ} (hlo : 498389433 ≤ n) (hhi : n ≤ 498657116) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 498657116 [18, 22, 18, 8, 40, 10, 20, 48, 16, 20, 18, 58, 26, 28, 16, 26, 4, 10, 6, 8, 46, 32, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_498657117 {n : ℕ} (hlo : 498657117 ≤ n) (hhi : n ≤ 498924894) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 498924894 [0, 52, 44, 22, 24, 10, 6, 2, 16, 2, 6, 56, 4, 22, 8, 46, 18, 16, 14, 4, 18, 88, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_498924895 {n : ℕ} (hlo : 498924895 ≤ n) (hhi : n ≤ 499192836) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 499192836 [50, 24, 22, 0, 2, 0, 14, 28, 12, 10, 12, 14, 10, 4, 26, 6, 4, 16, 8, 16, 12, 4, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_499192837 {n : ℕ} (hlo : 499192837 ≤ n) (hhi : n ≤ 499460780) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 499460780 [2, 6, 12, 18, 18, 6, 8, 26, 76, 38, 2, 20, 12, 42, 4, 10, 2, 22, 10, 18, 28, 40, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_499460781 {n : ℕ} (hlo : 499460781 ≤ n) (hhi : n ≤ 499728816) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 499728816 [4, 14, 10, 0, 6, 22, 8, 32, 12, 52, 12, 4, 12, 22, 16, 34, 6, 32, 0, 14, 6, 64, 6, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_499728817 {n : ℕ} (hlo : 499728817 ≤ n) (hhi : n ≤ 499996974) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 499996974 [2, 76, 14, 12, 0, 18, 28, 0, 8, 2, 8, 8, 2, 12, 28, 26, 6, 2, 0, 2, 0, 10, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_499996975 {n : ℕ} (hlo : 499996975 ≤ n) (hhi : n ≤ 500265162) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 500265162 [2, 36, 4, 0, 2, 24, 4, 30, 20, 22, 8, 2, 12, 12, 26, 0, 32, 10, 42, 14, 42, 10, 2, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_500265163 {n : ℕ} (hlo : 500265163 ≤ n) (hhi : n ≤ 500533458) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 500533458 [48, 18, 18, 8, 24, 0, 2, 8, 28, 0, 14, 10, 30, 4, 0, 8, 28, 36, 4, 2, 10, 6, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_500533459 {n : ℕ} (hlo : 500533459 ≤ n) (hhi : n ≤ 500801729) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 500801729 [8, 30, 24, 0, 22, 4, 50, 72, 4, 2, 14, 24, 4, 4, 2, 30, 52, 52, 28, 14, 34, 12, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_500801730 {n : ℕ} (hlo : 500801730 ≤ n) (hhi : n ≤ 501070061) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 501070061 [18, 10, 18, 6, 0, 22, 6, 4, 2, 0, 56, 8, 32, 16, 48, 4, 2, 22, 12, 8, 94, 6, 98, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_501070062 {n : ℕ} (hlo : 501070062 ≤ n) (hhi : n ≤ 501338510) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 501338510 [22, 0, 80, 16, 0, 26, 8, 2, 16, 14, 18, 10, 0, 46, 42, 4, 44, 4, 16, 4, 0, 0, 12, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_501338511 {n : ℕ} (hlo : 501338511 ≤ n) (hhi : n ≤ 501607022) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 501607022 [0, 4, 30, 2, 4, 50, 34, 6, 22, 26, 54, 8, 58, 10, 14, 0, 10, 2, 10, 10, 16, 8, 40, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_501607023 {n : ℕ} (hlo : 501607023 ≤ n) (hhi : n ≤ 501875667) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 501875667 [34, 2, 4, 0, 6, 14, 4, 14, 50, 32, 6, 4, 8, 4, 86, 6, 20, 6, 8, 12, 10, 0, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_501875668 {n : ℕ} (hlo : 501875668 ≤ n) (hhi : n ≤ 502144355) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 502144355 [24, 36, 14, 24, 76, 16, 36, 2, 8, 2, 28, 6, 10, 16, 28, 10, 16, 4, 2, 0, 2, 14, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_502144356 {n : ℕ} (hlo : 502144356 ≤ n) (hhi : n ≤ 502245156) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 502245156 [24, 0, 0, 10, 0, 28, 14, 2, 20] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h493316091 : n ≤ 493582475
  · exact covered_493316091 (by omega) h493316091
  by_cases h493582476 : n ≤ 493848962
  · exact covered_493582476 (by omega) h493582476
  by_cases h493848963 : n ≤ 494115366
  · exact covered_493848963 (by omega) h493848963
  by_cases h494115367 : n ≤ 494381958
  · exact covered_494115367 (by omega) h494115367
  by_cases h494381959 : n ≤ 494648642
  · exact covered_494381959 (by omega) h494381959
  by_cases h494648643 : n ≤ 494915393
  · exact covered_494648643 (by omega) h494648643
  by_cases h494915394 : n ≤ 495182132
  · exact covered_494915394 (by omega) h494915394
  by_cases h495182133 : n ≤ 495449015
  · exact covered_495182133 (by omega) h495182133
  by_cases h495449016 : n ≤ 495715938
  · exact covered_495449016 (by omega) h495449016
  by_cases h495715939 : n ≤ 495982899
  · exact covered_495715939 (by omega) h495715939
  by_cases h495982900 : n ≤ 496250010
  · exact covered_495982900 (by omega) h495982900
  by_cases h496250011 : n ≤ 496517165
  · exact covered_496250011 (by omega) h496250011
  by_cases h496517166 : n ≤ 496784399
  · exact covered_496517166 (by omega) h496517166
  by_cases h496784400 : n ≤ 497051679
  · exact covered_496784400 (by omega) h496784400
  by_cases h497051680 : n ≤ 497319089
  · exact covered_497051680 (by omega) h497051680
  by_cases h497319090 : n ≤ 497586548
  · exact covered_497319090 (by omega) h497319090
  by_cases h497586549 : n ≤ 497854098
  · exact covered_497586549 (by omega) h497586549
  by_cases h497854099 : n ≤ 498121721
  · exact covered_497854099 (by omega) h497854099
  by_cases h498121722 : n ≤ 498389432
  · exact covered_498121722 (by omega) h498121722
  by_cases h498389433 : n ≤ 498657116
  · exact covered_498389433 (by omega) h498389433
  by_cases h498657117 : n ≤ 498924894
  · exact covered_498657117 (by omega) h498657117
  by_cases h498924895 : n ≤ 499192836
  · exact covered_498924895 (by omega) h498924895
  by_cases h499192837 : n ≤ 499460780
  · exact covered_499192837 (by omega) h499192837
  by_cases h499460781 : n ≤ 499728816
  · exact covered_499460781 (by omega) h499460781
  by_cases h499728817 : n ≤ 499996974
  · exact covered_499728817 (by omega) h499728817
  by_cases h499996975 : n ≤ 500265162
  · exact covered_499996975 (by omega) h499996975
  by_cases h500265163 : n ≤ 500533458
  · exact covered_500265163 (by omega) h500265163
  by_cases h500533459 : n ≤ 500801729
  · exact covered_500533459 (by omega) h500533459
  by_cases h500801730 : n ≤ 501070061
  · exact covered_500801730 (by omega) h500801730
  by_cases h501070062 : n ≤ 501338510
  · exact covered_501070062 (by omega) h501070062
  by_cases h501338511 : n ≤ 501607022
  · exact covered_501338511 (by omega) h501338511
  by_cases h501607023 : n ≤ 501875667
  · exact covered_501607023 (by omega) h501607023
  by_cases h501875668 : n ≤ 502144355
  · exact covered_501875668 (by omega) h501875668
  exact covered_502144356 (by omega) hhi
