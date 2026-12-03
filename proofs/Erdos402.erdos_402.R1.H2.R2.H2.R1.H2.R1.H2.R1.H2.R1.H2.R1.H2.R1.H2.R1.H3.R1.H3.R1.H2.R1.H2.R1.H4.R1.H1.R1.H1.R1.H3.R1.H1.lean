import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1

/-!
# Prime windows from 125,453,692 through 129,973,492
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_125453692 {n : ℕ} (hlo : 125453692 ≤ n) (hhi : n ≤ 125587953) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 125587953 [72, 0, 6, 14, 28, 14, 8, 8, 4, 0, 2, 56, 14, 10, 0, 14, 4, 42, 2, 4, 10, 26, 40, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_125587954 {n : ℕ} (hlo : 125587954 ≤ n) (hhi : n ≤ 125722275) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 125722275 [0, 2, 12, 18, 48, 6, 2, 2, 26, 22, 18, 14, 20, 40, 16, 0, 14, 12, 8, 100, 18, 4, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_125722276 {n : ℕ} (hlo : 125722276 ≤ n) (hhi : n ≤ 125856675) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 125856675 [0, 6, 0, 8, 6, 0, 8, 34, 18, 20, 2, 34, 32, 34, 2, 6, 8, 18, 14, 78, 20, 12, 42, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_125856676 {n : ℕ} (hlo : 125856676 ≤ n) (hhi : n ≤ 125991158) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 125991158 [18, 20, 4, 0, 36, 2, 56, 10, 12, 4, 20, 2, 2, 34, 26, 0, 8, 6, 28, 14, 34, 8, 16, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_125991159 {n : ℕ} (hlo : 125991159 ≤ n) (hhi : n ≤ 126125664) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 126125664 [16, 8, 22, 18, 6, 20, 44, 2, 10, 8, 38, 38, 14, 44, 34, 16, 6, 22, 26, 6, 34, 36, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_126125665 {n : ℕ} (hlo : 126125665 ≤ n) (hhi : n ≤ 126260270) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 126260270 [38, 4, 0, 26, 0, 12, 2, 40, 12, 16, 42, 62, 8, 16, 4, 4, 6, 28, 14, 24, 8, 56, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_126260271 {n : ℕ} (hlo : 126260271 ≤ n) (hhi : n ≤ 126394940) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 126394940 [4, 18, 2, 10, 108, 32, 20, 16, 14, 0, 8, 20, 14, 6, 8, 0, 8, 42, 14, 12, 10, 16, 56, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_126394941 {n : ℕ} (hlo : 126394941 ≤ n) (hhi : n ≤ 126529653) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 126529653 [12, 10, 44, 36, 16, 44, 34, 6, 8, 26, 4, 20, 6, 4, 12, 14, 10, 0, 124, 14, 18, 10, 6, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_126529654 {n : ℕ} (hlo : 126529654 ≤ n) (hhi : n ≤ 126664467) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 126664467 [8, 22, 20, 10, 8, 14, 0, 28, 32, 8, 8, 36, 2, 4, 12, 16, 58, 8, 22, 46, 10, 6, 32, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_126664468 {n : ℕ} (hlo : 126664468 ≤ n) (hhi : n ≤ 126799409) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 126799409 [8, 4, 6, 8, 4, 4, 44, 24, 16, 44, 6, 4, 2, 2, 10, 0, 8, 22, 10, 28, 18, 30, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_126799410 {n : ℕ} (hlo : 126799410 ≤ n) (hhi : n ≤ 126934475) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 126934475 [28, 6, 20, 0, 0, 20, 2, 0, 10, 2, 0, 8, 2, 24, 10, 4, 26, 4, 12, 2, 10, 26, 6, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_126934476 {n : ℕ} (hlo : 126934476 ≤ n) (hhi : n ≤ 127069532) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 127069532 [18, 0, 10, 6, 6, 2, 2, 10, 2, 0, 38, 16, 0, 6, 8, 6, 20, 16, 112, 12, 46, 10, 12, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_127069533 {n : ℕ} (hlo : 127069533 ≤ n) (hhi : n ≤ 127204688) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 127204688 [18, 10, 12, 14, 4, 8, 26, 4, 6, 62, 4, 8, 32, 10, 8, 54, 8, 0, 8, 6, 8, 6, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_127204689 {n : ℕ} (hlo : 127204689 ≤ n) (hhi : n ≤ 127339878) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 127339878 [30, 16, 44, 18, 58, 4, 2, 18, 32, 8, 2, 40, 12, 4, 2, 12, 2, 18, 2, 28, 10, 18, 10, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_127339879 {n : ℕ} (hlo : 127339879 ≤ n) (hhi : n ≤ 127475066) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 127475066 [48, 14, 30, 30, 28, 60, 16, 24, 2, 10, 24, 22, 32, 2, 2, 6, 22, 32, 16, 30, 74, 0, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_127475067 {n : ℕ} (hlo : 127475067 ≤ n) (hhi : n ≤ 127610469) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 127610469 [0, 16, 0, 2, 0, 4, 2, 8, 62, 2, 4, 0, 8, 10, 16, 4, 52, 16, 16, 10, 14, 4, 18, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_127610470 {n : ℕ} (hlo : 127610470 ≤ n) (hhi : n ≤ 127745840) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 127745840 [2, 22, 30, 2, 6, 18, 26, 0, 14, 10, 66, 10, 30, 16, 26, 54, 32, 4, 28, 12, 16, 22, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_127745841 {n : ℕ} (hlo : 127745841 ≤ n) (hhi : n ≤ 127881216) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 127881216 [34, 30, 38, 10, 2, 70, 10, 6, 22, 24, 8, 14, 34, 38, 10, 58, 4, 40, 8, 94, 0, 10, 0, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_127881217 {n : ℕ} (hlo : 127881217 ≤ n) (hhi : n ≤ 128016801) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 128016801 [20, 0, 30, 4, 8, 0, 24, 10, 12, 16, 18, 20, 8, 2, 4, 18, 14, 54, 26, 6, 10, 10, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_128016802 {n : ℕ} (hlo : 128016802 ≤ n) (hhi : n ≤ 128152397) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 128152397 [24, 56, 16, 2, 6, 16, 10, 6, 2, 34, 8, 0, 32, 14, 12, 8, 24, 8, 36, 34, 2, 40, 56, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_128152398 {n : ℕ} (hlo : 128152398 ≤ n) (hhi : n ≤ 128288078) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 128288078 [18, 40, 18, 62, 4, 0, 34, 44, 6, 4, 6, 56, 20, 8, 22, 4, 6, 26, 28, 0, 10, 10, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_128288079 {n : ℕ} (hlo : 128288079 ≤ n) (hhi : n ≤ 128423795) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 128423795 [10, 26, 0, 6, 24, 10, 8, 70, 30, 2, 8, 14, 20, 10, 50, 22, 94, 22, 28, 4, 36, 2, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_128423796 {n : ℕ} (hlo : 128423796 ≤ n) (hhi : n ≤ 128559674) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 128559674 [4, 8, 6, 12, 6, 12, 8, 6, 16, 0, 22, 26, 8, 2, 4, 16, 34, 14, 48, 4, 2, 16, 38, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_128559675 {n : ℕ} (hlo : 128559675 ≤ n) (hhi : n ≤ 128695599) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 128695599 [0, 58, 12, 30, 6, 0, 16, 14, 20, 8, 6, 20, 4, 30, 6, 14, 0, 4, 28, 4, 50, 0, 34, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_128695600 {n : ℕ} (hlo : 128695600 ≤ n) (hhi : n ≤ 128831546) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 128831546 [12, 0, 0, 54, 48, 12, 2, 44, 20, 16, 8, 0, 10, 36, 42, 20, 52, 18, 8, 24, 16, 10, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_128831547 {n : ℕ} (hlo : 128831547 ≤ n) (hhi : n ≤ 128967624) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 128967624 [40, 6, 0, 12, 12, 0, 28, 2, 8, 18, 8, 10, 26, 48, 40, 10, 6, 2, 0, 14, 0, 20, 2, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_128967625 {n : ℕ} (hlo : 128967625 ≤ n) (hhi : n ≤ 129103790) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 129103790 [2, 24, 6, 4, 24, 6, 4, 12, 26, 10, 32, 36, 2, 20, 4, 4, 6, 4, 16, 10, 4, 38, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_129103791 {n : ℕ} (hlo : 129103791 ≤ n) (hhi : n ≤ 129240044) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 129240044 [18, 6, 34, 32, 28, 26, 2, 6, 4, 2, 12, 8, 22, 0, 0, 2, 24, 8, 4, 10, 16, 22, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_129240045 {n : ℕ} (hlo : 129240045 ≤ n) (hhi : n ≤ 129376292) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 129376292 [16, 86, 16, 18, 30, 2, 12, 16, 0, 4, 2, 6, 14, 20, 6, 26, 6, 22, 32, 18, 2, 4, 68, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_129376293 {n : ℕ} (hlo : 129376293 ≤ n) (hhi : n ≤ 129512649) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 129512649 [6, 4, 54, 6, 36, 2, 6, 4, 12, 10, 18, 32, 2, 20, 28, 0, 26, 54, 2, 0, 10, 16, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_129512650 {n : ℕ} (hlo : 129512650 ≤ n) (hhi : n ≤ 129649047) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 129649047 [6, 12, 42, 56, 70, 12, 32, 8, 16, 8, 18, 32, 16, 12, 16, 6, 4, 2, 16, 6, 4, 44, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_129649048 {n : ℕ} (hlo : 129649048 ≤ n) (hhi : n ≤ 129785621) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 129785621 [8, 28, 12, 2, 10, 8, 0, 4, 20, 0, 32, 2, 8, 34, 2, 6, 8, 0, 10, 4, 4, 8, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_129785622 {n : ℕ} (hlo : 129785622 ≤ n) (hhi : n ≤ 129922244) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 129922244 [4, 6, 14, 4, 20, 12, 6, 26, 26, 2, 2, 14, 8, 4, 2, 10, 22, 18, 2, 24, 4, 16, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_129922245 {n : ℕ} (hlo : 129922245 ≤ n) (hhi : n ≤ 129973492) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 129973492 [10, 2, 30, 18, 6, 10, 14, 10, 12] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n hlo hhi
  by_cases h125453692 : n ≤ 125587953
  · exact covered_125453692 (by omega) h125453692
  by_cases h125587954 : n ≤ 125722275
  · exact covered_125587954 (by omega) h125587954
  by_cases h125722276 : n ≤ 125856675
  · exact covered_125722276 (by omega) h125722276
  by_cases h125856676 : n ≤ 125991158
  · exact covered_125856676 (by omega) h125856676
  by_cases h125991159 : n ≤ 126125664
  · exact covered_125991159 (by omega) h125991159
  by_cases h126125665 : n ≤ 126260270
  · exact covered_126125665 (by omega) h126125665
  by_cases h126260271 : n ≤ 126394940
  · exact covered_126260271 (by omega) h126260271
  by_cases h126394941 : n ≤ 126529653
  · exact covered_126394941 (by omega) h126394941
  by_cases h126529654 : n ≤ 126664467
  · exact covered_126529654 (by omega) h126529654
  by_cases h126664468 : n ≤ 126799409
  · exact covered_126664468 (by omega) h126664468
  by_cases h126799410 : n ≤ 126934475
  · exact covered_126799410 (by omega) h126799410
  by_cases h126934476 : n ≤ 127069532
  · exact covered_126934476 (by omega) h126934476
  by_cases h127069533 : n ≤ 127204688
  · exact covered_127069533 (by omega) h127069533
  by_cases h127204689 : n ≤ 127339878
  · exact covered_127204689 (by omega) h127204689
  by_cases h127339879 : n ≤ 127475066
  · exact covered_127339879 (by omega) h127339879
  by_cases h127475067 : n ≤ 127610469
  · exact covered_127475067 (by omega) h127475067
  by_cases h127610470 : n ≤ 127745840
  · exact covered_127610470 (by omega) h127610470
  by_cases h127745841 : n ≤ 127881216
  · exact covered_127745841 (by omega) h127745841
  by_cases h127881217 : n ≤ 128016801
  · exact covered_127881217 (by omega) h127881217
  by_cases h128016802 : n ≤ 128152397
  · exact covered_128016802 (by omega) h128016802
  by_cases h128152398 : n ≤ 128288078
  · exact covered_128152398 (by omega) h128152398
  by_cases h128288079 : n ≤ 128423795
  · exact covered_128288079 (by omega) h128288079
  by_cases h128423796 : n ≤ 128559674
  · exact covered_128423796 (by omega) h128423796
  by_cases h128559675 : n ≤ 128695599
  · exact covered_128559675 (by omega) h128559675
  by_cases h128695600 : n ≤ 128831546
  · exact covered_128695600 (by omega) h128695600
  by_cases h128831547 : n ≤ 128967624
  · exact covered_128831547 (by omega) h128831547
  by_cases h128967625 : n ≤ 129103790
  · exact covered_128967625 (by omega) h128967625
  by_cases h129103791 : n ≤ 129240044
  · exact covered_129103791 (by omega) h129103791
  by_cases h129240045 : n ≤ 129376292
  · exact covered_129240045 (by omega) h129240045
  by_cases h129376293 : n ≤ 129512649
  · exact covered_129376293 (by omega) h129376293
  by_cases h129512650 : n ≤ 129649047
  · exact covered_129512650 (by omega) h129512650
  by_cases h129649048 : n ≤ 129785621
  · exact covered_129649048 (by omega) h129649048
  by_cases h129785622 : n ≤ 129922244
  · exact covered_129785622 (by omega) h129785622
  exact covered_129922245 (by omega) hhi
