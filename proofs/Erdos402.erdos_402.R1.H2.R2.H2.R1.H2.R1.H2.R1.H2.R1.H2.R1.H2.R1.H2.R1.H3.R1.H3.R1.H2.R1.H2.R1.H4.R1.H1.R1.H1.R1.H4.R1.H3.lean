import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1

/-!
# Prime windows from 148,866,557 through 153,793,721
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_148866557 {n : ℕ} (hlo : 148866557 ≤ n) (hhi : n ≤ 149012840) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 149012840 [74, 0, 62, 18, 8, 6, 4, 2, 4, 8, 24, 38, 2, 20, 12, 8, 2, 10, 12, 34, 6, 4, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_149012841 {n : ℕ} (hlo : 149012841 ≤ n) (hhi : n ≤ 149159132) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 149159132 [48, 8, 0, 22, 6, 14, 0, 70, 6, 0, 42, 62, 44, 14, 8, 46, 6, 16, 0, 24, 34, 8, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_149159133 {n : ℕ} (hlo : 149159133 ≤ n) (hhi : n ≤ 149305619) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 149305619 [12, 4, 8, 2, 18, 0, 6, 0, 0, 22, 6, 38, 2, 4, 0, 16, 8, 18, 10, 28, 10, 2, 22, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_149305620 {n : ℕ} (hlo : 149305620 ≤ n) (hhi : n ≤ 149452108) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 149452108 [6, 10, 2, 24, 30, 62, 4, 2, 4, 12, 2, 0, 46, 24, 44, 4, 12, 14, 22, 2, 10, 12, 10, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_149452109 {n : ℕ} (hlo : 149452109 ≤ n) (hhi : n ≤ 149598769) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 149598769 [4, 2, 4, 8, 0, 16, 14, 12, 4, 14, 4, 4, 26, 0, 2, 8, 14, 20, 4, 4, 10, 2, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_149598770 {n : ℕ} (hlo : 149598770 ≤ n) (hhi : n ≤ 149745424) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 149745424 [10, 8, 28, 0, 14, 22, 0, 0, 24, 8, 22, 2, 28, 14, 0, 16, 18, 2, 4, 4, 56, 18, 38, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_149745425 {n : ℕ} (hlo : 149745425 ≤ n) (hhi : n ≤ 149892062) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 149892062 [38, 22, 48, 46, 0, 14, 40, 60, 6, 50, 12, 24, 22, 56, 12, 14, 10, 2, 2, 16, 4, 4, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_149892063 {n : ℕ} (hlo : 149892063 ≤ n) (hhi : n ≤ 150038818) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 150038818 [6, 4, 26, 24, 38, 30, 12, 10, 30, 14, 28, 4, 2, 8, 8, 18, 26, 20, 44, 30, 4, 22, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_150038819 {n : ℕ} (hlo : 150038819 ≤ n) (hhi : n ≤ 150185548) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 150185548 [44, 0, 40, 6, 40, 20, 28, 2, 10, 0, 36, 8, 46, 8, 74, 50, 74, 66, 26, 12, 4, 2, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_150185549 {n : ℕ} (hlo : 150185549 ≤ n) (hhi : n ≤ 150332474) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 150332474 [8, 12, 8, 2, 12, 4, 2, 42, 16, 20, 28, 8, 20, 40, 12, 10, 0, 38, 8, 12, 14, 22, 0, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_150332475 {n : ℕ} (hlo : 150332475 ≤ n) (hhi : n ≤ 150479497) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 150479497 [12, 2, 6, 0, 52, 0, 0, 0, 18, 2, 0, 2, 0, 22, 24, 2, 62, 14, 38, 6, 34, 14, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_150479498 {n : ℕ} (hlo : 150479498 ≤ n) (hhi : n ≤ 150626585) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 150626585 [28, 8, 12, 12, 4, 0, 0, 36, 12, 12, 8, 0, 14, 8, 58, 0, 8, 4, 14, 2, 4, 22, 40, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_150626586 {n : ℕ} (hlo : 150626586 ≤ n) (hhi : n ≤ 150773699) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 150773699 [28, 6, 8, 32, 16, 18, 26, 28, 12, 14, 6, 30, 30, 8, 34, 12, 26, 50, 4, 6, 0, 14, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_150773700 {n : ℕ} (hlo : 150773700 ≤ n) (hhi : n ≤ 150920963) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 150920963 [12, 4, 4, 10, 12, 24, 6, 16, 18, 2, 4, 14, 2, 8, 0, 28, 2, 24, 4, 14, 8, 10, 10, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_150920964 {n : ℕ} (hlo : 150920964 ≤ n) (hhi : n ≤ 151068269) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 151068269 [28, 42, 10, 4, 16, 14, 24, 22, 2, 18, 12, 4, 14, 2, 10, 0, 26, 10, 38, 0, 12, 2, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_151068270 {n : ℕ} (hlo : 151068270 ≤ n) (hhi : n ≤ 151215638) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 151215638 [46, 28, 12, 2, 2, 34, 2, 16, 12, 44, 16, 6, 2, 4, 6, 10, 12, 28, 6, 14, 10, 6, 8, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_151215639 {n : ℕ} (hlo : 151215639 ≤ n) (hhi : n ≤ 151363003) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 151363003 [0, 4, 28, 32, 0, 14, 12, 4, 18, 80, 6, 0, 86, 0, 20, 4, 20, 2, 66, 22, 20, 0, 28, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_151363004 {n : ℕ} (hlo : 151363004 ≤ n) (hhi : n ≤ 151510468) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 151510468 [4, 8, 10, 40, 6, 12, 30, 12, 6, 0, 12, 24, 62, 8, 4, 20, 20, 44, 8, 18, 10, 40, 24, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_151510469 {n : ℕ} (hlo : 151510469 ≤ n) (hhi : n ≤ 151657984) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 151657984 [20, 6, 2, 36, 28, 8, 0, 102, 4, 30, 74, 12, 8, 8, 6, 4, 12, 10, 20, 8, 44, 4, 0, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_151657985 {n : ℕ} (hlo : 151657985 ≤ n) (hhi : n ≤ 151805662) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 151805662 [28, 14, 0, 4, 12, 12, 4, 32, 12, 6, 36, 12, 2, 8, 30, 32, 16, 0, 8, 2, 30, 4, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_151805663 {n : ℕ} (hlo : 151805663 ≤ n) (hhi : n ≤ 151953419) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 151953419 [14, 30, 2, 18, 22, 24, 6, 18, 6, 2, 6, 4, 40, 2, 6, 8, 4, 14, 0, 4, 16, 8, 12, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_151953420 {n : ℕ} (hlo : 151953420 ≤ n) (hhi : n ≤ 152101255) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 152101255 [10, 0, 8, 12, 36, 24, 10, 26, 4, 2, 10, 12, 8, 2, 4, 12, 2, 2, 10, 6, 10, 18, 10, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_152101256 {n : ℕ} (hlo : 152101256 ≤ n) (hhi : n ≤ 152249114) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 152249114 [10, 4, 14, 6, 16, 8, 0, 60, 24, 10, 0, 0, 4, 48, 34, 14, 0, 4, 20, 8, 28, 26, 18, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_152249115 {n : ℕ} (hlo : 152249115 ≤ n) (hhi : n ≤ 152397052) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 152397052 [12, 16, 2, 0, 22, 14, 16, 26, 18, 12, 4, 12, 26, 44, 4, 2, 2, 20, 14, 38, 2, 24, 14, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_152397053 {n : ℕ} (hlo : 152397053 ≤ n) (hhi : n ≤ 152545037) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 152545037 [8, 16, 10, 6, 18, 12, 0, 42, 4, 2, 22, 0, 44, 26, 8, 38, 34, 30, 26, 4, 2, 18, 20, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_152545038 {n : ℕ} (hlo : 152545038 ≤ n) (hhi : n ≤ 152693077) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 152693077 [18, 46, 8, 12, 4, 12, 6, 0, 42, 20, 40, 36, 56, 22, 0, 2, 20, 38, 16, 12, 10, 10, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_152693078 {n : ℕ} (hlo : 152693078 ≤ n) (hhi : n ≤ 152841268) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 152841268 [28, 34, 8, 0, 0, 6, 4, 38, 10, 0, 8, 10, 14, 4, 0, 2, 14, 22, 14, 0, 10, 0, 44, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_152841269 {n : ℕ} (hlo : 152841269 ≤ n) (hhi : n ≤ 152989535) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 152989535 [38, 4, 4, 10, 38, 16, 8, 4, 0, 2, 4, 8, 2, 32, 24, 8, 4, 6, 8, 2, 30, 8, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_152989536 {n : ℕ} (hlo : 152989536 ≤ n) (hhi : n ≤ 153137839) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 153137839 [18, 22, 4, 16, 42, 12, 12, 52, 6, 0, 8, 6, 2, 8, 18, 38, 20, 4, 24, 8, 4, 6, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_153137840 {n : ℕ} (hlo : 153137840 ≤ n) (hhi : n ≤ 153286201) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 153286201 [16, 26, 30, 56, 6, 0, 30, 2, 24, 4, 0, 8, 2, 30, 16, 32, 0, 22, 14, 2, 14, 0, 20, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_153286202 {n : ℕ} (hlo : 153286202 ≤ n) (hhi : n ≤ 153434635) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 153434635 [52, 40, 28, 10, 0, 10, 42, 14, 4, 62, 4, 12, 8, 4, 2, 0, 32, 2, 4, 0, 0, 8, 24, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_153434636 {n : ℕ} (hlo : 153434636 ≤ n) (hhi : n ≤ 153583180) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 153583180 [4, 26, 6, 28, 34, 0, 6, 20, 0, 0, 0, 42, 20, 20, 2, 26, 0, 14, 4, 2, 2, 4, 22, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_153583181 {n : ℕ} (hlo : 153583181 ≤ n) (hhi : n ≤ 153731816) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 153731816 [28, 4, 8, 10, 0, 2, 10, 26, 12, 6, 10, 8, 6, 8, 10, 2, 2, 18, 16, 2, 20, 6, 28, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_153731817 {n : ℕ} (hlo : 153731817 ≤ n) (hhi : n ≤ 153793721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 153793721 [6, 8, 72, 14, 12, 24, 0, 8, 18, 42] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro n hlo hhi
  by_cases h148866557 : n ≤ 149012840
  · exact covered_148866557 (by omega) h148866557
  by_cases h149012841 : n ≤ 149159132
  · exact covered_149012841 (by omega) h149012841
  by_cases h149159133 : n ≤ 149305619
  · exact covered_149159133 (by omega) h149159133
  by_cases h149305620 : n ≤ 149452108
  · exact covered_149305620 (by omega) h149305620
  by_cases h149452109 : n ≤ 149598769
  · exact covered_149452109 (by omega) h149452109
  by_cases h149598770 : n ≤ 149745424
  · exact covered_149598770 (by omega) h149598770
  by_cases h149745425 : n ≤ 149892062
  · exact covered_149745425 (by omega) h149745425
  by_cases h149892063 : n ≤ 150038818
  · exact covered_149892063 (by omega) h149892063
  by_cases h150038819 : n ≤ 150185548
  · exact covered_150038819 (by omega) h150038819
  by_cases h150185549 : n ≤ 150332474
  · exact covered_150185549 (by omega) h150185549
  by_cases h150332475 : n ≤ 150479497
  · exact covered_150332475 (by omega) h150332475
  by_cases h150479498 : n ≤ 150626585
  · exact covered_150479498 (by omega) h150479498
  by_cases h150626586 : n ≤ 150773699
  · exact covered_150626586 (by omega) h150626586
  by_cases h150773700 : n ≤ 150920963
  · exact covered_150773700 (by omega) h150773700
  by_cases h150920964 : n ≤ 151068269
  · exact covered_150920964 (by omega) h150920964
  by_cases h151068270 : n ≤ 151215638
  · exact covered_151068270 (by omega) h151068270
  by_cases h151215639 : n ≤ 151363003
  · exact covered_151215639 (by omega) h151215639
  by_cases h151363004 : n ≤ 151510468
  · exact covered_151363004 (by omega) h151363004
  by_cases h151510469 : n ≤ 151657984
  · exact covered_151510469 (by omega) h151510469
  by_cases h151657985 : n ≤ 151805662
  · exact covered_151657985 (by omega) h151657985
  by_cases h151805663 : n ≤ 151953419
  · exact covered_151805663 (by omega) h151805663
  by_cases h151953420 : n ≤ 152101255
  · exact covered_151953420 (by omega) h151953420
  by_cases h152101256 : n ≤ 152249114
  · exact covered_152101256 (by omega) h152101256
  by_cases h152249115 : n ≤ 152397052
  · exact covered_152249115 (by omega) h152249115
  by_cases h152397053 : n ≤ 152545037
  · exact covered_152397053 (by omega) h152397053
  by_cases h152545038 : n ≤ 152693077
  · exact covered_152545038 (by omega) h152545038
  by_cases h152693078 : n ≤ 152841268
  · exact covered_152693078 (by omega) h152693078
  by_cases h152841269 : n ≤ 152989535
  · exact covered_152841269 (by omega) h152841269
  by_cases h152989536 : n ≤ 153137839
  · exact covered_152989536 (by omega) h152989536
  by_cases h153137840 : n ≤ 153286201
  · exact covered_153137840 (by omega) h153137840
  by_cases h153286202 : n ≤ 153434635
  · exact covered_153286202 (by omega) h153286202
  by_cases h153434636 : n ≤ 153583180
  · exact covered_153434636 (by omega) h153434636
  by_cases h153583181 : n ≤ 153731816
  · exact covered_153583181 (by omega) h153583181
  exact covered_153731817 (by omega) hhi
