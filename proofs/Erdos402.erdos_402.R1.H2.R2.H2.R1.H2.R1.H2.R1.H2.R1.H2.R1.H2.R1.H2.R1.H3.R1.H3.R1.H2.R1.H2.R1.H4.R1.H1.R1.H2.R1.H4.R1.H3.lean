import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

/-!
# Prime windows from 213,245,539 through 219,135,565
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_213245539 {n : ℕ} (hlo : 213245539 ≤ n) (hhi : n ≤ 213420650) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 213420650 [14, 4, 0, 8, 18, 26, 40, 24, 22, 6, 2, 20, 0, 22, 4, 10, 10, 14, 52, 22, 6, 20, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_213420651 {n : ℕ} (hlo : 213420651 ≤ n) (hhi : n ≤ 213595869) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 213595869 [30, 28, 0, 14, 12, 10, 12, 4, 2, 0, 4, 12, 12, 52, 20, 10, 4, 6, 2, 4, 20, 0, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_213595870 {n : ℕ} (hlo : 213595870 ≤ n) (hhi : n ≤ 213771056) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 213771056 [36, 30, 32, 22, 26, 80, 16, 0, 32, 32, 14, 8, 22, 18, 4, 2, 10, 16, 34, 6, 0, 22, 14, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_213771057 {n : ℕ} (hlo : 213771057 ≤ n) (hhi : n ≤ 213946298) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 213946298 [0, 24, 6, 16, 26, 14, 16, 66, 4, 14, 0, 28, 34, 14, 40, 52, 34, 40, 6, 4, 6, 12, 18, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_213946299 {n : ℕ} (hlo : 213946299 ≤ n) (hhi : n ≤ 214121676) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 214121676 [36, 16, 38, 30, 8, 6, 26, 4, 14, 2, 14, 48, 22, 10, 4, 64, 0, 4, 22, 2, 2, 6, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_214121677 {n : ℕ} (hlo : 214121677 ≤ n) (hhi : n ≤ 214297134) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 214297134 [24, 36, 8, 0, 0, 8, 4, 8, 18, 2, 58, 20, 58, 8, 16, 18, 4, 10, 10, 4, 10, 0, 6, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_214297135 {n : ℕ} (hlo : 214297135 ≤ n) (hhi : n ≤ 214472607) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 214472607 [8, 54, 4, 6, 16, 12, 16, 50, 12, 10, 32, 54, 12, 14, 10, 18, 8, 0, 34, 44, 2, 30, 46, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_214472608 {n : ℕ} (hlo : 214472608 ≤ n) (hhi : n ≤ 214648215) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 214648215 [2, 10, 8, 30, 2, 6, 26, 2, 20, 26, 10, 26, 16, 2, 0, 10, 8, 52, 28, 22, 20, 28, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_214648216 {n : ℕ} (hlo : 214648216 ≤ n) (hhi : n ≤ 214823858) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 214823858 [20, 0, 22, 2, 0, 2, 2, 26, 134, 4, 2, 12, 10, 42, 2, 12, 26, 34, 18, 34, 4, 2, 10, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_214823859 {n : ℕ} (hlo : 214823859 ≤ n) (hhi : n ≤ 214999607) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 214999607 [28, 56, 12, 28, 8, 46, 2, 8, 2, 0, 32, 8, 6, 20, 4, 6, 16, 2, 10, 10, 8, 6, 4, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_214999608 {n : ℕ} (hlo : 214999608 ≤ n) (hhi : n ≤ 215175441) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 215175441 [6, 6, 12, 22, 16, 20, 0, 2, 2, 46, 38, 2, 4, 16, 4, 10, 56, 10, 6, 14, 14, 0, 30, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_215175442 {n : ℕ} (hlo : 215175442 ≤ n) (hhi : n ≤ 215351354) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 215351354 [20, 34, 18, 2, 0, 14, 2, 8, 2, 8, 8, 4, 16, 38, 10, 10, 6, 2, 46, 10, 18, 38, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_215351355 {n : ℕ} (hlo : 215351355 ≤ n) (hhi : n ≤ 215527247) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 215527247 [36, 72, 24, 48, 12, 2, 16, 0, 4, 14, 8, 14, 4, 4, 10, 46, 46, 40, 8, 54, 10, 0, 24, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_215527248 {n : ℕ} (hlo : 215527248 ≤ n) (hhi : n ≤ 215703278) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 215703278 [16, 2, 10, 0, 40, 44, 2, 2, 8, 54, 22, 24, 22, 12, 4, 32, 40, 4, 0, 20, 0, 6, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_215703279 {n : ℕ} (hlo : 215703279 ≤ n) (hhi : n ≤ 215879376) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 215879376 [4, 14, 12, 24, 26, 24, 14, 32, 2, 2, 68, 8, 24, 2, 30, 2, 0, 26, 18, 4, 24, 24, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_215879377 {n : ℕ} (hlo : 215879377 ≤ n) (hhi : n ≤ 216055590) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 216055590 [2, 6, 6, 0, 0, 2, 10, 6, 2, 40, 6, 22, 10, 16, 8, 12, 32, 18, 20, 6, 0, 40, 20, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_216055591 {n : ℕ} (hlo : 216055591 ≤ n) (hhi : n ≤ 216231881) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 216231881 [0, 24, 6, 20, 12, 20, 14, 20, 16, 2, 0, 2, 28, 4, 4, 0, 4, 34, 32, 18, 4, 20, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_216231882 {n : ℕ} (hlo : 216231882 ≤ n) (hhi : n ≤ 216408182) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 216408182 [22, 0, 6, 0, 62, 8, 76, 8, 8, 8, 2, 2, 50, 12, 4, 46, 14, 18, 2, 24, 12, 22, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_216408183 {n : ℕ} (hlo : 216408183 ≤ n) (hhi : n ≤ 216584619) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 216584619 [4, 0, 6, 12, 26, 20, 2, 28, 12, 4, 2, 8, 2, 12, 16, 14, 4, 30, 2, 24, 18, 4, 36, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_216584620 {n : ℕ} (hlo : 216584620 ≤ n) (hhi : n ≤ 216761130) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 216761130 [2, 4, 0, 6, 28, 14, 2, 18, 20, 8, 2, 16, 4, 20, 18, 2, 18, 22, 4, 14, 8, 10, 24, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_216761131 {n : ℕ} (hlo : 216761131 ≤ n) (hhi : n ≤ 216937619) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 216937619 [0, 12, 14, 6, 60, 10, 6, 62, 10, 0, 2, 20, 6, 38, 28, 6, 20, 6, 74, 22, 20, 52, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_216937620 {n : ℕ} (hlo : 216937620 ≤ n) (hhi : n ≤ 217114242) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 217114242 [10, 18, 42, 36, 26, 2, 4, 0, 4, 12, 56, 8, 30, 8, 22, 10, 24, 8, 4, 6, 4, 18, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_217114243 {n : ℕ} (hlo : 217114243 ≤ n) (hhi : n ≤ 217290956) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 217290956 [14, 0, 16, 14, 0, 8, 2, 10, 6, 4, 24, 20, 0, 58, 44, 4, 16, 6, 28, 10, 4, 0, 14, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_217290957 {n : ℕ} (hlo : 217290957 ≤ n) (hhi : n ≤ 217467668) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 217467668 [0, 34, 20, 4, 2, 14, 4, 14, 30, 28, 26, 6, 36, 28, 14, 36, 34, 46, 16, 34, 18, 10, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_217467669 {n : ℕ} (hlo : 217467669 ≤ n) (hhi : n ≤ 217644533) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 217644533 [0, 4, 8, 22, 4, 2, 2, 18, 8, 10, 26, 18, 12, 20, 24, 10, 22, 14, 0, 16, 12, 34, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_217644534 {n : ℕ} (hlo : 217644534 ≤ n) (hhi : n ≤ 217821405) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 217821405 [0, 24, 0, 6, 6, 2, 10, 38, 0, 80, 26, 76, 20, 6, 4, 2, 28, 16, 18, 32, 20, 0, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_217821406 {n : ℕ} (hlo : 217821406 ≤ n) (hhi : n ≤ 217998428) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 217998428 [8, 6, 0, 30, 8, 6, 50, 2, 44, 10, 2, 0, 12, 20, 4, 10, 18, 10, 2, 4, 0, 14, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_217998429 {n : ℕ} (hlo : 217998429 ≤ n) (hhi : n ≤ 218175477) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 218175477 [4, 0, 12, 60, 74, 14, 46, 0, 4, 0, 8, 44, 40, 6, 4, 2, 4, 0, 14, 4, 8, 12, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_218175478 {n : ℕ} (hlo : 218175478 ≤ n) (hhi : n ≤ 218352570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 218352570 [24, 12, 6, 8, 6, 14, 20, 46, 2, 20, 12, 2, 100, 12, 26, 18, 14, 0, 4, 22, 22, 0, 6, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_218352571 {n : ℕ} (hlo : 218352571 ≤ n) (hhi : n ≤ 218529717) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 218529717 [0, 18, 8, 0, 12, 40, 8, 26, 26, 8, 36, 16, 8, 12, 26, 6, 32, 6, 2, 70, 12, 38, 30, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_218529718 {n : ℕ} (hlo : 218529718 ≤ n) (hhi : n ≤ 218706983) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 218706983 [18, 12, 14, 4, 2, 10, 12, 40, 36, 8, 2, 4, 38, 28, 10, 14, 40, 0, 4, 28, 2, 0, 2, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_218706984 {n : ℕ} (hlo : 218706984 ≤ n) (hhi : n ≤ 218884233) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 218884233 [24, 22, 8, 30, 16, 52, 12, 8, 10, 84, 2, 16, 6, 10, 10, 34, 42, 20, 0, 68, 18, 12, 10, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_218884234 {n : ℕ} (hlo : 218884234 ≤ n) (hhi : n ≤ 219061635) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 219061635 [8, 6, 16, 12, 20, 50, 6, 8, 50, 2, 28, 2, 8, 10, 16, 2, 0, 2, 16, 0, 20, 12, 32, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_219061636 {n : ℕ} (hlo : 219061636 ≤ n) (hhi : n ≤ 219135565) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 219135565 [32, 4, 0, 8, 24, 56, 12, 2, 10, 24] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro n hlo hhi
  by_cases h213245539 : n ≤ 213420650
  · exact covered_213245539 (by omega) h213245539
  by_cases h213420651 : n ≤ 213595869
  · exact covered_213420651 (by omega) h213420651
  by_cases h213595870 : n ≤ 213771056
  · exact covered_213595870 (by omega) h213595870
  by_cases h213771057 : n ≤ 213946298
  · exact covered_213771057 (by omega) h213771057
  by_cases h213946299 : n ≤ 214121676
  · exact covered_213946299 (by omega) h213946299
  by_cases h214121677 : n ≤ 214297134
  · exact covered_214121677 (by omega) h214121677
  by_cases h214297135 : n ≤ 214472607
  · exact covered_214297135 (by omega) h214297135
  by_cases h214472608 : n ≤ 214648215
  · exact covered_214472608 (by omega) h214472608
  by_cases h214648216 : n ≤ 214823858
  · exact covered_214648216 (by omega) h214648216
  by_cases h214823859 : n ≤ 214999607
  · exact covered_214823859 (by omega) h214823859
  by_cases h214999608 : n ≤ 215175441
  · exact covered_214999608 (by omega) h214999608
  by_cases h215175442 : n ≤ 215351354
  · exact covered_215175442 (by omega) h215175442
  by_cases h215351355 : n ≤ 215527247
  · exact covered_215351355 (by omega) h215351355
  by_cases h215527248 : n ≤ 215703278
  · exact covered_215527248 (by omega) h215527248
  by_cases h215703279 : n ≤ 215879376
  · exact covered_215703279 (by omega) h215703279
  by_cases h215879377 : n ≤ 216055590
  · exact covered_215879377 (by omega) h215879377
  by_cases h216055591 : n ≤ 216231881
  · exact covered_216055591 (by omega) h216055591
  by_cases h216231882 : n ≤ 216408182
  · exact covered_216231882 (by omega) h216231882
  by_cases h216408183 : n ≤ 216584619
  · exact covered_216408183 (by omega) h216408183
  by_cases h216584620 : n ≤ 216761130
  · exact covered_216584620 (by omega) h216584620
  by_cases h216761131 : n ≤ 216937619
  · exact covered_216761131 (by omega) h216761131
  by_cases h216937620 : n ≤ 217114242
  · exact covered_216937620 (by omega) h216937620
  by_cases h217114243 : n ≤ 217290956
  · exact covered_217114243 (by omega) h217114243
  by_cases h217290957 : n ≤ 217467668
  · exact covered_217290957 (by omega) h217290957
  by_cases h217467669 : n ≤ 217644533
  · exact covered_217467669 (by omega) h217467669
  by_cases h217644534 : n ≤ 217821405
  · exact covered_217644534 (by omega) h217644534
  by_cases h217821406 : n ≤ 217998428
  · exact covered_217821406 (by omega) h217821406
  by_cases h217998429 : n ≤ 218175477
  · exact covered_217998429 (by omega) h217998429
  by_cases h218175478 : n ≤ 218352570
  · exact covered_218175478 (by omega) h218175478
  by_cases h218352571 : n ≤ 218529717
  · exact covered_218352571 (by omega) h218352571
  by_cases h218529718 : n ≤ 218706983
  · exact covered_218529718 (by omega) h218529718
  by_cases h218706984 : n ≤ 218884233
  · exact covered_218706984 (by omega) h218706984
  by_cases h218884234 : n ≤ 219061635
  · exact covered_218884234 (by omega) h218884234
  exact covered_219061636 (by omega) hhi
