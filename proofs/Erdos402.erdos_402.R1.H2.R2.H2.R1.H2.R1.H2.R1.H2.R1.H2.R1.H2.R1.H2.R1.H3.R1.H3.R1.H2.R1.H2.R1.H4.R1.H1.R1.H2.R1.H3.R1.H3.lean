import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1

/-!
# Prime windows from 196,065,126 through 201,714,027
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_196065126 {n : ℕ} (hlo : 196065126 ≤ n) (hhi : n ≤ 196233005) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 196233005 [0, 4, 12, 0, 20, 6, 18, 14, 32, 2, 10, 8, 30, 20, 4, 22, 12, 8, 120, 4, 10, 4, 16, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_196233006 {n : ℕ} (hlo : 196233006 ≤ n) (hhi : n ≤ 196400966) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 196400966 [22, 38, 4, 14, 34, 6, 16, 18, 8, 32, 20, 20, 20, 8, 24, 4, 8, 0, 10, 14, 12, 40, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_196400967 {n : ℕ} (hlo : 196400967 ≤ n) (hhi : n ≤ 196568982) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 196568982 [24, 4, 0, 2, 24, 6, 18, 4, 12, 32, 4, 0, 10, 38, 38, 34, 30, 38, 22, 18, 28, 2, 2, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_196568983 {n : ℕ} (hlo : 196568983 ≤ n) (hhi : n ≤ 196737140) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 196737140 [2, 4, 2, 30, 48, 16, 8, 26, 20, 2, 4, 0, 4, 12, 4, 16, 0, 10, 8, 4, 12, 20, 20, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_196737141 {n : ℕ} (hlo : 196737141 ≤ n) (hhi : n ≤ 196905311) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 196905311 [0, 10, 6, 20, 18, 24, 6, 26, 34, 30, 58, 0, 2, 28, 8, 12, 4, 4, 4, 10, 50, 0, 28, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_196905312 {n : ℕ} (hlo : 196905312 ≤ n) (hhi : n ≤ 197073560) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 197073560 [4, 32, 4, 8, 10, 18, 46, 12, 26, 4, 30, 16, 6, 22, 10, 32, 6, 8, 18, 4, 2, 10, 6, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_197073561 {n : ℕ} (hlo : 197073561 ≤ n) (hhi : n ≤ 197241876) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 197241876 [0, 10, 8, 34, 20, 22, 46, 12, 2, 32, 2, 4, 0, 16, 10, 64, 4, 46, 26, 10, 10, 0, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_197241877 {n : ℕ} (hlo : 197241877 ≤ n) (hhi : n ≤ 197410266) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 197410266 [32, 36, 34, 2, 0, 10, 14, 28, 2, 0, 14, 10, 20, 6, 46, 0, 32, 34, 6, 10, 2, 36, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_197410267 {n : ℕ} (hlo : 197410267 ≤ n) (hhi : n ≤ 197578748) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 197578748 [0, 6, 14, 22, 20, 0, 14, 18, 10, 6, 22, 14, 72, 4, 20, 6, 8, 36, 16, 20, 6, 2, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_197578749 {n : ℕ} (hlo : 197578749 ≤ n) (hhi : n ≤ 197747226) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 197747226 [4, 14, 4, 2, 48, 18, 0, 74, 46, 14, 0, 4, 0, 22, 28, 2, 24, 10, 44, 52, 30, 4, 12, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_197747227 {n : ℕ} (hlo : 197747227 ≤ n) (hhi : n ≤ 197915750) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 197915750 [30, 14, 28, 32, 24, 66, 2, 38, 0, 56, 34, 12, 50, 2, 54, 2, 18, 34, 4, 10, 26, 12, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_197915751 {n : ℕ} (hlo : 197915751 ≤ n) (hhi : n ≤ 198084419) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 198084419 [18, 30, 6, 28, 2, 0, 6, 2, 8, 2, 10, 18, 52, 14, 34, 22, 14, 4, 10, 4, 90, 4, 4, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_198084420 {n : ℕ} (hlo : 198084420 ≤ n) (hhi : n ≤ 198253209) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 198253209 [12, 10, 8, 4, 12, 14, 54, 2, 12, 10, 18, 10, 60, 14, 2, 6, 10, 4, 8, 6, 2, 4, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_198253210 {n : ℕ} (hlo : 198253210 ≤ n) (hhi : n ≤ 198422088) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 198422088 [2, 0, 18, 4, 2, 22, 24, 4, 6, 8, 8, 2, 26, 32, 22, 10, 2, 12, 2, 0, 10, 10, 34, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_198422089 {n : ℕ} (hlo : 198422089 ≤ n) (hhi : n ≤ 198590975) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 198590975 [18, 8, 24, 10, 12, 2, 58, 4, 12, 26, 10, 8, 14, 8, 2, 2, 42, 50, 0, 2, 18, 20, 42, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_198590976 {n : ℕ} (hlo : 198590976 ≤ n) (hhi : n ≤ 198759945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 198759945 [18, 6, 28, 20, 28, 12, 0, 8, 38, 2, 10, 48, 2, 28, 26, 16, 2, 4, 18, 2, 12, 38, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_198759946 {n : ℕ} (hlo : 198759946 ≤ n) (hhi : n ≤ 198928956) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 198928956 [14, 6, 22, 2, 34, 2, 4, 10, 20, 2, 32, 12, 32, 34, 12, 24, 104, 6, 22, 16, 14, 0, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_198928957 {n : ℕ} (hlo : 198928957 ≤ n) (hhi : n ≤ 199097994) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 199097994 [14, 46, 68, 4, 6, 14, 0, 18, 14, 22, 12, 38, 10, 12, 64, 28, 14, 76, 12, 2, 12, 8, 6, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_199097995 {n : ℕ} (hlo : 199097995 ≤ n) (hhi : n ≤ 199267149) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 199267149 [0, 8, 6, 18, 42, 4, 14, 32, 12, 34, 80, 68, 0, 10, 2, 8, 6, 16, 8, 36, 8, 4, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_199267150 {n : ℕ} (hlo : 199267150 ≤ n) (hhi : n ≤ 199436387) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 199436387 [6, 12, 14, 48, 34, 24, 2, 20, 26, 24, 4, 6, 10, 0, 10, 2, 82, 6, 14, 6, 10, 10, 34, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_199436388 {n : ℕ} (hlo : 199436388 ≤ n) (hhi : n ≤ 199605716) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 199605716 [46, 0, 0, 14, 4, 54, 0, 4, 0, 2, 8, 20, 14, 8, 2, 12, 2, 12, 14, 24, 28, 46, 56, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_199605717 {n : ℕ} (hlo : 199605717 ≤ n) (hhi : n ≤ 199775121) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 199775121 [24, 10, 6, 20, 4, 30, 6, 28, 2, 6, 52, 2, 18, 22, 2, 2, 22, 24, 26, 6, 14, 18, 8, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_199775122 {n : ℕ} (hlo : 199775122 ≤ n) (hhi : n ≤ 199944591) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 199944591 [54, 2, 18, 0, 52, 0, 0, 22, 8, 8, 24, 28, 18, 8, 4, 10, 4, 76, 16, 2, 0, 8, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_199944592 {n : ℕ} (hlo : 199944592 ≤ n) (hhi : n ≤ 200114142) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 200114142 [0, 6, 0, 12, 2, 4, 20, 6, 10, 8, 6, 20, 28, 30, 22, 2, 36, 16, 4, 16, 34, 34, 46, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_200114143 {n : ℕ} (hlo : 200114143 ≤ n) (hhi : n ≤ 200283680) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 200283680 [36, 66, 26, 0, 0, 28, 50, 6, 62, 38, 10, 0, 10, 14, 24, 36, 2, 18, 62, 6, 28, 4, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_200283681 {n : ℕ} (hlo : 200283681 ≤ n) (hhi : n ≤ 200453339) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 200453339 [4, 30, 8, 18, 40, 30, 12, 62, 10, 6, 8, 14, 2, 56, 2, 6, 20, 16, 18, 2, 0, 2, 48, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_200453340 {n : ℕ} (hlo : 200453340 ≤ n) (hhi : n ≤ 200623013) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 200623013 [58, 0, 48, 2, 30, 4, 54, 2, 26, 10, 12, 26, 8, 26, 8, 16, 10, 4, 34, 34, 16, 58, 58, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_200623014 {n : ℕ} (hlo : 200623014 ≤ n) (hhi : n ≤ 200792840) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 200792840 [4, 20, 6, 64, 8, 54, 6, 32, 14, 12, 4, 8, 38, 18, 38, 18, 2, 0, 2, 6, 20, 10, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_200792841 {n : ℕ} (hlo : 200792841 ≤ n) (hhi : n ≤ 200962697) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 200962697 [10, 6, 18, 12, 14, 24, 0, 20, 6, 52, 18, 2, 28, 74, 0, 4, 12, 14, 48, 32, 18, 8, 34, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_200962698 {n : ℕ} (hlo : 200962698 ≤ n) (hhi : n ≤ 201132695) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 201132695 [6, 10, 24, 2, 24, 0, 6, 24, 10, 18, 38, 14, 4, 6, 10, 28, 32, 4, 24, 20, 0, 2, 0, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_201132696 {n : ℕ} (hlo : 201132696 ≤ n) (hhi : n ≤ 201302753) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 201302753 [12, 22, 32, 18, 0, 16, 12, 20, 16, 48, 22, 0, 14, 8, 2, 12, 16, 10, 26, 6, 20, 6, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_201302754 {n : ℕ} (hlo : 201302754 ≤ n) (hhi : n ≤ 201472842) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 201472842 [4, 2, 18, 0, 30, 40, 30, 22, 6, 38, 14, 32, 2, 4, 68, 16, 8, 12, 14, 40, 30, 4, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_201472843 {n : ℕ} (hlo : 201472843 ≤ n) (hhi : n ≤ 201643097) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 201643097 [8, 0, 6, 0, 4, 6, 24, 2, 16, 8, 2, 8, 6, 4, 0, 18, 22, 38, 24, 2, 30, 8, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_201643098 {n : ℕ} (hlo : 201643098 ≤ n) (hhi : n ≤ 201714027) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 201714027 [12, 6, 22, 18, 2, 36, 10, 32, 8, 22] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro n hlo hhi
  by_cases h196065126 : n ≤ 196233005
  · exact covered_196065126 (by omega) h196065126
  by_cases h196233006 : n ≤ 196400966
  · exact covered_196233006 (by omega) h196233006
  by_cases h196400967 : n ≤ 196568982
  · exact covered_196400967 (by omega) h196400967
  by_cases h196568983 : n ≤ 196737140
  · exact covered_196568983 (by omega) h196568983
  by_cases h196737141 : n ≤ 196905311
  · exact covered_196737141 (by omega) h196737141
  by_cases h196905312 : n ≤ 197073560
  · exact covered_196905312 (by omega) h196905312
  by_cases h197073561 : n ≤ 197241876
  · exact covered_197073561 (by omega) h197073561
  by_cases h197241877 : n ≤ 197410266
  · exact covered_197241877 (by omega) h197241877
  by_cases h197410267 : n ≤ 197578748
  · exact covered_197410267 (by omega) h197410267
  by_cases h197578749 : n ≤ 197747226
  · exact covered_197578749 (by omega) h197578749
  by_cases h197747227 : n ≤ 197915750
  · exact covered_197747227 (by omega) h197747227
  by_cases h197915751 : n ≤ 198084419
  · exact covered_197915751 (by omega) h197915751
  by_cases h198084420 : n ≤ 198253209
  · exact covered_198084420 (by omega) h198084420
  by_cases h198253210 : n ≤ 198422088
  · exact covered_198253210 (by omega) h198253210
  by_cases h198422089 : n ≤ 198590975
  · exact covered_198422089 (by omega) h198422089
  by_cases h198590976 : n ≤ 198759945
  · exact covered_198590976 (by omega) h198590976
  by_cases h198759946 : n ≤ 198928956
  · exact covered_198759946 (by omega) h198759946
  by_cases h198928957 : n ≤ 199097994
  · exact covered_198928957 (by omega) h198928957
  by_cases h199097995 : n ≤ 199267149
  · exact covered_199097995 (by omega) h199097995
  by_cases h199267150 : n ≤ 199436387
  · exact covered_199267150 (by omega) h199267150
  by_cases h199436388 : n ≤ 199605716
  · exact covered_199436388 (by omega) h199436388
  by_cases h199605717 : n ≤ 199775121
  · exact covered_199605717 (by omega) h199605717
  by_cases h199775122 : n ≤ 199944591
  · exact covered_199775122 (by omega) h199775122
  by_cases h199944592 : n ≤ 200114142
  · exact covered_199944592 (by omega) h199944592
  by_cases h200114143 : n ≤ 200283680
  · exact covered_200114143 (by omega) h200114143
  by_cases h200283681 : n ≤ 200453339
  · exact covered_200283681 (by omega) h200283681
  by_cases h200453340 : n ≤ 200623013
  · exact covered_200453340 (by omega) h200453340
  by_cases h200623014 : n ≤ 200792840
  · exact covered_200623014 (by omega) h200623014
  by_cases h200792841 : n ≤ 200962697
  · exact covered_200792841 (by omega) h200792841
  by_cases h200962698 : n ≤ 201132695
  · exact covered_200962698 (by omega) h200962698
  by_cases h201132696 : n ≤ 201302753
  · exact covered_201132696 (by omega) h201132696
  by_cases h201302754 : n ≤ 201472842
  · exact covered_201302754 (by omega) h201302754
  by_cases h201472843 : n ≤ 201643097
  · exact covered_201472843 (by omega) h201472843
  exact covered_201643098 (by omega) hhi
