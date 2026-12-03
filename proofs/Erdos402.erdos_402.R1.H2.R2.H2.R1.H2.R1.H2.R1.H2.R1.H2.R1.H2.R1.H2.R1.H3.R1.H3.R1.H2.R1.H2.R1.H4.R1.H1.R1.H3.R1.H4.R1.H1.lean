import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1

/-!
# Prime windows from 275,716,979 through 282,401,154
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_275716979 {n : ℕ} (hlo : 275716979 ≤ n) (hhi : n ≤ 275916080) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 275916080 [20, 16, 16, 12, 8, 38, 28, 14, 0, 18, 12, 4, 6, 46, 18, 10, 30, 20, 26, 4, 8, 2, 0, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_275916081 {n : ℕ} (hlo : 275916081 ≤ n) (hhi : n ≤ 276115312) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 276115312 [22, 0, 22, 4, 2, 6, 12, 2, 6, 0, 0, 48, 4, 46, 2, 0, 26, 8, 28, 2, 6, 0, 8, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_276115313 {n : ℕ} (hlo : 276115313 ≤ n) (hhi : n ≤ 276314560) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 276314560 [32, 0, 2, 4, 16, 32, 10, 30, 8, 12, 10, 18, 2, 30, 62, 8, 8, 2, 44, 8, 38, 0, 14, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_276314561 {n : ℕ} (hlo : 276314561 ≤ n) (hhi : n ≤ 276513814) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 276513814 [38, 6, 14, 58, 34, 2, 0, 6, 22, 6, 30, 72, 80, 2, 2, 24, 2, 20, 4, 36, 14, 16, 52, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_276513815 {n : ℕ} (hlo : 276513815 ≤ n) (hhi : n ≤ 276713198) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 276713198 [2, 6, 20, 28, 42, 10, 2, 16, 0, 12, 42, 26, 30, 50, 20, 32, 6, 4, 12, 2, 8, 10, 12, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_276713199 {n : ℕ} (hlo : 276713199 ≤ n) (hhi : n ≤ 276912680) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 276912680 [58, 48, 2, 16, 16, 12, 6, 0, 6, 6, 8, 0, 6, 14, 36, 10, 18, 10, 2, 30, 8, 18, 40, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_276912681 {n : ℕ} (hlo : 276912681 ≤ n) (hhi : n ≤ 277112195) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 277112195 [18, 2, 4, 24, 20, 14, 18, 0, 12, 6, 12, 4, 18, 2, 2, 44, 22, 30, 44, 28, 44, 2, 24, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_277112196 {n : ℕ} (hlo : 277112196 ≤ n) (hhi : n ≤ 277311752) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 277311752 [12, 14, 0, 16, 40, 90, 10, 2, 88, 12, 8, 0, 40, 44, 2, 20, 4, 8, 6, 22, 20, 32, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_277311753 {n : ℕ} (hlo : 277311753 ≤ n) (hhi : n ≤ 277511465) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 277511465 [6, 14, 0, 8, 4, 2, 18, 6, 6, 28, 18, 12, 14, 14, 14, 6, 38, 38, 4, 6, 4, 44, 12, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_277511466 {n : ℕ} (hlo : 277511466 ≤ n) (hhi : n ≤ 277711276) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 277711276 [24, 28, 2, 16, 4, 0, 14, 0, 22, 8, 6, 0, 16, 10, 18, 58, 6, 14, 4, 32, 0, 6, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_277711277 {n : ℕ} (hlo : 277711277 ≤ n) (hhi : n ≤ 277911094) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 277911094 [16, 2, 0, 34, 2, 2, 66, 0, 48, 10, 6, 0, 6, 8, 2, 8, 70, 2, 8, 14, 6, 60, 8, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_277911095 {n : ℕ} (hlo : 277911095 ≤ n) (hhi : n ≤ 278110979) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 278110979 [22, 2, 36, 2, 16, 0, 24, 0, 30, 2, 76, 8, 10, 4, 20, 8, 90, 10, 6, 16, 2, 2, 16, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_278110980 {n : ℕ} (hlo : 278110980 ≤ n) (hhi : n ≤ 278310956) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 278310956 [28, 6, 20, 10, 16, 0, 0, 0, 20, 30, 0, 24, 48, 8, 32, 36, 8, 8, 16, 2, 2, 34, 8, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_278310957 {n : ℕ} (hlo : 278310957 ≤ n) (hhi : n ≤ 278510945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 278510945 [10, 4, 10, 10, 12, 22, 2, 40, 60, 0, 72, 8, 4, 32, 8, 80, 44, 46, 32, 0, 8, 0, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_278510946 {n : ℕ} (hlo : 278510946 ≤ n) (hhi : n ≤ 278710969) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 278710969 [24, 8, 18, 8, 34, 8, 16, 12, 20, 130, 32, 6, 34, 34, 32, 2, 38, 8, 30, 10, 12, 36, 28, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_278710970 {n : ℕ} (hlo : 278710970 ≤ n) (hhi : n ≤ 278911219) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 278911219 [20, 4, 30, 4, 4, 0, 0, 16, 6, 18, 6, 0, 0, 10, 32, 0, 4, 6, 34, 42, 14, 6, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_278911220 {n : ℕ} (hlo : 278911220 ≤ n) (hhi : n ≤ 279111488) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 279111488 [2, 28, 22, 16, 10, 6, 32, 60, 4, 14, 4, 6, 18, 4, 12, 16, 6, 10, 36, 4, 50, 2, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_279111489 {n : ℕ} (hlo : 279111489 ≤ n) (hhi : n ≤ 279311810) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 279311810 [16, 16, 4, 4, 6, 12, 18, 12, 64, 6, 18, 0, 86, 30, 10, 20, 8, 0, 2, 8, 4, 38, 28, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_279311811 {n : ℕ} (hlo : 279311811 ≤ n) (hhi : n ≤ 279512228) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 279512228 [18, 8, 10, 16, 22, 0, 36, 6, 42, 18, 6, 0, 14, 6, 20, 14, 4, 6, 58, 0, 34, 22, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_279512229 {n : ℕ} (hlo : 279512229 ≤ n) (hhi : n ≤ 279712751) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 279712751 [6, 2, 6, 14, 12, 12, 22, 8, 6, 6, 16, 20, 6, 0, 14, 22, 8, 32, 2, 24, 8, 4, 4, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_279712752 {n : ℕ} (hlo : 279712752 ≤ n) (hhi : n ≤ 279913252) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 279913252 [6, 20, 0, 14, 10, 42, 8, 0, 18, 12, 12, 22, 18, 128, 32, 10, 2, 18, 22, 18, 20, 30, 20, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_279913253 {n : ℕ} (hlo : 279913253 ≤ n) (hhi : n ≤ 280113818) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 280113818 [118, 2, 28, 10, 52, 18, 0, 0, 8, 18, 10, 0, 12, 2, 28, 24, 10, 8, 12, 38, 28, 22, 58, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_280113819 {n : ℕ} (hlo : 280113819 ≤ n) (hhi : n ≤ 280314517) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 280314517 [58, 34, 10, 12, 14, 18, 2, 4, 14, 42, 22, 8, 12, 30, 2, 4, 0, 32, 14, 4, 20, 16, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_280314518 {n : ℕ} (hlo : 280314518 ≤ n) (hhi : n ≤ 280515371) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 280515371 [4, 2, 6, 2, 18, 18, 6, 12, 0, 4, 6, 8, 4, 4, 30, 16, 2, 6, 10, 50, 6, 0, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_280515372 {n : ℕ} (hlo : 280515372 ≤ n) (hhi : n ≤ 280716248) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 280716248 [6, 4, 40, 4, 2, 26, 18, 12, 6, 18, 12, 28, 2, 14, 6, 40, 18, 10, 0, 10, 2, 10, 26, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_280716249 {n : ℕ} (hlo : 280716249 ≤ n) (hhi : n ≤ 280917151) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 280917151 [18, 8, 6, 2, 64, 38, 0, 12, 6, 4, 0, 38, 6, 14, 2, 66, 10, 30, 28, 24, 32, 0, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_280917152 {n : ℕ} (hlo : 280917152 ≤ n) (hhi : n ≤ 281118164) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 281118164 [26, 12, 16, 28, 2, 50, 16, 24, 0, 8, 4, 2, 6, 14, 18, 16, 6, 8, 4, 12, 2, 22, 28, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_281118165 {n : ℕ} (hlo : 281118165 ≤ n) (hhi : n ≤ 281319188) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 281319188 [10, 10, 12, 10, 76, 0, 10, 24, 12, 18, 0, 6, 12, 26, 52, 18, 14, 38, 14, 10, 14, 14, 4, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_281319189 {n : ℕ} (hlo : 281319189 ≤ n) (hhi : n ≤ 281520308) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 281520308 [16, 12, 16, 44, 6, 24, 40, 50, 6, 18, 6, 18, 4, 16, 12, 20, 14, 2, 34, 2, 18, 16, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_281520309 {n : ℕ} (hlo : 281520309 ≤ n) (hhi : n ≤ 281721526) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 281721526 [0, 44, 0, 26, 0, 22, 80, 0, 30, 4, 2, 10, 6, 10, 0, 22, 0, 8, 26, 22, 12, 4, 16, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_281721527 {n : ℕ} (hlo : 281721527 ≤ n) (hhi : n ≤ 281922830) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 281922830 [14, 28, 36, 44, 12, 24, 4, 0, 0, 2, 4, 18, 8, 0, 8, 8, 10, 18, 2, 20, 2, 4, 48, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_281922831 {n : ℕ} (hlo : 281922831 ≤ n) (hhi : n ≤ 282124168) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 282124168 [4, 16, 16, 30, 4, 4, 0, 0, 12, 2, 12, 0, 22, 8, 32, 56, 20, 40, 48, 4, 6, 18, 50, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_282124169 {n : ℕ} (hlo : 282124169 ≤ n) (hhi : n ≤ 282325583) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 282325583 [10, 2, 12, 26, 10, 0, 6, 0, 6, 26, 0, 48, 10, 34, 2, 6, 50, 28, 8, 8, 32, 16, 2, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_282325584 {n : ℕ} (hlo : 282325584 ≤ n) (hhi : n ≤ 282401154) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 282401154 [0, 4, 22, 2, 24, 6, 6, 4, 36] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro n hlo hhi
  by_cases h275716979 : n ≤ 275916080
  · exact covered_275716979 (by omega) h275716979
  by_cases h275916081 : n ≤ 276115312
  · exact covered_275916081 (by omega) h275916081
  by_cases h276115313 : n ≤ 276314560
  · exact covered_276115313 (by omega) h276115313
  by_cases h276314561 : n ≤ 276513814
  · exact covered_276314561 (by omega) h276314561
  by_cases h276513815 : n ≤ 276713198
  · exact covered_276513815 (by omega) h276513815
  by_cases h276713199 : n ≤ 276912680
  · exact covered_276713199 (by omega) h276713199
  by_cases h276912681 : n ≤ 277112195
  · exact covered_276912681 (by omega) h276912681
  by_cases h277112196 : n ≤ 277311752
  · exact covered_277112196 (by omega) h277112196
  by_cases h277311753 : n ≤ 277511465
  · exact covered_277311753 (by omega) h277311753
  by_cases h277511466 : n ≤ 277711276
  · exact covered_277511466 (by omega) h277511466
  by_cases h277711277 : n ≤ 277911094
  · exact covered_277711277 (by omega) h277711277
  by_cases h277911095 : n ≤ 278110979
  · exact covered_277911095 (by omega) h277911095
  by_cases h278110980 : n ≤ 278310956
  · exact covered_278110980 (by omega) h278110980
  by_cases h278310957 : n ≤ 278510945
  · exact covered_278310957 (by omega) h278310957
  by_cases h278510946 : n ≤ 278710969
  · exact covered_278510946 (by omega) h278510946
  by_cases h278710970 : n ≤ 278911219
  · exact covered_278710970 (by omega) h278710970
  by_cases h278911220 : n ≤ 279111488
  · exact covered_278911220 (by omega) h278911220
  by_cases h279111489 : n ≤ 279311810
  · exact covered_279111489 (by omega) h279111489
  by_cases h279311811 : n ≤ 279512228
  · exact covered_279311811 (by omega) h279311811
  by_cases h279512229 : n ≤ 279712751
  · exact covered_279512229 (by omega) h279512229
  by_cases h279712752 : n ≤ 279913252
  · exact covered_279712752 (by omega) h279712752
  by_cases h279913253 : n ≤ 280113818
  · exact covered_279913253 (by omega) h279913253
  by_cases h280113819 : n ≤ 280314517
  · exact covered_280113819 (by omega) h280113819
  by_cases h280314518 : n ≤ 280515371
  · exact covered_280314518 (by omega) h280314518
  by_cases h280515372 : n ≤ 280716248
  · exact covered_280515372 (by omega) h280515372
  by_cases h280716249 : n ≤ 280917151
  · exact covered_280716249 (by omega) h280716249
  by_cases h280917152 : n ≤ 281118164
  · exact covered_280917152 (by omega) h280917152
  by_cases h281118165 : n ≤ 281319188
  · exact covered_281118165 (by omega) h281118165
  by_cases h281319189 : n ≤ 281520308
  · exact covered_281319189 (by omega) h281319189
  by_cases h281520309 : n ≤ 281721526
  · exact covered_281520309 (by omega) h281520309
  by_cases h281721527 : n ≤ 281922830
  · exact covered_281721527 (by omega) h281721527
  by_cases h281922831 : n ≤ 282124168
  · exact covered_281922831 (by omega) h281922831
  by_cases h282124169 : n ≤ 282325583
  · exact covered_282124169 (by omega) h282124169
  exact covered_282325584 (by omega) hhi
