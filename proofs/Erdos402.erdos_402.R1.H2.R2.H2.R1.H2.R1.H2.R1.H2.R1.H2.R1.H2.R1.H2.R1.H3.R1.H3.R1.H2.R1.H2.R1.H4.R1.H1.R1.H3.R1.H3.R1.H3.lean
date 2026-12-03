import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

/-!
# Prime windows from 269,104,499 through 275,716,978
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_269104499 {n : ℕ} (hlo : 269104499 ≤ n) (hhi : n ≤ 269301207) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 269301207 [8, 14, 26, 28, 14, 0, 24, 22, 28, 8, 6, 8, 36, 22, 0, 0, 4, 26, 18, 10, 8, 24, 18, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_269301208 {n : ℕ} (hlo : 269301208 ≤ n) (hhi : n ≤ 269498032) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 269498032 [12, 22, 2, 6, 44, 2, 0, 26, 6, 38, 0, 14, 22, 16, 26, 0, 12, 34, 8, 0, 0, 6, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_269498033 {n : ℕ} (hlo : 269498033 ≤ n) (hhi : n ≤ 269694823) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 269694823 [22, 18, 62, 26, 28, 6, 6, 16, 14, 40, 40, 10, 24, 20, 36, 0, 0, 32, 12, 12, 42, 4, 32, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_269694824 {n : ℕ} (hlo : 269694824 ≤ n) (hhi : n ≤ 269891778) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 269891778 [10, 8, 14, 18, 4, 12, 16, 4, 6, 26, 42, 52, 4, 8, 6, 8, 18, 30, 12, 12, 10, 2, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_269891779 {n : ℕ} (hlo : 269891779 ≤ n) (hhi : n ≤ 270088747) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 270088747 [24, 2, 14, 4, 2, 12, 30, 4, 58, 8, 18, 40, 34, 2, 12, 26, 48, 0, 4, 8, 52, 24, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_270088748 {n : ℕ} (hlo : 270088748 ≤ n) (hhi : n ≤ 270285787) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 270285787 [2, 20, 34, 6, 4, 38, 22, 14, 70, 0, 34, 2, 18, 16, 40, 38, 4, 18, 20, 0, 28, 18, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_270285788 {n : ℕ} (hlo : 270285788 ≤ n) (hhi : n ≤ 270482997) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 270482997 [2, 14, 4, 12, 20, 14, 24, 4, 10, 8, 30, 10, 4, 22, 16, 6, 2, 12, 6, 4, 24, 0, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_270482998 {n : ℕ} (hlo : 270482998 ≤ n) (hhi : n ≤ 270680257) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 270680257 [8, 8, 6, 14, 38, 8, 0, 26, 34, 10, 12, 2, 0, 38, 2, 10, 18, 20, 4, 18, 12, 0, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_270680258 {n : ℕ} (hlo : 270680258 ≤ n) (hhi : n ≤ 270877569) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 270877569 [4, 18, 34, 2, 2, 14, 8, 4, 16, 24, 16, 52, 10, 2, 14, 6, 12, 28, 24, 0, 8, 6, 0, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_270877570 {n : ℕ} (hlo : 270877570 ≤ n) (hhi : n ≤ 271074978) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 271074978 [8, 8, 0, 34, 2, 18, 18, 46, 14, 12, 10, 4, 8, 0, 0, 0, 4, 6, 2, 16, 12, 6, 58, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_271074979 {n : ℕ} (hlo : 271074979 ≤ n) (hhi : n ≤ 271272420) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 271272420 [0, 2, 14, 16, 20, 56, 8, 0, 14, 6, 8, 0, 10, 28, 36, 34, 8, 4, 0, 36, 2, 36, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_271272421 {n : ℕ} (hlo : 271272421 ≤ n) (hhi : n ≤ 271469914) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 271469914 [30, 14, 32, 4, 2, 0, 0, 46, 14, 18, 14, 42, 16, 8, 2, 0, 6, 18, 64, 0, 18, 24, 20, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_271469915 {n : ℕ} (hlo : 271469915 ≤ n) (hhi : n ≤ 271667527) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 271667527 [8, 20, 20, 22, 8, 0, 28, 34, 22, 6, 4, 16, 14, 6, 0, 4, 14, 22, 12, 0, 2, 0, 36, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_271667528 {n : ℕ} (hlo : 271667528 ≤ n) (hhi : n ≤ 271865236) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 271865236 [2, 28, 30, 28, 14, 6, 0, 2, 6, 2, 0, 10, 2, 12, 6, 24, 24, 10, 0, 14, 6, 0, 8, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_271865237 {n : ℕ} (hlo : 271865237 ≤ n) (hhi : n ≤ 272062942) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 272062942 [56, 26, 40, 12, 22, 0, 18, 10, 56, 10, 4, 12, 14, 0, 0, 6, 6, 82, 6, 0, 6, 12, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_272062943 {n : ℕ} (hlo : 272062943 ≤ n) (hhi : n ≤ 272260674) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 272260674 [38, 46, 12, 28, 14, 8, 4, 50, 6, 2, 6, 50, 18, 8, 8, 10, 8, 30, 76, 14, 4, 32, 30, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_272260675 {n : ℕ} (hlo : 272260675 ≤ n) (hhi : n ≤ 272458489) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 272458489 [2, 8, 42, 20, 2, 14, 6, 34, 20, 18, 4, 32, 4, 64, 20, 16, 14, 18, 0, 66, 0, 6, 36, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_272458490 {n : ℕ} (hlo : 272458490 ≤ n) (hhi : n ≤ 272656420) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 272656420 [10, 26, 2, 6, 16, 2, 4, 16, 38, 12, 44, 40, 10, 30, 16, 0, 30, 6, 44, 6, 12, 6, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_272656421 {n : ℕ} (hlo : 272656421 ≤ n) (hhi : n ≤ 272854453) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 272854453 [20, 4, 12, 16, 8, 2, 2, 30, 8, 0, 10, 8, 4, 12, 30, 12, 6, 24, 0, 60, 36, 30, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_272854454 {n : ℕ} (hlo : 272854454 ≤ n) (hhi : n ≤ 273052497) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 273052497 [10, 0, 56, 68, 4, 0, 10, 10, 54, 20, 6, 20, 0, 22, 28, 20, 30, 18, 6, 16, 0, 14, 18, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_273052498 {n : ℕ} (hlo : 273052498 ≤ n) (hhi : n ≤ 273250627) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 273250627 [6, 8, 2, 8, 14, 4, 28, 50, 10, 6, 10, 26, 52, 6, 0, 36, 22, 18, 20, 10, 36, 18, 38, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_273250628 {n : ℕ} (hlo : 273250628 ≤ n) (hhi : n ≤ 273448890) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 273448890 [2, 28, 12, 26, 32, 28, 4, 2, 12, 26, 4, 10, 18, 4, 12, 16, 0, 18, 0, 26, 16, 6, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_273448891 {n : ℕ} (hlo : 273448891 ≤ n) (hhi : n ≤ 273647160) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 273647160 [8, 54, 32, 50, 10, 24, 16, 24, 10, 4, 22, 20, 4, 72, 0, 12, 12, 24, 12, 6, 6, 4, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_273647161 {n : ℕ} (hlo : 273647161 ≤ n) (hhi : n ≤ 273845475) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 273845475 [20, 6, 4, 30, 4, 20, 4, 8, 10, 12, 50, 16, 0, 2, 32, 10, 24, 8, 48, 12, 18, 76, 62, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_273845476 {n : ℕ} (hlo : 273845476 ≤ n) (hhi : n ≤ 274043923) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 274043923 [14, 6, 32, 32, 14, 4, 44, 28, 0, 26, 28, 6, 14, 10, 2, 22, 6, 14, 36, 0, 4, 8, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_274043924 {n : ℕ} (hlo : 274043924 ≤ n) (hhi : n ≤ 274242441) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 274242441 [14, 2, 4, 32, 8, 18, 4, 34, 22, 22, 18, 16, 28, 20, 2, 6, 4, 50, 0, 0, 30, 4, 26, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_274242442 {n : ℕ} (hlo : 274242442 ≤ n) (hhi : n ≤ 274440967) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 274440967 [26, 2, 38, 14, 0, 40, 8, 16, 22, 4, 0, 4, 14, 148, 12, 20, 18, 0, 0, 18, 10, 32, 26, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_274440968 {n : ℕ} (hlo : 274440968 ≤ n) (hhi : n ≤ 274639666) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 274639666 [16, 0, 2, 8, 14, 14, 4, 88, 12, 10, 8, 6, 4, 10, 0, 4, 2, 10, 20, 24, 22, 0, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_274639667 {n : ℕ} (hlo : 274639667 ≤ n) (hhi : n ≤ 274838421) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 274838421 [16, 38, 18, 4, 2, 8, 2, 34, 10, 16, 54, 8, 28, 10, 2, 28, 14, 0, 28, 0, 6, 0, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_274838422 {n : ℕ} (hlo : 274838422 ≤ n) (hhi : n ≤ 275037199) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 275037199 [20, 2, 12, 10, 32, 8, 2, 10, 4, 40, 40, 12, 16, 22, 74, 12, 20, 0, 22, 14, 16, 14, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_275037200 {n : ℕ} (hlo : 275037200 ≤ n) (hhi : n ≤ 275236051) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 275236051 [32, 10, 0, 4, 20, 14, 14, 8, 12, 28, 2, 34, 4, 0, 8, 0, 56, 0, 16, 54, 2, 60, 34, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_275236052 {n : ℕ} (hlo : 275236052 ≤ n) (hhi : n ≤ 275434990) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 275434990 [32, 112, 2, 2, 0, 16, 14, 28, 40, 2, 0, 4, 10, 52, 10, 10, 6, 24, 0, 0, 0, 24, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_275434991 {n : ℕ} (hlo : 275434991 ≤ n) (hhi : n ≤ 275634028) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 275634028 [14, 2, 10, 0, 34, 18, 10, 4, 70, 8, 18, 2, 0, 8, 34, 12, 6, 18, 18, 2, 4, 20, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_275634029 {n : ℕ} (hlo : 275634029 ≤ n) (hhi : n ≤ 275716978) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 275716978 [44, 20, 8, 10, 0, 38, 20, 0, 4, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro n hlo hhi
  by_cases h269104499 : n ≤ 269301207
  · exact covered_269104499 (by omega) h269104499
  by_cases h269301208 : n ≤ 269498032
  · exact covered_269301208 (by omega) h269301208
  by_cases h269498033 : n ≤ 269694823
  · exact covered_269498033 (by omega) h269498033
  by_cases h269694824 : n ≤ 269891778
  · exact covered_269694824 (by omega) h269694824
  by_cases h269891779 : n ≤ 270088747
  · exact covered_269891779 (by omega) h269891779
  by_cases h270088748 : n ≤ 270285787
  · exact covered_270088748 (by omega) h270088748
  by_cases h270285788 : n ≤ 270482997
  · exact covered_270285788 (by omega) h270285788
  by_cases h270482998 : n ≤ 270680257
  · exact covered_270482998 (by omega) h270482998
  by_cases h270680258 : n ≤ 270877569
  · exact covered_270680258 (by omega) h270680258
  by_cases h270877570 : n ≤ 271074978
  · exact covered_270877570 (by omega) h270877570
  by_cases h271074979 : n ≤ 271272420
  · exact covered_271074979 (by omega) h271074979
  by_cases h271272421 : n ≤ 271469914
  · exact covered_271272421 (by omega) h271272421
  by_cases h271469915 : n ≤ 271667527
  · exact covered_271469915 (by omega) h271469915
  by_cases h271667528 : n ≤ 271865236
  · exact covered_271667528 (by omega) h271667528
  by_cases h271865237 : n ≤ 272062942
  · exact covered_271865237 (by omega) h271865237
  by_cases h272062943 : n ≤ 272260674
  · exact covered_272062943 (by omega) h272062943
  by_cases h272260675 : n ≤ 272458489
  · exact covered_272260675 (by omega) h272260675
  by_cases h272458490 : n ≤ 272656420
  · exact covered_272458490 (by omega) h272458490
  by_cases h272656421 : n ≤ 272854453
  · exact covered_272656421 (by omega) h272656421
  by_cases h272854454 : n ≤ 273052497
  · exact covered_272854454 (by omega) h272854454
  by_cases h273052498 : n ≤ 273250627
  · exact covered_273052498 (by omega) h273052498
  by_cases h273250628 : n ≤ 273448890
  · exact covered_273250628 (by omega) h273250628
  by_cases h273448891 : n ≤ 273647160
  · exact covered_273448891 (by omega) h273448891
  by_cases h273647161 : n ≤ 273845475
  · exact covered_273647161 (by omega) h273647161
  by_cases h273845476 : n ≤ 274043923
  · exact covered_273845476 (by omega) h273845476
  by_cases h274043924 : n ≤ 274242441
  · exact covered_274043924 (by omega) h274043924
  by_cases h274242442 : n ≤ 274440967
  · exact covered_274242442 (by omega) h274242442
  by_cases h274440968 : n ≤ 274639666
  · exact covered_274440968 (by omega) h274440968
  by_cases h274639667 : n ≤ 274838421
  · exact covered_274639667 (by omega) h274639667
  by_cases h274838422 : n ≤ 275037199
  · exact covered_274838422 (by omega) h274838422
  by_cases h275037200 : n ≤ 275236051
  · exact covered_275037200 (by omega) h275037200
  by_cases h275236052 : n ≤ 275434990
  · exact covered_275236052 (by omega) h275236052
  by_cases h275434991 : n ≤ 275634028
  · exact covered_275434991 (by omega) h275434991
  exact covered_275634029 (by omega) hhi
