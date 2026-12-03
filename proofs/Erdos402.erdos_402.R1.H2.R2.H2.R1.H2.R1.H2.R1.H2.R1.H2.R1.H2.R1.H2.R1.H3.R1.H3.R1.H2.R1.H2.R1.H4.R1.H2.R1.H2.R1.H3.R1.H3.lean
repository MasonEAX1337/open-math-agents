import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-!
# Prime windows from 449,840,494 through 458,379,280
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_449840494 {n : ℕ} (hlo : 449840494 ≤ n) (hhi : n ≤ 450094803) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 450094803 [24, 0, 4, 2, 80, 18, 2, 8, 26, 26, 4, 6, 4, 2, 66, 44, 22, 108, 22, 18, 6, 6, 0, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_450094804 {n : ℕ} (hlo : 450094804 ≤ n) (hhi : n ≤ 450349257) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 450349257 [0, 20, 2, 14, 2, 0, 4, 8, 20, 20, 86, 10, 10, 34, 16, 10, 4, 16, 2, 4, 24, 30, 0, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_450349258 {n : ℕ} (hlo : 450349258 ≤ n) (hhi : n ≤ 450603678) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 450603678 [62, 6, 2, 62, 0, 32, 32, 14, 14, 14, 30, 14, 46, 6, 56, 4, 10, 10, 18, 12, 50, 16, 56, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_450603679 {n : ℕ} (hlo : 450603679 ≤ n) (hhi : n ≤ 450858308) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 450858308 [0, 18, 4, 6, 4, 0, 4, 18, 10, 12, 28, 4, 6, 22, 50, 0, 26, 18, 4, 12, 14, 24, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_450858309 {n : ℕ} (hlo : 450858309 ≤ n) (hhi : n ≤ 451112996) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 451112996 [24, 28, 14, 20, 2, 10, 0, 20, 14, 4, 4, 14, 0, 34, 4, 26, 24, 10, 30, 10, 2, 16, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_451112997 {n : ℕ} (hlo : 451112997 ≤ n) (hhi : n ≤ 451367696) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 451367696 [12, 0, 0, 8, 16, 2, 56, 38, 8, 12, 28, 46, 46, 22, 16, 6, 4, 2, 44, 10, 32, 34, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_451367697 {n : ℕ} (hlo : 451367697 ≤ n) (hhi : n ≤ 451622492) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 451622492 [12, 30, 14, 12, 22, 2, 38, 24, 4, 2, 34, 26, 22, 4, 18, 16, 26, 0, 0, 10, 2, 0, 52, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_451622493 {n : ℕ} (hlo : 451622493 ≤ n) (hhi : n ≤ 451877408) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 451877408 [22, 18, 20, 2, 10, 8, 14, 14, 14, 0, 0, 16, 10, 14, 10, 6, 4, 4, 6, 22, 8, 34, 20, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_451877409 {n : ℕ} (hlo : 451877409 ≤ n) (hhi : n ≤ 452132328) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 452132328 [40, 2, 44, 8, 42, 2, 14, 16, 14, 6, 42, 16, 14, 16, 10, 22, 4, 28, 24, 12, 0, 12, 0, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_452132329 {n : ℕ} (hlo : 452132329 ≤ n) (hhi : n ≤ 452387348) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 452387348 [0, 2, 6, 4, 24, 8, 8, 38, 4, 72, 10, 28, 36, 8, 22, 0, 8, 16, 12, 18, 8, 48, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_452387349 {n : ℕ} (hlo : 452387349 ≤ n) (hhi : n ≤ 452642466) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 452642466 [16, 8, 2, 6, 2, 10, 30, 32, 38, 10, 46, 8, 6, 2, 36, 4, 26, 0, 0, 18, 0, 0, 24, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_452642467 {n : ℕ} (hlo : 452642467 ≤ n) (hhi : n ≤ 452897625) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 452897625 [44, 6, 6, 28, 12, 34, 2, 24, 2, 26, 0, 2, 0, 14, 30, 10, 40, 16, 12, 18, 12, 34, 18, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_452897626 {n : ℕ} (hlo : 452897626 ≤ n) (hhi : n ≤ 453152867) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 453152867 [2, 0, 44, 42, 8, 2, 8, 68, 20, 34, 4, 16, 16, 4, 8, 6, 2, 10, 8, 0, 22, 14, 4, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_453152868 {n : ℕ} (hlo : 453152868 ≤ n) (hhi : n ≤ 453408180) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 453408180 [12, 4, 4, 26, 6, 4, 26, 68, 66, 10, 8, 0, 2, 6, 8, 46, 4, 10, 2, 6, 42, 6, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_453408181 {n : ℕ} (hlo : 453408181 ≤ n) (hhi : n ≤ 453663555) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 453663555 [14, 22, 22, 30, 2, 8, 16, 14, 0, 4, 8, 0, 26, 22, 36, 4, 44, 16, 6, 32, 28, 2, 10, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_453663556 {n : ℕ} (hlo : 453663556 ≤ n) (hhi : n ≤ 453919031) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 453919031 [14, 28, 4, 18, 10, 2, 8, 0, 8, 8, 18, 4, 10, 10, 86, 10, 10, 10, 8, 34, 6, 6, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_453919032 {n : ℕ} (hlo : 453919032 ≤ n) (hhi : n ≤ 454174550) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 454174550 [10, 2, 18, 14, 32, 14, 8, 8, 28, 2, 14, 10, 16, 16, 10, 4, 16, 12, 34, 0, 48, 6, 32, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_454174551 {n : ℕ} (hlo : 454174551 ≤ n) (hhi : n ≤ 454430060) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 454430060 [24, 6, 14, 66, 8, 2, 26, 34, 24, 20, 4, 6, 10, 2, 6, 76, 22, 26, 14, 10, 24, 92, 10, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_454430061 {n : ℕ} (hlo : 454430061 ≤ n) (hhi : n ≤ 454685637) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 454685637 [12, 46, 2, 2, 74, 4, 12, 4, 36, 10, 2, 12, 20, 12, 4, 26, 42, 8, 30, 18, 114, 14, 42, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_454685638 {n : ℕ} (hlo : 454685638 ≤ n) (hhi : n ≤ 454941419) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 454941419 [14, 18, 6, 44, 4, 0, 2, 4, 38, 0, 52, 0, 8, 0, 16, 62, 4, 6, 0, 0, 10, 12, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_454941420 {n : ℕ} (hlo : 454941420 ≤ n) (hhi : n ≤ 455197103) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 455197103 [0, 0, 0, 2, 110, 14, 2, 70, 6, 28, 38, 6, 110, 4, 18, 20, 4, 12, 22, 134, 4, 6, 0, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_455197104 {n : ℕ} (hlo : 455197104 ≤ n) (hhi : n ≤ 455452931) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 455452931 [0, 0, 98, 0, 2, 14, 16, 14, 18, 14, 18, 4, 20, 16, 6, 4, 2, 18, 4, 36, 36, 68, 28, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_455452932 {n : ℕ} (hlo : 455452932 ≤ n) (hhi : n ≤ 455708912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 455708912 [46, 8, 8, 12, 20, 10, 14, 0, 16, 60, 18, 10, 20, 0, 22, 26, 10, 16, 8, 6, 0, 0, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_455708913 {n : ℕ} (hlo : 455708913 ≤ n) (hhi : n ≤ 455964912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 455964912 [36, 6, 38, 42, 10, 20, 54, 44, 16, 0, 6, 28, 2, 0, 8, 12, 26, 18, 0, 34, 8, 4, 30, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_455964913 {n : ℕ} (hlo : 455964913 ≤ n) (hhi : n ≤ 456221034) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 456221034 [8, 0, 8, 6, 14, 10, 12, 14, 2, 14, 6, 10, 4, 10, 2, 12, 64, 16, 22, 48, 12, 8, 16, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_456221035 {n : ℕ} (hlo : 456221035 ≤ n) (hhi : n ≤ 456477156) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 456477156 [8, 0, 6, 52, 0, 10, 26, 0, 2, 14, 12, 50, 4, 0, 10, 4, 16, 80, 2, 30, 16, 60, 32, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_456477157 {n : ℕ} (hlo : 456477157 ≤ n) (hhi : n ≤ 456733409) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 456733409 [36, 24, 20, 4, 6, 8, 22, 6, 2, 4, 2, 6, 10, 52, 4, 10, 38, 6, 46, 12, 12, 2, 34, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_456733410 {n : ℕ} (hlo : 456733410 ≤ n) (hhi : n ≤ 456989693) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 456989693 [30, 28, 4, 36, 38, 14, 10, 24, 16, 32, 16, 4, 22, 16, 10, 22, 34, 8, 24, 8, 30, 4, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_456989694 {n : ℕ} (hlo : 456989694 ≤ n) (hhi : n ≤ 457246163) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 457246163 [0, 12, 0, 10, 2, 30, 2, 10, 0, 2, 16, 4, 4, 28, 4, 22, 0, 14, 18, 2, 22, 12, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_457246164 {n : ℕ} (hlo : 457246164 ≤ n) (hhi : n ≤ 457502543) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 457502543 [54, 4, 10, 2, 42, 4, 12, 16, 6, 2, 88, 48, 14, 12, 4, 10, 68, 10, 26, 4, 50, 18, 18, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_457502544 {n : ℕ} (hlo : 457502544 ≤ n) (hhi : n ≤ 457759089) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 457759089 [6, 0, 6, 2, 40, 30, 70, 2, 2, 8, 8, 10, 10, 24, 28, 4, 4, 38, 0, 14, 28, 2, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_457759090 {n : ℕ} (hlo : 457759090 ≤ n) (hhi : n ≤ 458015691) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 458015691 [0, 12, 4, 14, 2, 6, 14, 8, 22, 20, 34, 16, 4, 26, 30, 28, 16, 32, 2, 0, 6, 28, 36, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_458015692 {n : ℕ} (hlo : 458015692 ≤ n) (hhi : n ≤ 458272355) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 458272355 [12, 0, 10, 8, 0, 4, 14, 30, 2, 10, 44, 18, 14, 34, 4, 6, 38, 36, 46, 2, 10, 6, 38, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_458272356 {n : ℕ} (hlo : 458272356 ≤ n) (hhi : n ≤ 458379280) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 458379280 [10, 72, 40, 0, 4, 32, 24, 40, 26, 2] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro n hlo hhi
  by_cases h449840494 : n ≤ 450094803
  · exact covered_449840494 (by omega) h449840494
  by_cases h450094804 : n ≤ 450349257
  · exact covered_450094804 (by omega) h450094804
  by_cases h450349258 : n ≤ 450603678
  · exact covered_450349258 (by omega) h450349258
  by_cases h450603679 : n ≤ 450858308
  · exact covered_450603679 (by omega) h450603679
  by_cases h450858309 : n ≤ 451112996
  · exact covered_450858309 (by omega) h450858309
  by_cases h451112997 : n ≤ 451367696
  · exact covered_451112997 (by omega) h451112997
  by_cases h451367697 : n ≤ 451622492
  · exact covered_451367697 (by omega) h451367697
  by_cases h451622493 : n ≤ 451877408
  · exact covered_451622493 (by omega) h451622493
  by_cases h451877409 : n ≤ 452132328
  · exact covered_451877409 (by omega) h451877409
  by_cases h452132329 : n ≤ 452387348
  · exact covered_452132329 (by omega) h452132329
  by_cases h452387349 : n ≤ 452642466
  · exact covered_452387349 (by omega) h452387349
  by_cases h452642467 : n ≤ 452897625
  · exact covered_452642467 (by omega) h452642467
  by_cases h452897626 : n ≤ 453152867
  · exact covered_452897626 (by omega) h452897626
  by_cases h453152868 : n ≤ 453408180
  · exact covered_453152868 (by omega) h453152868
  by_cases h453408181 : n ≤ 453663555
  · exact covered_453408181 (by omega) h453408181
  by_cases h453663556 : n ≤ 453919031
  · exact covered_453663556 (by omega) h453663556
  by_cases h453919032 : n ≤ 454174550
  · exact covered_453919032 (by omega) h453919032
  by_cases h454174551 : n ≤ 454430060
  · exact covered_454174551 (by omega) h454174551
  by_cases h454430061 : n ≤ 454685637
  · exact covered_454430061 (by omega) h454430061
  by_cases h454685638 : n ≤ 454941419
  · exact covered_454685638 (by omega) h454685638
  by_cases h454941420 : n ≤ 455197103
  · exact covered_454941420 (by omega) h454941420
  by_cases h455197104 : n ≤ 455452931
  · exact covered_455197104 (by omega) h455197104
  by_cases h455452932 : n ≤ 455708912
  · exact covered_455452932 (by omega) h455452932
  by_cases h455708913 : n ≤ 455964912
  · exact covered_455708913 (by omega) h455708913
  by_cases h455964913 : n ≤ 456221034
  · exact covered_455964913 (by omega) h455964913
  by_cases h456221035 : n ≤ 456477156
  · exact covered_456221035 (by omega) h456221035
  by_cases h456477157 : n ≤ 456733409
  · exact covered_456477157 (by omega) h456477157
  by_cases h456733410 : n ≤ 456989693
  · exact covered_456733410 (by omega) h456733410
  by_cases h456989694 : n ≤ 457246163
  · exact covered_456989694 (by omega) h456989694
  by_cases h457246164 : n ≤ 457502543
  · exact covered_457246164 (by omega) h457246164
  by_cases h457502544 : n ≤ 457759089
  · exact covered_457502544 (by omega) h457502544
  by_cases h457759090 : n ≤ 458015691
  · exact covered_457759090 (by omega) h457759090
  by_cases h458015692 : n ≤ 458272355
  · exact covered_458015692 (by omega) h458015692
  exact covered_458272356 (by omega) hhi
