import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-!
# Prime windows from 538,798,149 through 548,128,443
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_538798149 {n : ℕ} (hlo : 538798149 ≤ n) (hhi : n ≤ 539076485) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 539076485 [6, 24, 36, 36, 22, 72, 42, 16, 18, 14, 10, 48, 4, 26, 8, 4, 2, 34, 6, 40, 8, 0, 40, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_539076486 {n : ℕ} (hlo : 539076486 ≤ n) (hhi : n ≤ 539354984) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 539354984 [24, 6, 4, 20, 4, 26, 0, 32, 12, 2, 2, 52, 2, 12, 20, 4, 4, 0, 16, 34, 32, 18, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_539354985 {n : ℕ} (hlo : 539354985 ≤ n) (hhi : n ≤ 539633547) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 539633547 [0, 24, 16, 6, 0, 14, 22, 22, 36, 10, 0, 14, 2, 14, 2, 4, 16, 34, 16, 24, 32, 48, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_539633548 {n : ℕ} (hlo : 539633548 ≤ n) (hhi : n ≤ 539912184) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 539912184 [2, 4, 30, 32, 4, 6, 6, 10, 8, 24, 34, 8, 0, 8, 70, 40, 2, 16, 10, 4, 4, 10, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_539912185 {n : ℕ} (hlo : 539912185 ≤ n) (hhi : n ≤ 540190868) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 540190868 [6, 12, 8, 28, 8, 4, 8, 12, 14, 4, 14, 12, 4, 0, 4, 44, 36, 4, 16, 68, 54, 8, 12, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_540190869 {n : ℕ} (hlo : 540190869 ≤ n) (hhi : n ≤ 540469629) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 540469629 [10, 14, 0, 12, 10, 0, 8, 36, 4, 2, 12, 2, 10, 14, 14, 22, 2, 28, 4, 64, 10, 30, 28, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_540469630 {n : ℕ} (hlo : 540469630 ≤ n) (hhi : n ≤ 540748466) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 540748466 [6, 50, 4, 18, 18, 12, 0, 34, 0, 14, 28, 62, 24, 16, 2, 30, 0, 34, 8, 0, 10, 4, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_540748467 {n : ℕ} (hlo : 540748467 ≤ n) (hhi : n ≤ 541027337) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 541027337 [60, 6, 22, 14, 36, 12, 40, 14, 0, 14, 2, 10, 26, 48, 4, 20, 8, 12, 38, 0, 2, 0, 64, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_541027338 {n : ℕ} (hlo : 541027338 ≤ n) (hhi : n ≤ 541306320) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 541306320 [6, 24, 0, 4, 6, 32, 4, 54, 14, 44, 4, 2, 8, 2, 26, 2, 4, 44, 10, 16, 24, 4, 32, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_541306321 {n : ℕ} (hlo : 541306321 ≤ n) (hhi : n ≤ 541585307) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 541585307 [14, 4, 2, 4, 48, 30, 24, 8, 26, 0, 58, 6, 52, 18, 2, 70, 40, 4, 44, 18, 4, 4, 14, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_541585308 {n : ℕ} (hlo : 541585308 ≤ n) (hhi : n ≤ 541864398) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 541864398 [4, 54, 6, 30, 8, 6, 4, 8, 20, 26, 8, 12, 26, 8, 44, 8, 6, 38, 6, 88, 10, 8, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_541864399 {n : ℕ} (hlo : 541864399 ≤ n) (hhi : n ≤ 542143578) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 542143578 [0, 36, 0, 0, 8, 0, 6, 34, 26, 8, 14, 10, 38, 18, 26, 10, 20, 10, 10, 16, 30, 26, 28, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_542143579 {n : ℕ} (hlo : 542143579 ≤ n) (hhi : n ≤ 542422785) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 542422785 [0, 42, 6, 26, 6, 16, 8, 28, 32, 34, 24, 2, 26, 28, 8, 56, 2, 6, 26, 16, 0, 22, 20, 70] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_542422786 {n : ℕ} (hlo : 542422786 ≤ n) (hhi : n ≤ 542702175) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 542702175 [8, 6, 28, 6, 14, 18, 16, 6, 8, 2, 8, 2, 4, 74, 0, 14, 22, 16, 4, 4, 0, 4, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_542702176 {n : ℕ} (hlo : 542702176 ≤ n) (hhi : n ≤ 542981598) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 542981598 [2, 28, 0, 18, 24, 30, 20, 4, 10, 44, 6, 4, 20, 26, 0, 4, 2, 6, 28, 26, 16, 0, 2, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_542981599 {n : ℕ} (hlo : 542981599 ≤ n) (hhi : n ≤ 543261054) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 543261054 [26, 22, 6, 14, 4, 32, 0, 58, 46, 2, 2, 18, 2, 20, 14, 4, 4, 8, 36, 44, 0, 10, 44, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_543261055 {n : ℕ} (hlo : 543261055 ≤ n) (hhi : n ≤ 543540588) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 543540588 [6, 0, 12, 0, 12, 26, 6, 28, 2, 64, 6, 14, 16, 8, 2, 12, 42, 20, 22, 0, 50, 4, 18, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_543540589 {n : ℕ} (hlo : 543540589 ≤ n) (hhi : n ≤ 543820185) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 543820185 [8, 6, 34, 30, 14, 24, 0, 4, 8, 10, 44, 38, 0, 40, 2, 20, 22, 22, 4, 46, 16, 4, 34, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_543820186 {n : ℕ} (hlo : 543820186 ≤ n) (hhi : n ≤ 544099914) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 544099914 [0, 20, 6, 0, 4, 2, 0, 10, 10, 44, 12, 4, 0, 4, 24, 26, 16, 54, 2, 10, 12, 14, 46, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_544099915 {n : ℕ} (hlo : 544099915 ≤ n) (hhi : n ≤ 544379721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 544379721 [12, 8, 6, 18, 6, 28, 2, 4, 14, 10, 26, 2, 8, 2, 30, 20, 22, 12, 14, 10, 22, 4, 10, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_544379722 {n : ℕ} (hlo : 544379722 ≤ n) (hhi : n ≤ 544659510) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 544659510 [12, 86, 16, 8, 16, 2, 18, 4, 16, 12, 8, 56, 10, 2, 8, 2, 10, 70, 68, 40, 4, 6, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_544659511 {n : ℕ} (hlo : 544659511 ≤ n) (hhi : n ≤ 544939448) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 544939448 [2, 16, 24, 12, 0, 30, 6, 0, 10, 2, 18, 10, 50, 6, 16, 2, 4, 40, 22, 4, 50, 4, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_544939449 {n : ℕ} (hlo : 544939449 ≤ n) (hhi : n ≤ 545219420) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 545219420 [28, 14, 10, 42, 6, 6, 18, 56, 6, 10, 8, 24, 2, 10, 2, 30, 22, 16, 22, 0, 4, 10, 68, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_545219421 {n : ℕ} (hlo : 545219421 ≤ n) (hhi : n ≤ 545499467) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 545499467 [34, 36, 6, 8, 4, 42, 2, 6, 2, 0, 58, 0, 34, 60, 8, 10, 2, 10, 42, 8, 12, 2, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_545499468 {n : ℕ} (hlo : 545499468 ≤ n) (hhi : n ≤ 545779518) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 545779518 [18, 36, 78, 48, 46, 8, 30, 10, 8, 22, 44, 20, 0, 22, 30, 2, 30, 4, 4, 2, 40, 18, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_545779519 {n : ℕ} (hlo : 545779519 ≤ n) (hhi : n ≤ 546059741) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 546059741 [14, 4, 0, 0, 6, 0, 20, 64, 4, 12, 76, 6, 8, 8, 22, 2, 4, 10, 4, 14, 24, 16, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_546059742 {n : ℕ} (hlo : 546059742 ≤ n) (hhi : n ≤ 546340049) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 546340049 [6, 18, 16, 6, 0, 14, 30, 24, 30, 4, 2, 2, 30, 4, 2, 24, 10, 22, 4, 40, 12, 4, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_546340050 {n : ℕ} (hlo : 546340050 ≤ n) (hhi : n ≤ 546620339) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 546620339 [6, 12, 6, 16, 32, 60, 6, 64, 8, 8, 4, 18, 22, 18, 10, 48, 6, 40, 28, 10, 32, 24, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_546620340 {n : ℕ} (hlo : 546620340 ≤ n) (hhi : n ≤ 546900747) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 546900747 [30, 4, 8, 16, 2, 28, 32, 10, 28, 36, 2, 10, 18, 4, 6, 34, 26, 0, 40, 14, 16, 16, 18, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_546900748 {n : ℕ} (hlo : 546900748 ≤ n) (hhi : n ≤ 547181198) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 547181198 [2, 78, 22, 0, 54, 2, 16, 8, 38, 0, 4, 14, 30, 32, 20, 10, 20, 18, 2, 12, 26, 12, 22, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_547181199 {n : ℕ} (hlo : 547181199 ≤ n) (hhi : n ≤ 547461815) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 547461815 [0, 54, 0, 6, 6, 12, 12, 12, 2, 2, 6, 4, 12, 2, 4, 36, 28, 28, 10, 0, 10, 8, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_547461816 {n : ℕ} (hlo : 547461816 ≤ n) (hhi : n ≤ 547742502) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 547742502 [0, 4, 8, 42, 4, 2, 10, 0, 4, 18, 2, 38, 22, 18, 2, 4, 4, 14, 4, 12, 22, 14, 24, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_547742503 {n : ℕ} (hlo : 547742503 ≤ n) (hhi : n ≤ 548023157) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 548023157 [2, 42, 22, 24, 30, 36, 8, 16, 16, 14, 24, 8, 34, 8, 6, 34, 44, 4, 16, 30, 10, 34, 8, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_548023158 {n : ℕ} (hlo : 548023158 ≤ n) (hhi : n ≤ 548128443) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 548128443 [4, 6, 6, 42, 2, 4, 0, 66, 10] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n hlo hhi
  by_cases h538798149 : n ≤ 539076485
  · exact covered_538798149 (by omega) h538798149
  by_cases h539076486 : n ≤ 539354984
  · exact covered_539076486 (by omega) h539076486
  by_cases h539354985 : n ≤ 539633547
  · exact covered_539354985 (by omega) h539354985
  by_cases h539633548 : n ≤ 539912184
  · exact covered_539633548 (by omega) h539633548
  by_cases h539912185 : n ≤ 540190868
  · exact covered_539912185 (by omega) h539912185
  by_cases h540190869 : n ≤ 540469629
  · exact covered_540190869 (by omega) h540190869
  by_cases h540469630 : n ≤ 540748466
  · exact covered_540469630 (by omega) h540469630
  by_cases h540748467 : n ≤ 541027337
  · exact covered_540748467 (by omega) h540748467
  by_cases h541027338 : n ≤ 541306320
  · exact covered_541027338 (by omega) h541027338
  by_cases h541306321 : n ≤ 541585307
  · exact covered_541306321 (by omega) h541306321
  by_cases h541585308 : n ≤ 541864398
  · exact covered_541585308 (by omega) h541585308
  by_cases h541864399 : n ≤ 542143578
  · exact covered_541864399 (by omega) h541864399
  by_cases h542143579 : n ≤ 542422785
  · exact covered_542143579 (by omega) h542143579
  by_cases h542422786 : n ≤ 542702175
  · exact covered_542422786 (by omega) h542422786
  by_cases h542702176 : n ≤ 542981598
  · exact covered_542702176 (by omega) h542702176
  by_cases h542981599 : n ≤ 543261054
  · exact covered_542981599 (by omega) h542981599
  by_cases h543261055 : n ≤ 543540588
  · exact covered_543261055 (by omega) h543261055
  by_cases h543540589 : n ≤ 543820185
  · exact covered_543540589 (by omega) h543540589
  by_cases h543820186 : n ≤ 544099914
  · exact covered_543820186 (by omega) h543820186
  by_cases h544099915 : n ≤ 544379721
  · exact covered_544099915 (by omega) h544099915
  by_cases h544379722 : n ≤ 544659510
  · exact covered_544379722 (by omega) h544379722
  by_cases h544659511 : n ≤ 544939448
  · exact covered_544659511 (by omega) h544659511
  by_cases h544939449 : n ≤ 545219420
  · exact covered_544939449 (by omega) h544939449
  by_cases h545219421 : n ≤ 545499467
  · exact covered_545219421 (by omega) h545219421
  by_cases h545499468 : n ≤ 545779518
  · exact covered_545499468 (by omega) h545499468
  by_cases h545779519 : n ≤ 546059741
  · exact covered_545779519 (by omega) h545779519
  by_cases h546059742 : n ≤ 546340049
  · exact covered_546059742 (by omega) h546059742
  by_cases h546340050 : n ≤ 546620339
  · exact covered_546340050 (by omega) h546340050
  by_cases h546620340 : n ≤ 546900747
  · exact covered_546620340 (by omega) h546620340
  by_cases h546900748 : n ≤ 547181198
  · exact covered_546900748 (by omega) h546900748
  by_cases h547181199 : n ≤ 547461815
  · exact covered_547181199 (by omega) h547181199
  by_cases h547461816 : n ≤ 547742502
  · exact covered_547461816 (by omega) h547461816
  by_cases h547742503 : n ≤ 548023157
  · exact covered_547742503 (by omega) h547742503
  exact covered_548023158 (by omega) hhi
