import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-!
# Prime windows from 441,392,327 through 449,840,493
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_441392327 {n : ℕ} (hlo : 441392327 ≤ n) (hhi : n ≤ 441644314) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 441644314 [20, 4, 24, 6, 38, 16, 12, 8, 18, 30, 20, 2, 0, 14, 10, 32, 0, 16, 4, 10, 2, 10, 36, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_441644315 {n : ℕ} (hlo : 441644315 ≤ n) (hhi : n ≤ 441896380) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 441896380 [8, 6, 22, 2, 4, 6, 18, 20, 4, 8, 8, 12, 2, 2, 14, 50, 10, 30, 12, 8, 28, 24, 8, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_441896381 {n : ℕ} (hlo : 441896381 ≤ n) (hhi : n ≤ 442148429) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 442148429 [2, 40, 14, 6, 0, 6, 6, 10, 30, 44, 14, 24, 4, 12, 16, 104, 2, 6, 102, 28, 10, 22, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_442148430 {n : ℕ} (hlo : 442148430 ≤ n) (hhi : n ≤ 442400662) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 442400662 [16, 4, 18, 38, 0, 18, 4, 0, 6, 0, 28, 18, 14, 8, 4, 14, 12, 22, 16, 20, 16, 16, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_442400663 {n : ℕ} (hlo : 442400663 ≤ n) (hhi : n ≤ 442652888) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 442652888 [26, 12, 100, 2, 10, 0, 6, 2, 10, 0, 4, 8, 44, 38, 6, 8, 26, 10, 26, 4, 30, 26, 4, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_442652889 {n : ℕ} (hlo : 442652889 ≤ n) (hhi : n ≤ 442905226) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 442905226 [0, 8, 32, 10, 12, 6, 12, 26, 4, 32, 2, 0, 8, 8, 100, 6, 44, 16, 14, 0, 10, 16, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_442905227 {n : ℕ} (hlo : 442905227 ≤ n) (hhi : n ≤ 443157641) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 443157641 [14, 4, 20, 6, 22, 2, 0, 6, 4, 8, 44, 2, 60, 38, 16, 6, 32, 16, 16, 4, 10, 8, 18, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_443157642 {n : ℕ} (hlo : 443157642 ≤ n) (hhi : n ≤ 443410030) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 443410030 [6, 56, 54, 14, 46, 26, 4, 90, 0, 0, 40, 6, 20, 28, 0, 22, 24, 2, 24, 16, 8, 10, 36, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_443410031 {n : ℕ} (hlo : 443410031 ≤ n) (hhi : n ≤ 443662598) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 443662598 [2, 16, 2, 48, 0, 12, 10, 2, 18, 48, 0, 16, 2, 8, 8, 0, 8, 4, 8, 78, 8, 16, 28, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_443662599 {n : ℕ} (hlo : 443662599 ≤ n) (hhi : n ≤ 443915203) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 443915203 [6, 34, 10, 84, 6, 38, 6, 0, 18, 6, 2, 14, 30, 38, 4, 18, 10, 0, 16, 16, 4, 4, 6, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_443915204 {n : ℕ} (hlo : 443915204 ≤ n) (hhi : n ≤ 444167819) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 444167819 [8, 12, 18, 0, 16, 42, 2, 4, 36, 38, 24, 14, 20, 44, 4, 14, 24, 28, 26, 4, 18, 4, 112, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_444167820 {n : ℕ} (hlo : 444167820 ≤ n) (hhi : n ≤ 444420560) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 444420560 [0, 52, 0, 10, 0, 32, 18, 30, 0, 24, 2, 0, 10, 44, 36, 2, 26, 40, 16, 14, 36, 8, 10, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_444420561 {n : ℕ} (hlo : 444420561 ≤ n) (hhi : n ≤ 444673414) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 444673414 [4, 72, 0, 24, 4, 2, 0, 58, 14, 0, 0, 16, 12, 4, 24, 4, 2, 6, 16, 10, 28, 4, 12, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_444673415 {n : ℕ} (hlo : 444673415 ≤ n) (hhi : n ≤ 444926267) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 444926267 [32, 12, 0, 36, 18, 46, 24, 38, 34, 0, 22, 8, 6, 16, 12, 16, 2, 108, 0, 4, 8, 6, 28, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_444926268 {n : ℕ} (hlo : 444926268 ≤ n) (hhi : n ≤ 445179203) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 445179203 [6, 14, 2, 0, 6, 6, 4, 18, 68, 34, 70, 6, 14, 2, 10, 62, 0, 58, 2, 18, 28, 16, 10, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_445179204 {n : ℕ} (hlo : 445179204 ≤ n) (hhi : n ≤ 445432226) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 445432226 [10, 16, 26, 0, 18, 4, 6, 2, 0, 4, 10, 24, 16, 44, 24, 40, 60, 4, 62, 10, 4, 28, 30, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_445432227 {n : ℕ} (hlo : 445432227 ≤ n) (hhi : n ≤ 445685314) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 445685314 [22, 0, 28, 8, 12, 0, 48, 10, 36, 0, 10, 2, 6, 38, 10, 12, 4, 14, 44, 12, 14, 34, 36, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_445685315 {n : ℕ} (hlo : 445685315 ≤ n) (hhi : n ≤ 445938479) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 445938479 [26, 42, 0, 18, 0, 24, 22, 30, 6, 6, 28, 44, 6, 8, 14, 22, 38, 14, 22, 20, 12, 4, 32, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_445938480 {n : ℕ} (hlo : 445938480 ≤ n) (hhi : n ≤ 446191733) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 446191733 [18, 16, 34, 36, 20, 10, 20, 22, 0, 12, 2, 10, 26, 56, 26, 0, 10, 2, 8, 10, 6, 52, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_446191734 {n : ℕ} (hlo : 446191734 ≤ n) (hhi : n ≤ 446445089) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 446445089 [0, 4, 12, 4, 18, 6, 38, 42, 12, 10, 18, 16, 8, 0, 8, 16, 0, 2, 32, 12, 4, 4, 50, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_446445090 {n : ℕ} (hlo : 446445090 ≤ n) (hhi : n ≤ 446698523) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 446698523 [22, 54, 10, 42, 4, 30, 6, 14, 10, 2, 10, 2, 4, 20, 12, 10, 0, 10, 2, 50, 4, 0, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_446698524 {n : ℕ} (hlo : 446698524 ≤ n) (hhi : n ≤ 446951980) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 446951980 [16, 10, 16, 32, 0, 6, 42, 0, 18, 28, 18, 10, 14, 54, 2, 20, 40, 0, 16, 10, 34, 10, 4, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_446951981 {n : ℕ} (hlo : 446951981 ≤ n) (hhi : n ≤ 447205574) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 447205574 [8, 16, 24, 0, 6, 36, 4, 0, 6, 20, 24, 38, 6, 14, 20, 16, 2, 20, 8, 8, 16, 6, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_447205575 {n : ℕ} (hlo : 447205575 ≤ n) (hhi : n ≤ 447459202) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 447459202 [10, 4, 42, 16, 0, 6, 0, 8, 0, 18, 0, 14, 24, 26, 4, 24, 4, 12, 8, 42, 56, 24, 38, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_447459203 {n : ℕ} (hlo : 447459203 ≤ n) (hhi : n ≤ 447712954) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 447712954 [16, 20, 24, 6, 10, 6, 36, 6, 8, 0, 12, 6, 20, 4, 30, 4, 0, 2, 8, 4, 34, 0, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_447712955 {n : ℕ} (hlo : 447712955 ≤ n) (hhi : n ≤ 447966691) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 447966691 [32, 0, 16, 4, 24, 32, 22, 12, 78, 12, 2, 14, 14, 6, 4, 6, 14, 32, 50, 6, 2, 40, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_447966692 {n : ℕ} (hlo : 447966692 ≤ n) (hhi : n ≤ 448220579) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 448220579 [14, 12, 2, 24, 0, 0, 6, 26, 6, 22, 0, 4, 32, 0, 32, 28, 2, 6, 34, 2, 12, 10, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_448220580 {n : ℕ} (hlo : 448220580 ≤ n) (hhi : n ≤ 448474498) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 448474498 [6, 8, 12, 18, 6, 34, 18, 2, 24, 34, 0, 46, 12, 10, 30, 28, 2, 0, 16, 22, 2, 10, 34, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_448474499 {n : ℕ} (hlo : 448474499 ≤ n) (hhi : n ≤ 448728485) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 448728485 [4, 22, 20, 6, 78, 2, 12, 0, 6, 34, 6, 26, 2, 74, 16, 6, 22, 8, 2, 4, 4, 10, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_448728486 {n : ℕ} (hlo : 448728486 ≤ n) (hhi : n ≤ 448982564) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 448982564 [42, 2, 24, 60, 34, 2, 0, 4, 6, 0, 12, 26, 4, 8, 42, 32, 16, 2, 2, 2, 0, 2, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_448982565 {n : ℕ} (hlo : 448982565 ≤ n) (hhi : n ≤ 449236751) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 449236751 [0, 2, 30, 16, 12, 18, 0, 2, 4, 2, 6, 18, 16, 8, 0, 14, 14, 14, 4, 2, 28, 24, 14, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_449236752 {n : ℕ} (hlo : 449236752 ≤ n) (hhi : n ≤ 449490952) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 449490952 [0, 16, 26, 2, 0, 66, 18, 28, 36, 0, 56, 8, 0, 2, 22, 2, 6, 4, 8, 2, 12, 2, 28, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_449490953 {n : ℕ} (hlo : 449490953 ≤ n) (hhi : n ≤ 449745157) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 449745157 [14, 34, 10, 2, 0, 30, 52, 14, 60, 12, 4, 44, 8, 58, 0, 10, 12, 38, 26, 6, 2, 36, 20, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_449745158 {n : ℕ} (hlo : 449745158 ≤ n) (hhi : n ≤ 449840493) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 449840493 [16, 14, 24, 88, 6, 36, 0, 30, 0] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro n hlo hhi
  by_cases h441392327 : n ≤ 441644314
  · exact covered_441392327 (by omega) h441392327
  by_cases h441644315 : n ≤ 441896380
  · exact covered_441644315 (by omega) h441644315
  by_cases h441896381 : n ≤ 442148429
  · exact covered_441896381 (by omega) h441896381
  by_cases h442148430 : n ≤ 442400662
  · exact covered_442148430 (by omega) h442148430
  by_cases h442400663 : n ≤ 442652888
  · exact covered_442400663 (by omega) h442400663
  by_cases h442652889 : n ≤ 442905226
  · exact covered_442652889 (by omega) h442652889
  by_cases h442905227 : n ≤ 443157641
  · exact covered_442905227 (by omega) h442905227
  by_cases h443157642 : n ≤ 443410030
  · exact covered_443157642 (by omega) h443157642
  by_cases h443410031 : n ≤ 443662598
  · exact covered_443410031 (by omega) h443410031
  by_cases h443662599 : n ≤ 443915203
  · exact covered_443662599 (by omega) h443662599
  by_cases h443915204 : n ≤ 444167819
  · exact covered_443915204 (by omega) h443915204
  by_cases h444167820 : n ≤ 444420560
  · exact covered_444167820 (by omega) h444167820
  by_cases h444420561 : n ≤ 444673414
  · exact covered_444420561 (by omega) h444420561
  by_cases h444673415 : n ≤ 444926267
  · exact covered_444673415 (by omega) h444673415
  by_cases h444926268 : n ≤ 445179203
  · exact covered_444926268 (by omega) h444926268
  by_cases h445179204 : n ≤ 445432226
  · exact covered_445179204 (by omega) h445179204
  by_cases h445432227 : n ≤ 445685314
  · exact covered_445432227 (by omega) h445432227
  by_cases h445685315 : n ≤ 445938479
  · exact covered_445685315 (by omega) h445685315
  by_cases h445938480 : n ≤ 446191733
  · exact covered_445938480 (by omega) h445938480
  by_cases h446191734 : n ≤ 446445089
  · exact covered_446191734 (by omega) h446191734
  by_cases h446445090 : n ≤ 446698523
  · exact covered_446445090 (by omega) h446445090
  by_cases h446698524 : n ≤ 446951980
  · exact covered_446698524 (by omega) h446698524
  by_cases h446951981 : n ≤ 447205574
  · exact covered_446951981 (by omega) h446951981
  by_cases h447205575 : n ≤ 447459202
  · exact covered_447205575 (by omega) h447205575
  by_cases h447459203 : n ≤ 447712954
  · exact covered_447459203 (by omega) h447459203
  by_cases h447712955 : n ≤ 447966691
  · exact covered_447712955 (by omega) h447712955
  by_cases h447966692 : n ≤ 448220579
  · exact covered_447966692 (by omega) h447966692
  by_cases h448220580 : n ≤ 448474498
  · exact covered_448220580 (by omega) h448220580
  by_cases h448474499 : n ≤ 448728485
  · exact covered_448474499 (by omega) h448474499
  by_cases h448728486 : n ≤ 448982564
  · exact covered_448728486 (by omega) h448728486
  by_cases h448982565 : n ≤ 449236751
  · exact covered_448982565 (by omega) h448982565
  by_cases h449236752 : n ≤ 449490952
  · exact covered_449236752 (by omega) h449236752
  by_cases h449490953 : n ≤ 449745157
  · exact covered_449490953 (by omega) h449490953
  exact covered_449745158 (by omega) hhi
