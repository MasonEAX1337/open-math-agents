import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1

/-!
# Prime windows from 185,021,192 through 190,503,118
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_185021192 {n : ℕ} (hlo : 185021192 ≤ n) (hhi : n ≤ 185184300) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 185184300 [20, 4, 6, 28, 8, 0, 2, 6, 8, 10, 10, 18, 14, 4, 6, 6, 4, 2, 0, 48, 28, 92, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_185184301 {n : ℕ} (hlo : 185184301 ≤ n) (hhi : n ≤ 185347438) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 185347438 [14, 0, 14, 2, 4, 6, 2, 22, 0, 26, 36, 28, 10, 14, 6, 4, 24, 48, 72, 36, 2, 24, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_185347439 {n : ℕ} (hlo : 185347439 ≤ n) (hhi : n ≤ 185510737) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 185510737 [10, 14, 2, 2, 30, 8, 4, 4, 2, 4, 12, 2, 48, 10, 8, 0, 36, 12, 2, 16, 0, 2, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_185510738 {n : ℕ} (hlo : 185510738 ≤ n) (hhi : n ≤ 185674065) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 185674065 [4, 6, 22, 0, 4, 8, 6, 52, 10, 4, 28, 24, 14, 4, 10, 20, 54, 4, 8, 4, 8, 4, 0, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_185674066 {n : ℕ} (hlo : 185674066 ≤ n) (hhi : n ≤ 185837427) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 185837427 [32, 6, 10, 38, 14, 2, 26, 8, 6, 40, 34, 20, 52, 22, 18, 0, 4, 6, 36, 8, 10, 0, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_185837428 {n : ℕ} (hlo : 185837428 ≤ n) (hhi : n ≤ 186000879) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 186000879 [44, 36, 2, 8, 2, 20, 16, 8, 4, 28, 12, 22, 20, 0, 2, 32, 6, 6, 18, 4, 26, 36, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_186000880 {n : ℕ} (hlo : 186000880 ≤ n) (hhi : n ≤ 186164292) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 186164292 [20, 2, 78, 28, 30, 10, 8, 68, 6, 14, 30, 46, 44, 10, 18, 6, 34, 26, 12, 4, 24, 38, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_186164293 {n : ℕ} (hlo : 186164293 ≤ n) (hhi : n ≤ 186327819) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 186327819 [32, 30, 2, 10, 68, 6, 82, 26, 0, 16, 32, 24, 28, 34, 14, 0, 14, 4, 2, 10, 32, 12, 16, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_186327820 {n : ℕ} (hlo : 186327820 ≤ n) (hhi : n ≤ 186491532) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 186491532 [0, 10, 2, 32, 0, 16, 50, 22, 4, 16, 14, 18, 8, 0, 2, 14, 4, 26, 16, 0, 12, 6, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_186491533 {n : ℕ} (hlo : 186491533 ≤ n) (hhi : n ≤ 186655245) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 186655245 [6, 10, 72, 4, 8, 26, 38, 10, 16, 32, 10, 40, 28, 16, 4, 12, 14, 16, 2, 0, 0, 46, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_186655246 {n : ℕ} (hlo : 186655246 ≤ n) (hhi : n ≤ 186819045) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 186819045 [42, 34, 14, 24, 26, 10, 2, 16, 22, 4, 38, 6, 4, 52, 8, 8, 0, 0, 6, 10, 38, 6, 0, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_186819046 {n : ℕ} (hlo : 186819046 ≤ n) (hhi : n ≤ 186982894) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 186982894 [14, 24, 22, 0, 32, 20, 32, 16, 4, 6, 2, 18, 10, 86, 10, 36, 24, 12, 12, 0, 38, 4, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_186982895 {n : ℕ} (hlo : 186982895 ≤ n) (hhi : n ≤ 187146879) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 187146879 [16, 50, 2, 30, 2, 16, 2, 22, 34, 8, 12, 32, 0, 16, 4, 0, 10, 2, 0, 12, 10, 12, 20, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_187146880 {n : ℕ} (hlo : 187146880 ≤ n) (hhi : n ≤ 187310907) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 187310907 [12, 8, 4, 8, 36, 34, 12, 40, 48, 2, 16, 0, 4, 4, 2, 8, 36, 0, 0, 28, 18, 2, 30, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_187310908 {n : ℕ} (hlo : 187310908 ≤ n) (hhi : n ≤ 187475050) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 187475050 [2, 54, 2, 32, 8, 4, 30, 22, 6, 4, 26, 4, 0, 2, 18, 4, 8, 4, 12, 2, 28, 2, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_187475051 {n : ℕ} (hlo : 187475051 ≤ n) (hhi : n ≤ 187639218) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 187639218 [2, 40, 8, 24, 16, 0, 2, 18, 14, 0, 8, 12, 16, 40, 10, 70, 0, 6, 8, 6, 22, 0, 8, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_187639219 {n : ℕ} (hlo : 187639219 ≤ n) (hhi : n ≤ 187803529) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 187803529 [0, 20, 4, 6, 8, 10, 0, 0, 10, 2, 6, 2, 22, 4, 10, 12, 8, 30, 16, 14, 10, 18, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_187803530 {n : ℕ} (hlo : 187803530 ≤ n) (hhi : n ≤ 187967862) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 187967862 [28, 26, 0, 10, 12, 20, 22, 16, 4, 28, 2, 4, 48, 8, 10, 2, 6, 4, 0, 18, 8, 6, 10, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_187967863 {n : ℕ} (hlo : 187967863 ≤ n) (hhi : n ≤ 188132160) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 188132160 [38, 32, 56, 32, 26, 24, 2, 0, 4, 14, 4, 6, 26, 12, 46, 24, 36, 16, 14, 30, 36, 52, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_188132161 {n : ℕ} (hlo : 188132161 ≤ n) (hhi : n ≤ 188296623) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 188296623 [12, 50, 14, 20, 34, 2, 0, 4, 30, 4, 8, 4, 48, 8, 0, 30, 6, 10, 6, 6, 8, 16, 14, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_188296624 {n : ℕ} (hlo : 188296624 ≤ n) (hhi : n ≤ 188461174) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 188461174 [0, 22, 6, 2, 26, 52, 12, 0, 20, 6, 10, 56, 6, 2, 16, 8, 18, 0, 6, 24, 18, 6, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_188461175 {n : ℕ} (hlo : 188461175 ≤ n) (hhi : n ≤ 188625747) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 188625747 [2, 38, 2, 4, 44, 0, 40, 28, 26, 18, 2, 12, 32, 12, 34, 18, 24, 12, 6, 22, 36, 8, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_188625748 {n : ℕ} (hlo : 188625748 ≤ n) (hhi : n ≤ 188790390) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 188790390 [14, 38, 44, 24, 10, 12, 28, 8, 0, 8, 46, 0, 80, 4, 10, 12, 0, 56, 10, 12, 6, 2, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_188790391 {n : ℕ} (hlo : 188790391 ≤ n) (hhi : n ≤ 188955160) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 188955160 [24, 50, 14, 8, 14, 2, 8, 0, 38, 0, 10, 8, 22, 6, 4, 0, 10, 14, 10, 56, 0, 18, 6, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_188955161 {n : ℕ} (hlo : 188955161 ≤ n) (hhi : n ≤ 189119946) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 189119946 [20, 26, 38, 38, 14, 4, 6, 42, 2, 0, 16, 50, 22, 22, 28, 20, 16, 32, 10, 2, 0, 4, 2, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_189119947 {n : ℕ} (hlo : 189119947 ≤ n) (hhi : n ≤ 189284805) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 189284805 [0, 4, 30, 14, 44, 10, 6, 4, 0, 52, 8, 6, 22, 8, 10, 8, 84, 36, 12, 30, 18, 16, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_189284806 {n : ℕ} (hlo : 189284806 ≤ n) (hhi : n ≤ 189449722) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 189449722 [8, 12, 28, 24, 16, 6, 88, 4, 20, 0, 4, 10, 22, 4, 52, 12, 16, 20, 16, 6, 26, 30, 36, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_189449723 {n : ℕ} (hlo : 189449723 ≤ n) (hhi : n ≤ 189614806) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 189614806 [14, 76, 0, 16, 12, 20, 10, 32, 6, 2, 6, 14, 12, 10, 2, 0, 0, 20, 4, 0, 8, 4, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_189614807 {n : ℕ} (hlo : 189614807 ≤ n) (hhi : n ≤ 189779947) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 189779947 [16, 30, 8, 28, 18, 16, 2, 4, 10, 2, 6, 4, 8, 52, 30, 16, 8, 0, 0, 18, 24, 0, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_189779948 {n : ℕ} (hlo : 189779948 ≤ n) (hhi : n ≤ 189945141) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 189945141 [2, 10, 2, 12, 98, 4, 6, 48, 20, 4, 6, 2, 28, 10, 0, 6, 6, 18, 10, 20, 6, 16, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_189945142 {n : ℕ} (hlo : 189945142 ≤ n) (hhi : n ≤ 190110345) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 190110345 [0, 40, 12, 46, 24, 32, 4, 26, 16, 6, 8, 0, 50, 22, 30, 34, 0, 30, 6, 6, 18, 14, 16, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_190110346 {n : ℕ} (hlo : 190110346 ≤ n) (hhi : n ≤ 190275702) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 190275702 [12, 2, 10, 6, 4, 8, 0, 4, 12, 38, 22, 30, 4, 2, 64, 20, 10, 0, 6, 0, 30, 0, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_190275703 {n : ℕ} (hlo : 190275703 ≤ n) (hhi : n ≤ 190441080) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 190441080 [2, 30, 14, 8, 32, 16, 6, 0, 2, 12, 38, 34, 18, 14, 0, 52, 14, 6, 30, 4, 32, 10, 32, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_190441081 {n : ℕ} (hlo : 190441081 ≤ n) (hhi : n ≤ 190503118) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 190503118 [8, 2, 8, 0, 70, 24, 8, 0, 28] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n hlo hhi
  by_cases h185021192 : n ≤ 185184300
  · exact covered_185021192 (by omega) h185021192
  by_cases h185184301 : n ≤ 185347438
  · exact covered_185184301 (by omega) h185184301
  by_cases h185347439 : n ≤ 185510737
  · exact covered_185347439 (by omega) h185347439
  by_cases h185510738 : n ≤ 185674065
  · exact covered_185510738 (by omega) h185510738
  by_cases h185674066 : n ≤ 185837427
  · exact covered_185674066 (by omega) h185674066
  by_cases h185837428 : n ≤ 186000879
  · exact covered_185837428 (by omega) h185837428
  by_cases h186000880 : n ≤ 186164292
  · exact covered_186000880 (by omega) h186000880
  by_cases h186164293 : n ≤ 186327819
  · exact covered_186164293 (by omega) h186164293
  by_cases h186327820 : n ≤ 186491532
  · exact covered_186327820 (by omega) h186327820
  by_cases h186491533 : n ≤ 186655245
  · exact covered_186491533 (by omega) h186491533
  by_cases h186655246 : n ≤ 186819045
  · exact covered_186655246 (by omega) h186655246
  by_cases h186819046 : n ≤ 186982894
  · exact covered_186819046 (by omega) h186819046
  by_cases h186982895 : n ≤ 187146879
  · exact covered_186982895 (by omega) h186982895
  by_cases h187146880 : n ≤ 187310907
  · exact covered_187146880 (by omega) h187146880
  by_cases h187310908 : n ≤ 187475050
  · exact covered_187310908 (by omega) h187310908
  by_cases h187475051 : n ≤ 187639218
  · exact covered_187475051 (by omega) h187475051
  by_cases h187639219 : n ≤ 187803529
  · exact covered_187639219 (by omega) h187639219
  by_cases h187803530 : n ≤ 187967862
  · exact covered_187803530 (by omega) h187803530
  by_cases h187967863 : n ≤ 188132160
  · exact covered_187967863 (by omega) h187967863
  by_cases h188132161 : n ≤ 188296623
  · exact covered_188132161 (by omega) h188132161
  by_cases h188296624 : n ≤ 188461174
  · exact covered_188296624 (by omega) h188296624
  by_cases h188461175 : n ≤ 188625747
  · exact covered_188461175 (by omega) h188461175
  by_cases h188625748 : n ≤ 188790390
  · exact covered_188625748 (by omega) h188625748
  by_cases h188790391 : n ≤ 188955160
  · exact covered_188790391 (by omega) h188790391
  by_cases h188955161 : n ≤ 189119946
  · exact covered_188955161 (by omega) h188955161
  by_cases h189119947 : n ≤ 189284805
  · exact covered_189119947 (by omega) h189119947
  by_cases h189284806 : n ≤ 189449722
  · exact covered_189284806 (by omega) h189284806
  by_cases h189449723 : n ≤ 189614806
  · exact covered_189449723 (by omega) h189449723
  by_cases h189614807 : n ≤ 189779947
  · exact covered_189614807 (by omega) h189614807
  by_cases h189779948 : n ≤ 189945141
  · exact covered_189779948 (by omega) h189779948
  by_cases h189945142 : n ≤ 190110345
  · exact covered_189945142 (by omega) h189945142
  by_cases h190110346 : n ≤ 190275702
  · exact covered_190110346 (by omega) h190110346
  by_cases h190275703 : n ≤ 190441080
  · exact covered_190275703 (by omega) h190275703
  exact covered_190441081 (by omega) hhi
