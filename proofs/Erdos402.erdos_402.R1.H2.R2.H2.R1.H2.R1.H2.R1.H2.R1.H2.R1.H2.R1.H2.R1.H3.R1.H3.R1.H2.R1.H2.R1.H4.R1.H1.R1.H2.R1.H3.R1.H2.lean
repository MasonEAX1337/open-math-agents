import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1

/-!
# Prime windows from 190,503,119 through 196,065,125
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_190503119 {n : ℕ} (hlo : 190503119 ≤ n) (hhi : n ≤ 190668641) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 190668641 [4, 10, 8, 18, 34, 2, 24, 0, 12, 30, 12, 20, 28, 12, 16, 2, 8, 14, 0, 10, 6, 2, 40, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_190668642 {n : ℕ} (hlo : 190668642 ≤ n) (hhi : n ≤ 190834222) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 190834222 [22, 4, 16, 0, 4, 8, 14, 22, 42, 8, 0, 24, 12, 4, 4, 20, 36, 8, 2, 10, 20, 8, 56, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_190834223 {n : ℕ} (hlo : 190834223 ≤ n) (hhi : n ≤ 190999871) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 190999871 [38, 4, 4, 0, 4, 4, 12, 4, 2, 4, 8, 6, 10, 2, 0, 10, 24, 52, 8, 26, 44, 56, 8, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_190999872 {n : ℕ} (hlo : 190999872 ≤ n) (hhi : n ≤ 191165533) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 191165533 [10, 4, 4, 52, 60, 2, 6, 14, 6, 24, 54, 4, 12, 12, 38, 4, 0, 14, 16, 26, 72, 16, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_191165534 {n : ℕ} (hlo : 191165534 ≤ n) (hhi : n ≤ 191331323) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 191331323 [28, 10, 22, 10, 26, 0, 4, 24, 0, 12, 20, 10, 14, 30, 20, 24, 20, 10, 2, 14, 12, 14, 28, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_191331324 {n : ℕ} (hlo : 191331324 ≤ n) (hhi : n ≤ 191497214) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 191497214 [30, 2, 6, 2, 4, 16, 24, 12, 2, 0, 48, 4, 6, 0, 16, 0, 20, 4, 2, 6, 56, 20, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_191497215 {n : ℕ} (hlo : 191497215 ≤ n) (hhi : n ≤ 191663119) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 191663119 [40, 18, 14, 34, 4, 12, 0, 4, 18, 30, 8, 28, 0, 18, 8, 2, 26, 74, 6, 26, 8, 16, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_191663120 {n : ℕ} (hlo : 191663120 ≤ n) (hhi : n ≤ 191829071) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 191829071 [26, 0, 14, 10, 54, 4, 40, 4, 12, 2, 4, 44, 22, 14, 0, 12, 46, 12, 40, 32, 18, 2, 8, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_191829072 {n : ℕ} (hlo : 191829072 ≤ n) (hhi : n ≤ 191995207) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 191995207 [6, 2, 6, 2, 22, 4, 0, 0, 10, 8, 28, 0, 2, 4, 6, 16, 2, 18, 22, 2, 2, 6, 10, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_191995208 {n : ℕ} (hlo : 191995208 ≤ n) (hhi : n ≤ 192161348) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 192161348 [14, 10, 16, 10, 46, 0, 26, 42, 0, 8, 24, 30, 28, 12, 8, 18, 2, 32, 2, 4, 6, 10, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_192161349 {n : ℕ} (hlo : 192161349 ≤ n) (hhi : n ≤ 192327548) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 192327548 [4, 4, 40, 0, 88, 4, 10, 24, 30, 6, 22, 30, 6, 6, 2, 18, 20, 40, 0, 2, 2, 26, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_192327549 {n : ℕ} (hlo : 192327549 ≤ n) (hhi : n ≤ 192493808) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 192493808 [76, 4, 28, 18, 10, 38, 0, 28, 18, 14, 18, 6, 12, 0, 16, 14, 10, 6, 14, 14, 10, 24, 26, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_192493809 {n : ℕ} (hlo : 192493809 ≤ n) (hhi : n ≤ 192660169) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 192660169 [10, 0, 46, 26, 22, 10, 22, 12, 0, 6, 24, 26, 10, 6, 38, 8, 2, 12, 20, 20, 8, 8, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_192660170 {n : ℕ} (hlo : 192660170 ≤ n) (hhi : n ≤ 192826540) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 192826540 [50, 0, 10, 2, 72, 34, 14, 50, 28, 14, 0, 16, 14, 42, 10, 44, 14, 8, 38, 4, 6, 4, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_192826541 {n : ℕ} (hlo : 192826541 ≤ n) (hhi : n ≤ 192993052) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 192993052 [10, 22, 32, 0, 20, 4, 24, 24, 34, 8, 10, 18, 0, 12, 2, 20, 20, 6, 8, 46, 0, 10, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_192993053 {n : ℕ} (hlo : 192993053 ≤ n) (hhi : n ≤ 193159621) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 193159621 [28, 4, 14, 58, 0, 2, 24, 12, 36, 6, 6, 42, 12, 0, 6, 2, 20, 0, 26, 8, 22, 48, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_193159622 {n : ℕ} (hlo : 193159622 ≤ n) (hhi : n ≤ 193326277) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 193326277 [10, 26, 28, 0, 8, 12, 28, 6, 0, 18, 12, 64, 0, 6, 0, 22, 14, 26, 8, 2, 26, 0, 32, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_193326278 {n : ℕ} (hlo : 193326278 ≤ n) (hhi : n ≤ 193492936) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 193492936 [26, 16, 6, 14, 46, 16, 18, 0, 52, 8, 22, 26, 18, 112, 24, 4, 24, 4, 0, 2, 28, 12, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_193492937 {n : ℕ} (hlo : 193492937 ≤ n) (hhi : n ≤ 193659704) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 193659704 [2, 6, 8, 10, 12, 46, 4, 64, 30, 14, 42, 28, 12, 2, 0, 12, 14, 8, 14, 16, 8, 26, 6, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_193659705 {n : ℕ} (hlo : 193659705 ≤ n) (hhi : n ≤ 193826632) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 193826632 [12, 4, 32, 6, 14, 10, 6, 6, 16, 14, 6, 4, 6, 12, 0, 2, 2, 14, 20, 2, 28, 14, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_193826633 {n : ℕ} (hlo : 193826633 ≤ n) (hhi : n ≤ 193993511) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 193993511 [44, 16, 10, 60, 44, 42, 16, 6, 42, 6, 10, 6, 42, 8, 4, 8, 16, 48, 2, 8, 4, 30, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_193993512 {n : ℕ} (hlo : 193993512 ≤ n) (hhi : n ≤ 194160461) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 194160461 [10, 40, 22, 24, 8, 48, 74, 12, 18, 26, 6, 18, 10, 0, 0, 40, 18, 4, 0, 34, 2, 2, 18, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_194160462 {n : ℕ} (hlo : 194160462 ≤ n) (hhi : n ≤ 194327581) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 194327581 [52, 4, 22, 4, 46, 16, 18, 6, 4, 0, 30, 0, 6, 6, 8, 0, 2, 16, 14, 2, 0, 4, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_194327582 {n : ℕ} (hlo : 194327582 ≤ n) (hhi : n ≤ 194494694) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 194494694 [20, 4, 0, 2, 4, 36, 8, 26, 6, 22, 0, 110, 0, 46, 14, 26, 8, 12, 14, 28, 6, 40, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_194494695 {n : ℕ} (hlo : 194494695 ≤ n) (hhi : n ≤ 194661826) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 194661826 [10, 46, 28, 16, 60, 22, 26, 8, 12, 10, 6, 2, 30, 0, 0, 2, 36, 76, 12, 52, 6, 68, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_194661827 {n : ℕ} (hlo : 194661827 ≤ n) (hhi : n ≤ 194829088) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 194829088 [2, 16, 30, 20, 58, 16, 4, 0, 2, 28, 8, 24, 52, 6, 2, 32, 18, 8, 22, 24, 40, 6, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_194829089 {n : ℕ} (hlo : 194829089 ≤ n) (hhi : n ≤ 194996422) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 194996422 [8, 12, 20, 16, 12, 20, 6, 24, 10, 12, 2, 16, 12, 42, 38, 14, 18, 14, 4, 20, 48, 16, 38, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_194996423 {n : ℕ} (hlo : 194996423 ≤ n) (hhi : n ≤ 195163819) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 195163819 [26, 6, 46, 14, 6, 4, 10, 0, 4, 6, 72, 18, 24, 30, 0, 10, 30, 22, 24, 20, 2, 58, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_195163820 {n : ℕ} (hlo : 195163820 ≤ n) (hhi : n ≤ 195331375) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 195331375 [28, 14, 0, 4, 2, 12, 14, 8, 0, 0, 6, 4, 32, 48, 4, 2, 38, 14, 26, 4, 0, 8, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_195331376 {n : ℕ} (hlo : 195331376 ≤ n) (hhi : n ≤ 195498965) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 195498965 [2, 4, 12, 40, 16, 10, 8, 0, 18, 6, 12, 2, 16, 6, 6, 14, 4, 78, 40, 12, 16, 2, 8, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_195498966 {n : ℕ} (hlo : 195498966 ≤ n) (hhi : n ≤ 195666598) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 195666598 [10, 16, 22, 24, 8, 0, 4, 28, 12, 72, 26, 4, 6, 8, 12, 30, 40, 2, 14, 36, 4, 14, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_195666599 {n : ℕ} (hlo : 195666599 ≤ n) (hhi : n ≤ 195834379) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 195834379 [4, 2, 30, 8, 12, 28, 4, 0, 10, 6, 8, 24, 16, 6, 6, 2, 8, 8, 8, 4, 32, 8, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_195834380 {n : ℕ} (hlo : 195834380 ≤ n) (hhi : n ≤ 196002215) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 196002215 [2, 4, 12, 8, 4, 16, 18, 12, 16, 30, 2, 10, 8, 0, 4, 32, 2, 8, 8, 26, 8, 38, 2, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_196002216 {n : ℕ} (hlo : 196002216 ≤ n) (hhi : n ≤ 196065125) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 196065125 [58, 36, 4, 26, 4, 10, 18, 4, 44] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro n hlo hhi
  by_cases h190503119 : n ≤ 190668641
  · exact covered_190503119 (by omega) h190503119
  by_cases h190668642 : n ≤ 190834222
  · exact covered_190668642 (by omega) h190668642
  by_cases h190834223 : n ≤ 190999871
  · exact covered_190834223 (by omega) h190834223
  by_cases h190999872 : n ≤ 191165533
  · exact covered_190999872 (by omega) h190999872
  by_cases h191165534 : n ≤ 191331323
  · exact covered_191165534 (by omega) h191165534
  by_cases h191331324 : n ≤ 191497214
  · exact covered_191331324 (by omega) h191331324
  by_cases h191497215 : n ≤ 191663119
  · exact covered_191497215 (by omega) h191497215
  by_cases h191663120 : n ≤ 191829071
  · exact covered_191663120 (by omega) h191663120
  by_cases h191829072 : n ≤ 191995207
  · exact covered_191829072 (by omega) h191829072
  by_cases h191995208 : n ≤ 192161348
  · exact covered_191995208 (by omega) h191995208
  by_cases h192161349 : n ≤ 192327548
  · exact covered_192161349 (by omega) h192161349
  by_cases h192327549 : n ≤ 192493808
  · exact covered_192327549 (by omega) h192327549
  by_cases h192493809 : n ≤ 192660169
  · exact covered_192493809 (by omega) h192493809
  by_cases h192660170 : n ≤ 192826540
  · exact covered_192660170 (by omega) h192660170
  by_cases h192826541 : n ≤ 192993052
  · exact covered_192826541 (by omega) h192826541
  by_cases h192993053 : n ≤ 193159621
  · exact covered_192993053 (by omega) h192993053
  by_cases h193159622 : n ≤ 193326277
  · exact covered_193159622 (by omega) h193159622
  by_cases h193326278 : n ≤ 193492936
  · exact covered_193326278 (by omega) h193326278
  by_cases h193492937 : n ≤ 193659704
  · exact covered_193492937 (by omega) h193492937
  by_cases h193659705 : n ≤ 193826632
  · exact covered_193659705 (by omega) h193659705
  by_cases h193826633 : n ≤ 193993511
  · exact covered_193826633 (by omega) h193826633
  by_cases h193993512 : n ≤ 194160461
  · exact covered_193993512 (by omega) h193993512
  by_cases h194160462 : n ≤ 194327581
  · exact covered_194160462 (by omega) h194160462
  by_cases h194327582 : n ≤ 194494694
  · exact covered_194327582 (by omega) h194327582
  by_cases h194494695 : n ≤ 194661826
  · exact covered_194494695 (by omega) h194494695
  by_cases h194661827 : n ≤ 194829088
  · exact covered_194661827 (by omega) h194661827
  by_cases h194829089 : n ≤ 194996422
  · exact covered_194829089 (by omega) h194829089
  by_cases h194996423 : n ≤ 195163819
  · exact covered_194996423 (by omega) h194996423
  by_cases h195163820 : n ≤ 195331375
  · exact covered_195163820 (by omega) h195163820
  by_cases h195331376 : n ≤ 195498965
  · exact covered_195331376 (by omega) h195331376
  by_cases h195498966 : n ≤ 195666598
  · exact covered_195498966 (by omega) h195498966
  by_cases h195666599 : n ≤ 195834379
  · exact covered_195666599 (by omega) h195666599
  by_cases h195834380 : n ≤ 196002215
  · exact covered_195834380 (by omega) h195834380
  exact covered_196002216 (by omega) hhi
