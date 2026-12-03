import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-!
# Prime windows from 317,050,308 through 324,215,409
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_317050308 {n : ℕ} (hlo : 317050308 ≤ n) (hhi : n ≤ 317263847) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 317263847 [6, 18, 4, 38, 0, 48, 0, 10, 56, 20, 2, 2, 20, 4, 6, 16, 20, 18, 20, 22, 12, 2, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_317263848 {n : ℕ} (hlo : 317263848 ≤ n) (hhi : n ≤ 317477489) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 317477489 [16, 20, 0, 4, 18, 20, 10, 8, 26, 2, 26, 8, 2, 6, 2, 4, 8, 10, 42, 14, 4, 6, 34, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_317477490 {n : ℕ} (hlo : 317477490 ≤ n) (hhi : n ≤ 317691084) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 317691084 [6, 24, 22, 36, 74, 10, 18, 2, 30, 22, 20, 30, 2, 26, 4, 26, 4, 10, 52, 10, 44, 46, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_317691085 {n : ℕ} (hlo : 317691085 ≤ n) (hhi : n ≤ 317904824) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 317904824 [20, 4, 30, 14, 42, 16, 6, 0, 28, 26, 18, 8, 26, 2, 10, 8, 58, 10, 2, 16, 10, 12, 26, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_317904825 {n : ℕ} (hlo : 317904825 ≤ n) (hhi : n ≤ 318118649) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 318118649 [60, 4, 38, 0, 16, 14, 0, 10, 14, 4, 24, 14, 4, 8, 0, 62, 6, 2, 0, 16, 28, 4, 16, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_318118650 {n : ℕ} (hlo : 318118650 ≤ n) (hhi : n ≤ 318332562) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 318332562 [0, 18, 4, 8, 12, 0, 4, 6, 2, 38, 32, 4, 36, 2, 10, 0, 90, 2, 16, 0, 4, 22, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_318332563 {n : ℕ} (hlo : 318332563 ≤ n) (hhi : n ≤ 318546465) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 318546465 [14, 66, 12, 6, 0, 28, 24, 20, 38, 36, 26, 4, 0, 2, 22, 0, 28, 18, 4, 34, 68, 16, 24, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_318546466 {n : ℕ} (hlo : 318546466 ≤ n) (hhi : n ≤ 318760529) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 318760529 [0, 0, 2, 6, 24, 28, 0, 8, 56, 2, 20, 12, 4, 2, 0, 2, 4, 6, 4, 46, 20, 6, 20, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_318760530 {n : ℕ} (hlo : 318760530 ≤ n) (hhi : n ≤ 318974655) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 318974655 [16, 38, 10, 0, 26, 0, 12, 12, 14, 8, 2, 14, 6, 4, 2, 42, 16, 10, 22, 22, 52, 0, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_318974656 {n : ℕ} (hlo : 318974656 ≤ n) (hhi : n ≤ 319188885) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 319188885 [8, 12, 4, 0, 6, 0, 14, 22, 32, 4, 12, 8, 2, 16, 12, 14, 4, 18, 14, 6, 16, 40, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_319188886 {n : ℕ} (hlo : 319188886 ≤ n) (hhi : n ≤ 319403142) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 319403142 [0, 6, 18, 2, 4, 20, 10, 18, 26, 10, 0, 10, 6, 26, 2, 28, 14, 10, 6, 10, 2, 28, 18, 98] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_319403143 {n : ℕ} (hlo : 319403143 ≤ n) (hhi : n ≤ 319617360) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 319617360 [14, 18, 12, 0, 24, 24, 46, 8, 0, 22, 30, 40, 66, 38, 52, 18, 58, 24, 38, 4, 28, 16, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_319617361 {n : ℕ} (hlo : 319617361 ≤ n) (hhi : n ≤ 319831809) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 319831809 [2, 0, 0, 22, 14, 4, 6, 6, 10, 54, 10, 0, 14, 2, 14, 16, 14, 4, 24, 26, 4, 12, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_319831810 {n : ℕ} (hlo : 319831810 ≤ n) (hhi : n ≤ 320046287) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 320046287 [6, 20, 16, 8, 0, 0, 22, 42, 2, 22, 44, 0, 40, 18, 14, 32, 0, 46, 2, 0, 8, 0, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_320046288 {n : ℕ} (hlo : 320046288 ≤ n) (hhi : n ≤ 320260854) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 320260854 [4, 12, 0, 18, 20, 22, 2, 12, 26, 12, 2, 26, 2, 44, 8, 10, 4, 10, 32, 18, 20, 16, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_320260855 {n : ℕ} (hlo : 320260855 ≤ n) (hhi : n ≤ 320475443) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 320475443 [8, 48, 6, 4, 6, 38, 4, 20, 8, 20, 30, 34, 2, 68, 2, 56, 10, 4, 2, 0, 2, 28, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_320475444 {n : ℕ} (hlo : 320475444 ≤ n) (hhi : n ≤ 320690174) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 320690174 [0, 18, 0, 10, 14, 18, 0, 12, 12, 14, 4, 38, 8, 6, 16, 20, 8, 0, 2, 22, 4, 22, 12, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_320690175 {n : ℕ} (hlo : 320690175 ≤ n) (hhi : n ≤ 320904899) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 320904899 [0, 46, 14, 10, 26, 22, 2, 16, 16, 12, 20, 10, 36, 8, 2, 2, 6, 86, 42, 2, 28, 12, 26, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_320904900 {n : ℕ} (hlo : 320904900 ≤ n) (hhi : n ≤ 321119721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 321119721 [6, 18, 10, 0, 6, 2, 66, 0, 14, 62, 24, 22, 0, 40, 20, 6, 6, 2, 18, 14, 36, 2, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_321119722 {n : ℕ} (hlo : 321119722 ≤ n) (hhi : n ≤ 321334640) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 321334640 [2, 10, 2, 22, 26, 12, 52, 14, 0, 4, 2, 0, 28, 6, 2, 8, 6, 14, 6, 64, 16, 20, 18, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_321334641 {n : ℕ} (hlo : 321334641 ≤ n) (hhi : n ≤ 321549537) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 321549537 [22, 0, 18, 6, 8, 24, 40, 36, 10, 24, 10, 6, 40, 2, 18, 52, 46, 56, 16, 48, 4, 2, 12, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_321549538 {n : ℕ} (hlo : 321549538 ≤ n) (hhi : n ≤ 321764586) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 321764586 [42, 44, 4, 0, 2, 22, 6, 14, 44, 20, 2, 6, 4, 6, 56, 2, 12, 20, 18, 8, 16, 12, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_321764587 {n : ℕ} (hlo : 321764587 ≤ n) (hhi : n ≤ 321979647) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 321979647 [30, 84, 8, 10, 0, 54, 38, 6, 12, 4, 6, 20, 10, 42, 22, 20, 34, 10, 10, 4, 2, 4, 16, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_321979648 {n : ℕ} (hlo : 321979648 ≤ n) (hhi : n ≤ 322194861) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 322194861 [2, 0, 4, 18, 2, 12, 64, 12, 4, 6, 8, 56, 28, 0, 26, 20, 0, 28, 2, 0, 8, 18, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_322194862 {n : ℕ} (hlo : 322194862 ≤ n) (hhi : n ≤ 322410132) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 322410132 [0, 6, 2, 10, 54, 24, 6, 12, 34, 0, 2, 2, 38, 10, 6, 10, 32, 0, 16, 2, 10, 18, 16, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_322410133 {n : ℕ} (hlo : 322410133 ≤ n) (hhi : n ≤ 322625450) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 322625450 [42, 18, 12, 0, 26, 18, 28, 24, 34, 8, 54, 14, 2, 8, 10, 0, 18, 22, 20, 12, 10, 16, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_322625451 {n : ℕ} (hlo : 322625451 ≤ n) (hhi : n ≤ 322840764) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 322840764 [10, 2, 78, 16, 42, 0, 14, 34, 2, 2, 26, 20, 32, 4, 66, 2, 12, 10, 20, 46, 46, 10, 40, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_322840765 {n : ℕ} (hlo : 322840765 ≤ n) (hhi : n ≤ 323056236) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 323056236 [18, 8, 6, 0, 4, 6, 6, 2, 42, 40, 26, 42, 22, 8, 0, 4, 16, 14, 24, 26, 12, 40, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_323056237 {n : ℕ} (hlo : 323056237 ≤ n) (hhi : n ≤ 323271740) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 323271740 [14, 58, 12, 8, 16, 6, 42, 2, 2, 12, 16, 12, 28, 44, 2, 48, 4, 6, 16, 32, 6, 4, 20, 60] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_323271741 {n : ℕ} (hlo : 323271741 ≤ n) (hhi : n ≤ 323487294) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 323487294 [4, 6, 72, 8, 16, 8, 28, 2, 12, 8, 34, 56, 24, 28, 14, 8, 58, 32, 4, 10, 24, 20, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_323487295 {n : ℕ} (hlo : 323487295 ≤ n) (hhi : n ≤ 323702906) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 323702906 [18, 0, 48, 60, 32, 22, 36, 6, 24, 10, 18, 8, 8, 16, 6, 28, 2, 2, 22, 10, 4, 52, 36, 68] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_323702907 {n : ℕ} (hlo : 323702907 ≤ n) (hhi : n ≤ 323918642) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 323918642 [0, 10, 50, 16, 54, 32, 16, 6, 2, 14, 54, 2, 10, 0, 4, 14, 12, 4, 0, 46, 10, 38, 18, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_323918643 {n : ℕ} (hlo : 323918643 ≤ n) (hhi : n ≤ 324134473) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 324134473 [6, 0, 0, 18, 28, 20, 4, 2, 4, 2, 26, 22, 38, 38, 0, 68, 4, 38, 24, 14, 4, 22, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_324134474 {n : ℕ} (hlo : 324134474 ≤ n) (hhi : n ≤ 324215409) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 324215409 [26, 0, 26, 54, 12, 10, 6, 32, 18] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h317050308 : n ≤ 317263847
  · exact covered_317050308 (by omega) h317050308
  by_cases h317263848 : n ≤ 317477489
  · exact covered_317263848 (by omega) h317263848
  by_cases h317477490 : n ≤ 317691084
  · exact covered_317477490 (by omega) h317477490
  by_cases h317691085 : n ≤ 317904824
  · exact covered_317691085 (by omega) h317691085
  by_cases h317904825 : n ≤ 318118649
  · exact covered_317904825 (by omega) h317904825
  by_cases h318118650 : n ≤ 318332562
  · exact covered_318118650 (by omega) h318118650
  by_cases h318332563 : n ≤ 318546465
  · exact covered_318332563 (by omega) h318332563
  by_cases h318546466 : n ≤ 318760529
  · exact covered_318546466 (by omega) h318546466
  by_cases h318760530 : n ≤ 318974655
  · exact covered_318760530 (by omega) h318760530
  by_cases h318974656 : n ≤ 319188885
  · exact covered_318974656 (by omega) h318974656
  by_cases h319188886 : n ≤ 319403142
  · exact covered_319188886 (by omega) h319188886
  by_cases h319403143 : n ≤ 319617360
  · exact covered_319403143 (by omega) h319403143
  by_cases h319617361 : n ≤ 319831809
  · exact covered_319617361 (by omega) h319617361
  by_cases h319831810 : n ≤ 320046287
  · exact covered_319831810 (by omega) h319831810
  by_cases h320046288 : n ≤ 320260854
  · exact covered_320046288 (by omega) h320046288
  by_cases h320260855 : n ≤ 320475443
  · exact covered_320260855 (by omega) h320260855
  by_cases h320475444 : n ≤ 320690174
  · exact covered_320475444 (by omega) h320475444
  by_cases h320690175 : n ≤ 320904899
  · exact covered_320690175 (by omega) h320690175
  by_cases h320904900 : n ≤ 321119721
  · exact covered_320904900 (by omega) h320904900
  by_cases h321119722 : n ≤ 321334640
  · exact covered_321119722 (by omega) h321119722
  by_cases h321334641 : n ≤ 321549537
  · exact covered_321334641 (by omega) h321334641
  by_cases h321549538 : n ≤ 321764586
  · exact covered_321549538 (by omega) h321549538
  by_cases h321764587 : n ≤ 321979647
  · exact covered_321764587 (by omega) h321764587
  by_cases h321979648 : n ≤ 322194861
  · exact covered_321979648 (by omega) h321979648
  by_cases h322194862 : n ≤ 322410132
  · exact covered_322194862 (by omega) h322194862
  by_cases h322410133 : n ≤ 322625450
  · exact covered_322410133 (by omega) h322410133
  by_cases h322625451 : n ≤ 322840764
  · exact covered_322625451 (by omega) h322625451
  by_cases h322840765 : n ≤ 323056236
  · exact covered_322840765 (by omega) h322840765
  by_cases h323056237 : n ≤ 323271740
  · exact covered_323056237 (by omega) h323056237
  by_cases h323271741 : n ≤ 323487294
  · exact covered_323271741 (by omega) h323271741
  by_cases h323487295 : n ≤ 323702906
  · exact covered_323487295 (by omega) h323487295
  by_cases h323702907 : n ≤ 323918642
  · exact covered_323702907 (by omega) h323702907
  by_cases h323918643 : n ≤ 324134473
  · exact covered_323918643 (by omega) h323918643
  exact covered_324134474 (by omega) hhi
