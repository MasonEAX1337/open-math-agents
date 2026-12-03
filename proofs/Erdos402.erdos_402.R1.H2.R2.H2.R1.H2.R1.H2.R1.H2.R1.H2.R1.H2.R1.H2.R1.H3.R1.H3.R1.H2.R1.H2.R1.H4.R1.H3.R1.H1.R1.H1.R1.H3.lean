import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-!
# Prime windows from 615,721,343 through 625,705,137
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_615721343 {n : ℕ} (hlo : 615721343 ≤ n) (hhi : n ≤ 616018945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 616018945 [2, 0, 12, 6, 18, 26, 18, 18, 22, 28, 0, 38, 28, 6, 56, 2, 14, 4, 40, 18, 32, 28, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_616018946 {n : ℕ} (hlo : 616018946 ≤ n) (hhi : n ≤ 616316596) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 616316596 [8, 8, 28, 6, 50, 52, 8, 46, 0, 2, 10, 8, 24, 14, 8, 32, 14, 4, 22, 46, 12, 28, 4, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_616316597 {n : ℕ} (hlo : 616316597 ≤ n) (hhi : n ≤ 616614362) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 616614362 [16, 6, 6, 0, 0, 6, 0, 12, 12, 2, 6, 40, 60, 2, 8, 94, 20, 32, 12, 8, 6, 10, 8, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_616614363 {n : ℕ} (hlo : 616614363 ≤ n) (hhi : n ≤ 616912177) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 616912177 [4, 8, 0, 22, 24, 6, 8, 64, 18, 22, 36, 10, 20, 6, 32, 22, 50, 4, 16, 26, 6, 8, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_616912178 {n : ℕ} (hlo : 616912178 ≤ n) (hhi : n ≤ 617210135) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 617210135 [2, 6, 0, 24, 2, 12, 6, 4, 0, 10, 12, 20, 4, 20, 2, 36, 32, 4, 36, 14, 4, 22, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_617210136 {n : ℕ} (hlo : 617210136 ≤ n) (hhi : n ≤ 617508119) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 617508119 [34, 12, 6, 0, 6, 56, 42, 0, 0, 44, 6, 28, 0, 2, 44, 2, 14, 4, 0, 10, 4, 8, 4, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_617508120 {n : ℕ} (hlo : 617508120 ≤ n) (hhi : n ≤ 617806094) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 617806094 [0, 22, 0, 2, 4, 8, 42, 16, 20, 56, 32, 32, 0, 2, 52, 14, 62, 46, 52, 2, 0, 32, 48, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_617806095 {n : ℕ} (hlo : 617806095 ≤ n) (hhi : n ≤ 618104191) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 618104191 [12, 12, 4, 14, 0, 10, 36, 54, 18, 4, 12, 34, 30, 20, 14, 22, 14, 58, 46, 2, 12, 2, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_618104192 {n : ℕ} (hlo : 618104192 ≤ n) (hhi : n ≤ 618402413) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 618402413 [10, 0, 10, 8, 42, 54, 4, 12, 8, 30, 8, 8, 4, 18, 22, 0, 44, 16, 0, 10, 14, 4, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_618402414 {n : ℕ} (hlo : 618402414 ≤ n) (hhi : n ≤ 618700610) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 618700610 [46, 0, 2, 48, 0, 4, 0, 26, 18, 6, 8, 8, 10, 0, 22, 6, 38, 72, 40, 70, 52, 16, 2, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_618700611 {n : ℕ} (hlo : 618700611 ≤ n) (hhi : n ≤ 618998911) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 618998911 [10, 20, 6, 40, 12, 12, 54, 6, 12, 68, 8, 14, 26, 20, 2, 28, 14, 28, 26, 16, 12, 20, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_618998912 {n : ℕ} (hlo : 618998912 ≤ n) (hhi : n ≤ 619297339) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 619297339 [14, 8, 12, 24, 12, 16, 32, 6, 34, 28, 20, 2, 0, 32, 40, 0, 4, 16, 2, 6, 26, 4, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_619297340 {n : ℕ} (hlo : 619297340 ≤ n) (hhi : n ≤ 619595747) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 619595747 [8, 26, 48, 10, 6, 44, 4, 2, 4, 14, 10, 0, 26, 34, 48, 8, 14, 36, 26, 64, 72, 10, 22, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_619595748 {n : ℕ} (hlo : 619595748 ≤ n) (hhi : n ≤ 619894270) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 619894270 [4, 62, 0, 4, 20, 16, 54, 2, 6, 8, 32, 8, 18, 4, 12, 50, 26, 30, 16, 16, 50, 6, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_619894271 {n : ℕ} (hlo : 619894271 ≤ n) (hhi : n ≤ 620192921) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 620192921 [8, 32, 4, 18, 0, 2, 4, 2, 12, 2, 2, 38, 44, 30, 4, 20, 14, 8, 12, 10, 34, 10, 28, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_620192922 {n : ℕ} (hlo : 620192922 ≤ n) (hhi : n ≤ 620491634) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 620491634 [12, 0, 16, 2, 36, 4, 2, 6, 4, 46, 2, 2, 50, 26, 0, 2, 14, 12, 22, 20, 4, 12, 64, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_620491635 {n : ℕ} (hlo : 620491635 ≤ n) (hhi : n ≤ 620790319) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 620790319 [0, 48, 16, 8, 18, 0, 42, 4, 12, 44, 28, 50, 18, 10, 18, 8, 10, 22, 14, 16, 16, 124, 6, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_620790320 {n : ℕ} (hlo : 620790320 ≤ n) (hhi : n ≤ 621089111) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 621089111 [20, 0, 14, 18, 16, 0, 36, 2, 24, 30, 2, 40, 38, 2, 0, 4, 54, 18, 52, 2, 36, 2, 52, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_621089112 {n : ℕ} (hlo : 621089112 ≤ n) (hhi : n ≤ 621388010) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 621388010 [10, 48, 2, 16, 20, 6, 34, 14, 22, 8, 20, 14, 46, 8, 6, 14, 14, 10, 18, 14, 48, 8, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_621388011 {n : ℕ} (hlo : 621388011 ≤ n) (hhi : n ≤ 621687035) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 621687035 [10, 0, 2, 12, 0, 106, 2, 30, 22, 32, 2, 16, 6, 8, 14, 20, 4, 8, 4, 0, 2, 0, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_621687036 {n : ℕ} (hlo : 621687036 ≤ n) (hhi : n ≤ 621986149) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 621986149 [10, 0, 32, 28, 2, 6, 28, 0, 20, 14, 6, 26, 22, 8, 2, 8, 12, 6, 20, 4, 10, 10, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_621986150 {n : ℕ} (hlo : 621986150 ≤ n) (hhi : n ≤ 622285342) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 622285342 [8, 2, 0, 6, 18, 12, 6, 24, 10, 2, 14, 4, 14, 2, 30, 10, 2, 8, 16, 0, 10, 50, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_622285343 {n : ℕ} (hlo : 622285343 ≤ n) (hhi : n ≤ 622584515) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 622584515 [26, 6, 12, 14, 40, 0, 38, 36, 28, 2, 4, 42, 28, 2, 12, 2, 4, 14, 66, 2, 16, 16, 40, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_622584516 {n : ℕ} (hlo : 622584516 ≤ n) (hhi : n ≤ 622883803) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 622883803 [0, 4, 6, 6, 18, 8, 4, 0, 0, 2, 8, 2, 32, 4, 14, 50, 56, 62, 12, 14, 10, 10, 6, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_622883804 {n : ℕ} (hlo : 622883804 ≤ n) (hhi : n ≤ 623183135) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 623183135 [4, 0, 22, 2, 0, 12, 30, 64, 6, 16, 2, 24, 2, 2, 70, 12, 4, 46, 14, 4, 36, 20, 22, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_623183136 {n : ℕ} (hlo : 623183136 ≤ n) (hhi : n ≤ 623482556) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 623482556 [64, 0, 6, 0, 18, 2, 10, 6, 24, 34, 0, 10, 0, 26, 44, 28, 8, 52, 4, 4, 16, 4, 4, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_623482557 {n : ℕ} (hlo : 623482557 ≤ n) (hhi : n ≤ 623781989) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 623781989 [6, 0, 12, 10, 20, 24, 42, 4, 14, 2, 6, 94, 14, 60, 34, 18, 10, 16, 20, 6, 22, 46, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_623781990 {n : ℕ} (hlo : 623781990 ≤ n) (hhi : n ≤ 624081529) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 624081529 [28, 8, 10, 0, 48, 12, 18, 12, 8, 18, 2, 2, 8, 16, 6, 4, 44, 44, 76, 6, 2, 42, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_624081530 {n : ℕ} (hlo : 624081530 ≤ n) (hhi : n ≤ 624381152) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 624381152 [8, 8, 40, 14, 12, 30, 0, 34, 2, 12, 52, 20, 6, 22, 8, 6, 8, 4, 10, 36, 22, 26, 18, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_624381153 {n : ℕ} (hlo : 624381153 ≤ n) (hhi : n ≤ 624680815) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 624680815 [72, 52, 0, 20, 4, 14, 4, 8, 0, 0, 28, 20, 12, 10, 12, 44, 34, 44, 0, 4, 22, 16, 2, 60] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_624680816 {n : ℕ} (hlo : 624680816 ≤ n) (hhi : n ≤ 624980510) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 624980510 [2, 56, 36, 6, 28, 2, 0, 60, 0, 24, 38, 28, 12, 14, 10, 30, 14, 22, 48, 26, 0, 34, 34, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_624980511 {n : ℕ} (hlo : 624980511 ≤ n) (hhi : n ≤ 625280281) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 625280281 [0, 4, 30, 2, 30, 48, 76, 12, 2, 8, 0, 14, 40, 12, 10, 0, 70, 10, 122, 0, 16, 22, 16, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_625280282 {n : ℕ} (hlo : 625280282 ≤ n) (hhi : n ≤ 625580131) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 625580131 [74, 60, 24, 2, 6, 24, 40, 0, 14, 20, 0, 4, 66, 14, 26, 20, 32, 6, 10, 28, 26, 24, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_625580132 {n : ℕ} (hlo : 625580132 ≤ n) (hhi : n ≤ 625705137) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 625705137 [14, 0, 0, 8, 4, 14, 36, 36, 16, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro n hlo hhi
  by_cases h615721343 : n ≤ 616018945
  · exact covered_615721343 (by omega) h615721343
  by_cases h616018946 : n ≤ 616316596
  · exact covered_616018946 (by omega) h616018946
  by_cases h616316597 : n ≤ 616614362
  · exact covered_616316597 (by omega) h616316597
  by_cases h616614363 : n ≤ 616912177
  · exact covered_616614363 (by omega) h616614363
  by_cases h616912178 : n ≤ 617210135
  · exact covered_616912178 (by omega) h616912178
  by_cases h617210136 : n ≤ 617508119
  · exact covered_617210136 (by omega) h617210136
  by_cases h617508120 : n ≤ 617806094
  · exact covered_617508120 (by omega) h617508120
  by_cases h617806095 : n ≤ 618104191
  · exact covered_617806095 (by omega) h617806095
  by_cases h618104192 : n ≤ 618402413
  · exact covered_618104192 (by omega) h618104192
  by_cases h618402414 : n ≤ 618700610
  · exact covered_618402414 (by omega) h618402414
  by_cases h618700611 : n ≤ 618998911
  · exact covered_618700611 (by omega) h618700611
  by_cases h618998912 : n ≤ 619297339
  · exact covered_618998912 (by omega) h618998912
  by_cases h619297340 : n ≤ 619595747
  · exact covered_619297340 (by omega) h619297340
  by_cases h619595748 : n ≤ 619894270
  · exact covered_619595748 (by omega) h619595748
  by_cases h619894271 : n ≤ 620192921
  · exact covered_619894271 (by omega) h619894271
  by_cases h620192922 : n ≤ 620491634
  · exact covered_620192922 (by omega) h620192922
  by_cases h620491635 : n ≤ 620790319
  · exact covered_620491635 (by omega) h620491635
  by_cases h620790320 : n ≤ 621089111
  · exact covered_620790320 (by omega) h620790320
  by_cases h621089112 : n ≤ 621388010
  · exact covered_621089112 (by omega) h621089112
  by_cases h621388011 : n ≤ 621687035
  · exact covered_621388011 (by omega) h621388011
  by_cases h621687036 : n ≤ 621986149
  · exact covered_621687036 (by omega) h621687036
  by_cases h621986150 : n ≤ 622285342
  · exact covered_621986150 (by omega) h621986150
  by_cases h622285343 : n ≤ 622584515
  · exact covered_622285343 (by omega) h622285343
  by_cases h622584516 : n ≤ 622883803
  · exact covered_622584516 (by omega) h622584516
  by_cases h622883804 : n ≤ 623183135
  · exact covered_622883804 (by omega) h622883804
  by_cases h623183136 : n ≤ 623482556
  · exact covered_623183136 (by omega) h623183136
  by_cases h623482557 : n ≤ 623781989
  · exact covered_623482557 (by omega) h623482557
  by_cases h623781990 : n ≤ 624081529
  · exact covered_623781990 (by omega) h623781990
  by_cases h624081530 : n ≤ 624381152
  · exact covered_624081530 (by omega) h624081530
  by_cases h624381153 : n ≤ 624680815
  · exact covered_624381153 (by omega) h624381153
  by_cases h624680816 : n ≤ 624980510
  · exact covered_624680816 (by omega) h624680816
  by_cases h624980511 : n ≤ 625280281
  · exact covered_624980511 (by omega) h624980511
  by_cases h625280282 : n ≤ 625580131
  · exact covered_625280282 (by omega) h625280282
  exact covered_625580132 (by omega) hhi
