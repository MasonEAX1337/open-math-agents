import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Prime windows from 400,323,970 through 408,381,109
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_400323970 {n : ℕ} (hlo : 400323970 ≤ n) (hhi : n ≤ 400563867) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 400563867 [8, 28, 6, 0, 24, 12, 0, 14, 2, 40, 0, 28, 0, 4, 0, 6, 20, 18, 92, 54, 10, 4, 34, 100] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_400563868 {n : ℕ} (hlo : 400563868 ≤ n) (hhi : n ≤ 400803870) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 400803870 [8, 10, 2, 4, 6, 12, 2, 32, 20, 0, 44, 22, 20, 8, 8, 4, 50, 24, 10, 80, 10, 42, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_400803871 {n : ℕ} (hlo : 400803871 ≤ n) (hhi : n ≤ 401043920) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 401043920 [24, 2, 12, 30, 12, 24, 22, 4, 14, 32, 14, 60, 16, 6, 22, 4, 20, 4, 40, 16, 4, 64, 4, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_401043921 {n : ℕ} (hlo : 401043921 ≤ n) (hhi : n ≤ 401284086) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 401284086 [4, 36, 30, 24, 2, 12, 34, 4, 12, 4, 44, 12, 50, 4, 18, 24, 32, 6, 14, 4, 4, 18, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_401284087 {n : ℕ} (hlo : 401284087 ≤ n) (hhi : n ≤ 401524350) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 401524350 [12, 8, 0, 12, 16, 32, 18, 14, 6, 4, 0, 16, 44, 20, 0, 10, 18, 22, 34, 2, 24, 8, 22, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_401524351 {n : ℕ} (hlo : 401524351 ≤ n) (hhi : n ≤ 401764626) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 401764626 [18, 12, 2, 36, 30, 22, 8, 2, 2, 6, 64, 36, 34, 14, 2, 2, 16, 24, 14, 64, 40, 0, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_401764627 {n : ℕ} (hlo : 401764627 ≤ n) (hhi : n ≤ 402005030) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 402005030 [0, 2, 0, 0, 12, 22, 54, 44, 4, 14, 0, 16, 0, 58, 24, 4, 0, 10, 46, 4, 2, 0, 4, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_402005031 {n : ℕ} (hlo : 402005031 ≤ n) (hhi : n ≤ 402245465) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 402245465 [12, 40, 2, 34, 14, 18, 6, 8, 14, 18, 4, 6, 40, 14, 6, 18, 14, 16, 4, 6, 14, 22, 22, 86] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_402245466 {n : ℕ} (hlo : 402245466 ≤ n) (hhi : n ≤ 402485945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 402485945 [0, 0, 10, 48, 66, 38, 0, 8, 2, 18, 16, 6, 34, 6, 38, 34, 0, 28, 44, 22, 16, 30, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_402485946 {n : ℕ} (hlo : 402485946 ≤ n) (hhi : n ≤ 402726609) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 402726609 [0, 34, 12, 6, 24, 2, 18, 12, 2, 14, 16, 6, 14, 8, 2, 0, 20, 16, 10, 24, 14, 4, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_402726610 {n : ℕ} (hlo : 402726610 ≤ n) (hhi : n ≤ 402967259) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 402967259 [20, 12, 40, 14, 0, 12, 4, 10, 62, 78, 4, 24, 8, 14, 2, 18, 14, 10, 18, 20, 12, 20, 12, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_402967260 {n : ℕ} (hlo : 402967260 ≤ n) (hhi : n ≤ 403208009) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 403208009 [48, 10, 12, 0, 32, 6, 0, 6, 4, 14, 18, 2, 22, 24, 14, 6, 20, 0, 8, 0, 70, 50, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_403208010 {n : ℕ} (hlo : 403208010 ≤ n) (hhi : n ≤ 403448825) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 403448825 [0, 10, 2, 42, 46, 50, 18, 0, 8, 8, 10, 8, 2, 12, 44, 16, 0, 28, 20, 30, 8, 12, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_403448826 {n : ℕ} (hlo : 403448826 ≤ n) (hhi : n ≤ 403689765) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 403689765 [4, 24, 0, 20, 22, 0, 12, 14, 2, 4, 0, 34, 0, 32, 4, 10, 4, 28, 4, 8, 4, 54, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_403689766 {n : ℕ} (hlo : 403689766 ≤ n) (hhi : n ≤ 403930719) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 403930719 [12, 2, 34, 8, 18, 6, 52, 2, 40, 0, 8, 10, 2, 44, 6, 0, 2, 24, 14, 18, 2, 46, 0, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_403930720 {n : ℕ} (hlo : 403930720 ≤ n) (hhi : n ≤ 404171738) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 404171738 [6, 44, 6, 0, 10, 24, 2, 26, 32, 32, 2, 18, 32, 2, 8, 12, 38, 24, 14, 12, 14, 34, 18, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_404171739 {n : ℕ} (hlo : 404171739 ≤ n) (hhi : n ≤ 404412747) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 404412747 [16, 20, 24, 4, 24, 2, 36, 8, 14, 50, 8, 98, 38, 44, 30, 4, 16, 0, 50, 10, 18, 26, 40, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_404412748 {n : ℕ} (hlo : 404412748 ≤ n) (hhi : n ≤ 404653922) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 404653922 [18, 18, 6, 2, 6, 18, 18, 18, 10, 6, 20, 4, 6, 16, 24, 12, 40, 26, 4, 64, 0, 16, 34, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_404653923 {n : ℕ} (hlo : 404653923 ≤ n) (hhi : n ≤ 404895158) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 404895158 [22, 0, 20, 34, 8, 34, 8, 18, 62, 8, 8, 10, 60, 4, 14, 32, 6, 14, 0, 4, 10, 20, 4, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_404895159 {n : ℕ} (hlo : 404895159 ≤ n) (hhi : n ≤ 405136466) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 405136466 [4, 66, 18, 12, 6, 18, 18, 8, 20, 20, 14, 4, 6, 16, 8, 8, 48, 2, 24, 22, 44, 12, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_405136467 {n : ℕ} (hlo : 405136467 ≤ n) (hhi : n ≤ 405377877) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 405377877 [0, 0, 0, 10, 6, 60, 6, 2, 14, 2, 10, 24, 74, 10, 12, 2, 0, 38, 16, 0, 32, 6, 28, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_405377878 {n : ℕ} (hlo : 405377878 ≤ n) (hhi : n ≤ 405619289) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 405619289 [2, 30, 28, 12, 8, 6, 28, 54, 44, 14, 4, 0, 14, 20, 22, 2, 16, 28, 22, 86, 34, 0, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_405619290 {n : ℕ} (hlo : 405619290 ≤ n) (hhi : n ≤ 405860820) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 405860820 [10, 14, 18, 12, 12, 52, 26, 10, 46, 20, 8, 2, 32, 12, 46, 8, 16, 4, 2, 10, 16, 6, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_405860821 {n : ℕ} (hlo : 405860821 ≤ n) (hhi : n ≤ 406102457) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 406102457 [30, 0, 6, 2, 24, 16, 18, 8, 6, 8, 20, 26, 4, 2, 30, 4, 2, 6, 8, 18, 28, 26, 12, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_406102458 {n : ℕ} (hlo : 406102458 ≤ n) (hhi : n ≤ 406344143) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 406344143 [6, 24, 16, 32, 22, 2, 0, 10, 26, 28, 2, 18, 20, 4, 6, 26, 54, 10, 2, 4, 30, 28, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_406344144 {n : ℕ} (hlo : 406344144 ≤ n) (hhi : n ≤ 406585844) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 406585844 [0, 0, 18, 28, 14, 40, 74, 30, 12, 22, 8, 42, 16, 26, 8, 2, 8, 16, 4, 28, 18, 20, 16, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_406585845 {n : ℕ} (hlo : 406585845 ≤ n) (hhi : n ≤ 406827690) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 406827690 [6, 16, 20, 4, 20, 16, 0, 18, 38, 16, 0, 10, 8, 30, 32, 10, 4, 4, 2, 28, 24, 20, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_406827691 {n : ℕ} (hlo : 406827691 ≤ n) (hhi : n ≤ 407069595) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 407069595 [2, 22, 2, 4, 8, 6, 12, 6, 48, 14, 14, 4, 0, 46, 6, 26, 0, 20, 12, 10, 32, 60, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_407069596 {n : ℕ} (hlo : 407069596 ≤ n) (hhi : n ≤ 407311628) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 407311628 [0, 18, 0, 8, 0, 4, 18, 38, 20, 20, 8, 2, 0, 8, 2, 10, 16, 8, 4, 0, 20, 34, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_407311629 {n : ℕ} (hlo : 407311629 ≤ n) (hhi : n ≤ 407553678) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 407553678 [10, 50, 42, 30, 12, 12, 34, 8, 0, 2, 14, 8, 2, 38, 2, 26, 0, 10, 10, 22, 4, 16, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_407553679 {n : ℕ} (hlo : 407553679 ≤ n) (hhi : n ≤ 407795757) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 407795757 [6, 24, 20, 54, 30, 34, 12, 30, 16, 12, 46, 54, 20, 2, 2, 10, 8, 0, 32, 0, 14, 10, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_407795758 {n : ℕ} (hlo : 407795758 ≤ n) (hhi : n ≤ 408037845) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 408037845 [14, 100, 12, 44, 10, 8, 22, 14, 8, 8, 20, 0, 106, 12, 16, 6, 0, 8, 42, 10, 80, 24, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_408037846 {n : ℕ} (hlo : 408037846 ≤ n) (hhi : n ≤ 408280149) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 408280149 [8, 16, 20, 4, 8, 16, 20, 12, 8, 0, 2, 4, 14, 8, 20, 8, 4, 4, 16, 2, 4, 4, 76, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_408280150 {n : ℕ} (hlo : 408280150 ≤ n) (hhi : n ≤ 408381109) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 408381109 [0, 18, 6, 12, 14, 12, 42, 34, 8, 20] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n hlo hhi
  by_cases h400323970 : n ≤ 400563867
  · exact covered_400323970 (by omega) h400323970
  by_cases h400563868 : n ≤ 400803870
  · exact covered_400563868 (by omega) h400563868
  by_cases h400803871 : n ≤ 401043920
  · exact covered_400803871 (by omega) h400803871
  by_cases h401043921 : n ≤ 401284086
  · exact covered_401043921 (by omega) h401043921
  by_cases h401284087 : n ≤ 401524350
  · exact covered_401284087 (by omega) h401284087
  by_cases h401524351 : n ≤ 401764626
  · exact covered_401524351 (by omega) h401524351
  by_cases h401764627 : n ≤ 402005030
  · exact covered_401764627 (by omega) h401764627
  by_cases h402005031 : n ≤ 402245465
  · exact covered_402005031 (by omega) h402005031
  by_cases h402245466 : n ≤ 402485945
  · exact covered_402245466 (by omega) h402245466
  by_cases h402485946 : n ≤ 402726609
  · exact covered_402485946 (by omega) h402485946
  by_cases h402726610 : n ≤ 402967259
  · exact covered_402726610 (by omega) h402726610
  by_cases h402967260 : n ≤ 403208009
  · exact covered_402967260 (by omega) h402967260
  by_cases h403208010 : n ≤ 403448825
  · exact covered_403208010 (by omega) h403208010
  by_cases h403448826 : n ≤ 403689765
  · exact covered_403448826 (by omega) h403448826
  by_cases h403689766 : n ≤ 403930719
  · exact covered_403689766 (by omega) h403689766
  by_cases h403930720 : n ≤ 404171738
  · exact covered_403930720 (by omega) h403930720
  by_cases h404171739 : n ≤ 404412747
  · exact covered_404171739 (by omega) h404171739
  by_cases h404412748 : n ≤ 404653922
  · exact covered_404412748 (by omega) h404412748
  by_cases h404653923 : n ≤ 404895158
  · exact covered_404653923 (by omega) h404653923
  by_cases h404895159 : n ≤ 405136466
  · exact covered_404895159 (by omega) h404895159
  by_cases h405136467 : n ≤ 405377877
  · exact covered_405136467 (by omega) h405136467
  by_cases h405377878 : n ≤ 405619289
  · exact covered_405377878 (by omega) h405377878
  by_cases h405619290 : n ≤ 405860820
  · exact covered_405619290 (by omega) h405619290
  by_cases h405860821 : n ≤ 406102457
  · exact covered_405860821 (by omega) h405860821
  by_cases h406102458 : n ≤ 406344143
  · exact covered_406102458 (by omega) h406102458
  by_cases h406344144 : n ≤ 406585844
  · exact covered_406344144 (by omega) h406344144
  by_cases h406585845 : n ≤ 406827690
  · exact covered_406585845 (by omega) h406585845
  by_cases h406827691 : n ≤ 407069595
  · exact covered_406827691 (by omega) h406827691
  by_cases h407069596 : n ≤ 407311628
  · exact covered_407069596 (by omega) h407069596
  by_cases h407311629 : n ≤ 407553678
  · exact covered_407311629 (by omega) h407311629
  by_cases h407553679 : n ≤ 407795757
  · exact covered_407553679 (by omega) h407553679
  by_cases h407795758 : n ≤ 408037845
  · exact covered_407795758 (by omega) h407795758
  by_cases h408037846 : n ≤ 408280149
  · exact covered_408037846 (by omega) h408037846
  exact covered_408280150 (by omega) hhi
