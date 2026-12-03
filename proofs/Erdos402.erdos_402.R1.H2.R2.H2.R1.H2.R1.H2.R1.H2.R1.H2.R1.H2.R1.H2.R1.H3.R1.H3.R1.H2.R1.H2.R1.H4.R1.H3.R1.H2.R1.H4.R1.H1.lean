import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-!
# Prime windows from 819,028,537 through 830,523,709
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_819028537 {n : ℕ} (hlo : 819028537 ≤ n) (hhi : n ≤ 819371843) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 819371843 [20, 24, 6, 10, 6, 8, 2, 22, 12, 2, 22, 14, 8, 4, 40, 8, 0, 34, 2, 0, 20, 24, 6, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_819371844 {n : ℕ} (hlo : 819371844 ≤ n) (hhi : n ≤ 819715235) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 819715235 [4, 0, 14, 6, 40, 8, 26, 40, 24, 10, 0, 2, 2, 6, 2, 30, 2, 12, 38, 0, 26, 6, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_819715236 {n : ℕ} (hlo : 819715236 ≤ n) (hhi : n ≤ 820058588) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 820058588 [54, 0, 60, 10, 6, 44, 20, 28, 36, 2, 40, 6, 2, 10, 18, 20, 6, 22, 2, 6, 38, 50, 48, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_820058589 {n : ℕ} (hlo : 820058589 ≤ n) (hhi : n ≤ 820401947) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 820401947 [46, 50, 6, 52, 42, 10, 2, 20, 0, 32, 26, 14, 106, 106, 20, 4, 12, 70, 14, 0, 14, 0, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_820401948 {n : ℕ} (hlo : 820401948 ≤ n) (hhi : n ≤ 820745474) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 820745474 [22, 50, 24, 10, 24, 14, 2, 16, 0, 10, 8, 14, 18, 16, 46, 46, 24, 4, 22, 26, 18, 12, 18, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_820745475 {n : ℕ} (hlo : 820745475 ≤ n) (hhi : n ≤ 821089127) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 821089127 [22, 6, 62, 6, 6, 20, 18, 8, 8, 4, 0, 2, 34, 40, 8, 36, 20, 12, 8, 4, 0, 6, 0, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_821089128 {n : ℕ} (hlo : 821089128 ≤ n) (hhi : n ≤ 821432796) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 821432796 [12, 0, 22, 0, 12, 14, 16, 8, 6, 10, 60, 26, 38, 18, 64, 8, 60, 26, 12, 8, 22, 0, 32, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_821432797 {n : ℕ} (hlo : 821432797 ≤ n) (hhi : n ≤ 821776550) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 821776550 [14, 42, 0, 6, 28, 4, 8, 2, 30, 20, 4, 0, 32, 0, 58, 14, 12, 20, 6, 124, 14, 8, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_821776551 {n : ℕ} (hlo : 821776551 ≤ n) (hhi : n ≤ 822120413) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 822120413 [12, 16, 2, 6, 16, 2, 8, 4, 18, 16, 44, 0, 8, 12, 2, 12, 44, 22, 30, 14, 58, 30, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_822120414 {n : ℕ} (hlo : 822120414 ≤ n) (hhi : n ≤ 822464354) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 822464354 [4, 8, 52, 6, 2, 6, 10, 6, 32, 8, 46, 2, 0, 34, 22, 6, 22, 8, 16, 6, 8, 32, 28, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_822464355 {n : ℕ} (hlo : 822464355 ≤ n) (hhi : n ≤ 822808328) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 822808328 [16, 6, 30, 20, 18, 14, 0, 8, 2, 68, 8, 26, 8, 36, 14, 16, 22, 22, 12, 38, 34, 6, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_822808329 {n : ℕ} (hlo : 822808329 ≤ n) (hhi : n ≤ 823152290) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 823152290 [18, 4, 14, 18, 16, 82, 108, 26, 26, 22, 26, 6, 50, 0, 32, 0, 4, 22, 2, 16, 70, 32, 6, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_823152291 {n : ℕ} (hlo : 823152291 ≤ n) (hhi : n ≤ 823496444) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 823496444 [0, 10, 12, 42, 32, 44, 8, 0, 34, 0, 2, 64, 2, 8, 4, 18, 26, 4, 10, 6, 4, 24, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_823496445 {n : ℕ} (hlo : 823496445 ≤ n) (hhi : n ≤ 823840587) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 823840587 [0, 4, 12, 8, 4, 4, 30, 16, 6, 158, 2, 8, 22, 92, 52, 6, 14, 4, 4, 30, 10, 6, 46, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_823840588 {n : ℕ} (hlo : 823840588 ≤ n) (hhi : n ≤ 824184800) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 824184800 [12, 26, 16, 26, 12, 8, 2, 6, 34, 0, 34, 14, 36, 4, 22, 42, 50, 78, 32, 4, 18, 0, 34, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_824184801 {n : ℕ} (hlo : 824184801 ≤ n) (hhi : n ≤ 824529069) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 824529069 [0, 34, 8, 40, 6, 68, 58, 60, 2, 22, 8, 20, 14, 22, 4, 22, 22, 44, 10, 4, 28, 26, 18, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_824529070 {n : ℕ} (hlo : 824529070 ≤ n) (hhi : n ≤ 824873534) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 824873534 [6, 0, 8, 22, 20, 8, 6, 4, 20, 2, 32, 8, 2, 2, 0, 20, 30, 20, 10, 30, 38, 0, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_824873535 {n : ℕ} (hlo : 824873535 ≤ n) (hhi : n ≤ 825218004) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 825218004 [0, 0, 12, 0, 22, 38, 26, 34, 60, 16, 44, 42, 8, 4, 4, 30, 4, 4, 20, 12, 16, 10, 48, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_825218005 {n : ℕ} (hlo : 825218005 ≤ n) (hhi : n ≤ 825562553) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 825562553 [6, 0, 8, 0, 10, 10, 60, 34, 54, 38, 38, 14, 32, 0, 8, 4, 0, 8, 52, 0, 4, 0, 54, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_825562554 {n : ℕ} (hlo : 825562554 ≤ n) (hhi : n ≤ 825907220) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 825907220 [0, 28, 24, 30, 38, 2, 0, 8, 38, 14, 14, 38, 8, 0, 14, 12, 14, 0, 16, 10, 4, 6, 28, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_825907221 {n : ℕ} (hlo : 825907221 ≤ n) (hhi : n ≤ 826251896) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 826251896 [12, 0, 52, 0, 26, 0, 44, 20, 2, 28, 0, 44, 32, 12, 2, 6, 64, 20, 0, 40, 44, 8, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_826251897 {n : ℕ} (hlo : 826251897 ≤ n) (hhi : n ≤ 826596701) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 826596701 [34, 6, 2, 40, 8, 2, 20, 12, 8, 16, 18, 26, 10, 2, 4, 4, 30, 46, 4, 8, 4, 32, 10, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_826596702 {n : ℕ} (hlo : 826596702 ≤ n) (hhi : n ≤ 826941549) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 826941549 [6, 10, 0, 32, 10, 76, 2, 38, 50, 8, 32, 6, 22, 16, 14, 0, 44, 0, 4, 2, 40, 6, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_826941550 {n : ℕ} (hlo : 826941550 ≤ n) (hhi : n ≤ 827286507) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 827286507 [6, 0, 8, 10, 30, 68, 2, 4, 20, 2, 20, 48, 16, 8, 22, 4, 24, 8, 0, 2, 16, 6, 2, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_827286508 {n : ℕ} (hlo : 827286508 ≤ n) (hhi : n ≤ 827631498) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 827631498 [12, 18, 12, 24, 66, 8, 10, 2, 0, 2, 50, 46, 0, 0, 8, 12, 4, 34, 16, 4, 28, 16, 54, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_827631499 {n : ℕ} (hlo : 827631499 ≤ n) (hhi : n ≤ 827976623) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 827976623 [0, 14, 6, 0, 6, 2, 24, 4, 12, 10, 18, 16, 14, 38, 6, 32, 6, 14, 12, 14, 4, 18, 14, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_827976624 {n : ℕ} (hlo : 827976624 ≤ n) (hhi : n ≤ 828321827) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 828321827 [28, 14, 0, 0, 48, 18, 2, 8, 16, 8, 24, 4, 12, 0, 16, 4, 16, 10, 4, 4, 8, 32, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_828321828 {n : ℕ} (hlo : 828321828 ≤ n) (hhi : n ≤ 828667032) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 828667032 [22, 14, 6, 6, 6, 14, 2, 14, 18, 10, 54, 26, 14, 54, 10, 14, 4, 6, 14, 28, 16, 48, 0, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_828667033 {n : ℕ} (hlo : 828667033 ≤ n) (hhi : n ≤ 829012356) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 829012356 [8, 22, 0, 42, 8, 36, 22, 2, 8, 0, 22, 6, 20, 6, 2, 18, 22, 4, 38, 24, 4, 0, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_829012357 {n : ℕ} (hlo : 829012357 ≤ n) (hhi : n ≤ 829357686) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 829357686 [56, 4, 44, 18, 0, 14, 6, 4, 6, 44, 10, 92, 2, 4, 8, 58, 0, 38, 28, 0, 4, 24, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_829357687 {n : ℕ} (hlo : 829357687 ≤ n) (hhi : n ≤ 829703033) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 829703033 [44, 58, 50, 18, 4, 112, 14, 6, 2, 16, 18, 32, 34, 28, 10, 8, 42, 2, 16, 6, 10, 4, 8, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_829703034 {n : ℕ} (hlo : 829703034 ≤ n) (hhi : n ≤ 830048486) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 830048486 [24, 12, 16, 36, 6, 28, 2, 0, 16, 14, 62, 0, 52, 64, 14, 12, 4, 14, 30, 2, 34, 24, 30, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_830048487 {n : ℕ} (hlo : 830048487 ≤ n) (hhi : n ≤ 830394098) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 830394098 [0, 18, 0, 0, 16, 32, 14, 4, 2, 8, 14, 2, 2, 8, 24, 16, 40, 2, 4, 6, 8, 30, 0, 86] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_830394099 {n : ℕ} (hlo : 830394099 ≤ n) (hhi : n ≤ 830523709) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 830523709 [28, 0, 6, 8, 0, 38, 62, 8, 0] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro n hlo hhi
  by_cases h819028537 : n ≤ 819371843
  · exact covered_819028537 (by omega) h819028537
  by_cases h819371844 : n ≤ 819715235
  · exact covered_819371844 (by omega) h819371844
  by_cases h819715236 : n ≤ 820058588
  · exact covered_819715236 (by omega) h819715236
  by_cases h820058589 : n ≤ 820401947
  · exact covered_820058589 (by omega) h820058589
  by_cases h820401948 : n ≤ 820745474
  · exact covered_820401948 (by omega) h820401948
  by_cases h820745475 : n ≤ 821089127
  · exact covered_820745475 (by omega) h820745475
  by_cases h821089128 : n ≤ 821432796
  · exact covered_821089128 (by omega) h821089128
  by_cases h821432797 : n ≤ 821776550
  · exact covered_821432797 (by omega) h821432797
  by_cases h821776551 : n ≤ 822120413
  · exact covered_821776551 (by omega) h821776551
  by_cases h822120414 : n ≤ 822464354
  · exact covered_822120414 (by omega) h822120414
  by_cases h822464355 : n ≤ 822808328
  · exact covered_822464355 (by omega) h822464355
  by_cases h822808329 : n ≤ 823152290
  · exact covered_822808329 (by omega) h822808329
  by_cases h823152291 : n ≤ 823496444
  · exact covered_823152291 (by omega) h823152291
  by_cases h823496445 : n ≤ 823840587
  · exact covered_823496445 (by omega) h823496445
  by_cases h823840588 : n ≤ 824184800
  · exact covered_823840588 (by omega) h823840588
  by_cases h824184801 : n ≤ 824529069
  · exact covered_824184801 (by omega) h824184801
  by_cases h824529070 : n ≤ 824873534
  · exact covered_824529070 (by omega) h824529070
  by_cases h824873535 : n ≤ 825218004
  · exact covered_824873535 (by omega) h824873535
  by_cases h825218005 : n ≤ 825562553
  · exact covered_825218005 (by omega) h825218005
  by_cases h825562554 : n ≤ 825907220
  · exact covered_825562554 (by omega) h825562554
  by_cases h825907221 : n ≤ 826251896
  · exact covered_825907221 (by omega) h825907221
  by_cases h826251897 : n ≤ 826596701
  · exact covered_826251897 (by omega) h826251897
  by_cases h826596702 : n ≤ 826941549
  · exact covered_826596702 (by omega) h826596702
  by_cases h826941550 : n ≤ 827286507
  · exact covered_826941550 (by omega) h826941550
  by_cases h827286508 : n ≤ 827631498
  · exact covered_827286508 (by omega) h827286508
  by_cases h827631499 : n ≤ 827976623
  · exact covered_827631499 (by omega) h827631499
  by_cases h827976624 : n ≤ 828321827
  · exact covered_827976624 (by omega) h827976624
  by_cases h828321828 : n ≤ 828667032
  · exact covered_828321828 (by omega) h828321828
  by_cases h828667033 : n ≤ 829012356
  · exact covered_828667033 (by omega) h828667033
  by_cases h829012357 : n ≤ 829357686
  · exact covered_829012357 (by omega) h829012357
  by_cases h829357687 : n ≤ 829703033
  · exact covered_829357687 (by omega) h829357687
  by_cases h829703034 : n ≤ 830048486
  · exact covered_829703034 (by omega) h829703034
  by_cases h830048487 : n ≤ 830394098
  · exact covered_830048487 (by omega) h830048487
  exact covered_830394099 (by omega) hhi
