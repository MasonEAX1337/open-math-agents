import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1

/-!
# Prime windows from 144,020,027 through 148,866,556
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_144020027 {n : ℕ} (hlo : 144020027 ≤ n) (hhi : n ≤ 144163815) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 144163815 [10, 12, 22, 8, 14, 102, 4, 22, 52, 8, 4, 6, 76, 14, 46, 8, 36, 40, 2, 0, 8, 30, 2, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_144163816 {n : ℕ} (hlo : 144163816 ≤ n) (hhi : n ≤ 144307777) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 144307777 [8, 2, 6, 10, 8, 34, 24, 2, 4, 4, 10, 24, 18, 24, 42, 4, 12, 0, 30, 24, 8, 14, 8, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_144307778 {n : ℕ} (hlo : 144307778 ≤ n) (hhi : n ≤ 144451810) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 144451810 [16, 12, 16, 6, 30, 20, 24, 58, 4, 8, 4, 0, 28, 6, 18, 24, 12, 0, 2, 30, 0, 20, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_144451811 {n : ℕ} (hlo : 144451811 ≤ n) (hhi : n ≤ 144595884) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 144595884 [4, 0, 10, 18, 4, 12, 20, 12, 50, 0, 2, 24, 4, 6, 42, 32, 4, 20, 4, 32, 26, 8, 36, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_144595885 {n : ℕ} (hlo : 144595885 ≤ n) (hhi : n ≤ 144740062) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 144740062 [2, 0, 10, 44, 16, 14, 6, 28, 16, 28, 16, 8, 0, 0, 74, 12, 16, 24, 6, 8, 14, 0, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_144740063 {n : ℕ} (hlo : 144740063 ≤ n) (hhi : n ≤ 144884332) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 144884332 [14, 2, 34, 8, 16, 2, 0, 14, 24, 2, 24, 14, 32, 12, 4, 14, 0, 6, 30, 16, 28, 0, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_144884333 {n : ℕ} (hlo : 144884333 ≤ n) (hhi : n ≤ 145028682) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 145028682 [2, 20, 22, 8, 4, 14, 6, 2, 24, 14, 4, 6, 24, 4, 24, 2, 12, 12, 6, 18, 18, 4, 36, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_145028683 {n : ℕ} (hlo : 145028683 ≤ n) (hhi : n ≤ 145172919) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 145172919 [54, 8, 14, 22, 22, 50, 4, 28, 16, 28, 12, 16, 10, 14, 10, 2, 28, 56, 58, 0, 124, 36, 38, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_145172920 {n : ℕ} (hlo : 145172920 ≤ n) (hhi : n ≤ 145317366) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 145317366 [38, 2, 30, 46, 2, 94, 10, 6, 8, 24, 4, 10, 12, 0, 4, 8, 18, 4, 6, 12, 2, 10, 32, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_145317367 {n : ℕ} (hlo : 145317367 ≤ n) (hhi : n ≤ 145461886) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 145461886 [2, 8, 2, 6, 58, 48, 8, 18, 2, 4, 10, 0, 40, 0, 12, 14, 10, 2, 12, 12, 36, 32, 38, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_145461887 {n : ℕ} (hlo : 145461887 ≤ n) (hhi : n ≤ 145606465) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 145606465 [20, 22, 18, 38, 18, 8, 16, 16, 10, 10, 12, 10, 46, 8, 34, 0, 2, 10, 26, 42, 12, 10, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_145606466 {n : ℕ} (hlo : 145606466 ≤ n) (hhi : n ≤ 145751112) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 145751112 [4, 8, 24, 2, 4, 22, 50, 10, 46, 36, 8, 10, 10, 30, 24, 2, 22, 0, 84, 2, 0, 6, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_145751113 {n : ℕ} (hlo : 145751113 ≤ n) (hhi : n ≤ 145895886) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 145895886 [2, 20, 2, 6, 4, 16, 14, 4, 6, 16, 20, 34, 12, 10, 18, 0, 36, 6, 14, 4, 6, 16, 14, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_145895887 {n : ℕ} (hlo : 145895887 ≤ n) (hhi : n ≤ 146040723) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 146040723 [12, 8, 34, 6, 32, 22, 22, 4, 12, 4, 2, 10, 0, 12, 6, 16, 20, 6, 4, 42, 6, 14, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_146040724 {n : ℕ} (hlo : 146040724 ≤ n) (hhi : n ≤ 146185626) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 146185626 [66, 4, 0, 28, 14, 40, 22, 2, 0, 2, 12, 4, 2, 12, 6, 2, 42, 6, 12, 30, 0, 12, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_146185627 {n : ℕ} (hlo : 146185627 ≤ n) (hhi : n ≤ 146330592) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 146330592 [24, 28, 8, 8, 24, 12, 58, 20, 28, 0, 2, 6, 32, 6, 2, 30, 0, 4, 6, 18, 14, 2, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_146330593 {n : ℕ} (hlo : 146330593 ≤ n) (hhi : n ≤ 146475586) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 146475586 [32, 42, 4, 30, 16, 2, 22, 6, 4, 20, 10, 36, 4, 4, 38, 34, 48, 2, 4, 0, 2, 8, 54, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_146475587 {n : ℕ} (hlo : 146475587 ≤ n) (hhi : n ≤ 146620696) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 146620696 [2, 2, 40, 0, 26, 22, 10, 42, 8, 0, 4, 4, 4, 10, 0, 18, 6, 0, 36, 12, 18, 8, 2, 74] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_146620697 {n : ℕ} (hlo : 146620697 ≤ n) (hhi : n ≤ 146765887) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 146765887 [20, 14, 38, 14, 20, 10, 22, 0, 2, 6, 2, 22, 0, 0, 4, 0, 24, 18, 6, 24, 48, 10, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_146765888 {n : ℕ} (hlo : 146765888 ≤ n) (hhi : n ≤ 146911104) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 146911104 [28, 26, 0, 8, 10, 2, 10, 22, 54, 2, 18, 14, 6, 0, 16, 18, 56, 66, 16, 12, 2, 6, 14, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_146911105 {n : ℕ} (hlo : 146911105 ≤ n) (hhi : n ≤ 147056398) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 147056398 [8, 0, 16, 20, 26, 20, 18, 50, 24, 32, 16, 6, 22, 28, 26, 4, 6, 0, 2, 10, 24, 16, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_147056399 {n : ℕ} (hlo : 147056399 ≤ n) (hhi : n ≤ 147201778) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 147201778 [28, 30, 4, 38, 0, 28, 12, 2, 28, 28, 40, 0, 52, 0, 12, 0, 18, 10, 30, 6, 2, 12, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_147201779 {n : ℕ} (hlo : 147201779 ≤ n) (hhi : n ≤ 147347200) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 147347200 [16, 18, 58, 30, 28, 10, 32, 30, 4, 16, 4, 22, 4, 28, 44, 22, 6, 0, 20, 12, 0, 2, 6, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_147347201 {n : ℕ} (hlo : 147347201 ≤ n) (hhi : n ≤ 147492748) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 147492748 [2, 26, 2, 20, 2, 22, 54, 20, 18, 4, 26, 12, 2, 14, 10, 2, 0, 28, 18, 26, 18, 0, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_147492749 {n : ℕ} (hlo : 147492749 ≤ n) (hhi : n ≤ 147638310) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 147638310 [10, 2, 14, 32, 44, 20, 4, 48, 28, 10, 4, 20, 0, 28, 18, 12, 14, 54, 12, 24, 10, 8, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_147638311 {n : ℕ} (hlo : 147638311 ≤ n) (hhi : n ≤ 147783997) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 147783997 [18, 2, 2, 32, 4, 4, 28, 22, 20, 6, 4, 16, 2, 0, 12, 8, 6, 16, 48, 12, 0, 4, 2, 78] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_147783998 {n : ℕ} (hlo : 147783998 ≤ n) (hhi : n ≤ 147929716) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 147929716 [88, 2, 32, 18, 4, 22, 4, 40, 8, 6, 40, 2, 0, 0, 24, 4, 20, 4, 20, 0, 24, 6, 10, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_147929717 {n : ℕ} (hlo : 147929717 ≤ n) (hhi : n ≤ 148075521) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 148075521 [10, 8, 0, 46, 12, 18, 8, 16, 42, 22, 4, 22, 22, 12, 18, 30, 10, 8, 18, 16, 48, 4, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_148075522 {n : ℕ} (hlo : 148075522 ≤ n) (hhi : n ≤ 148221418) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 148221418 [50, 24, 26, 10, 12, 34, 28, 4, 0, 8, 18, 2, 16, 24, 14, 30, 22, 8, 0, 4, 8, 8, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_148221419 {n : ℕ} (hlo : 148221419 ≤ n) (hhi : n ≤ 148367392) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 148367392 [8, 26, 22, 8, 20, 2, 24, 2, 22, 0, 58, 22, 14, 6, 0, 14, 16, 18, 14, 22, 0, 8, 20, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_148367393 {n : ℕ} (hlo : 148367393 ≤ n) (hhi : n ≤ 148513443) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 148513443 [14, 4, 30, 2, 10, 14, 4, 0, 8, 4, 10, 18, 4, 28, 30, 24, 6, 98, 12, 0, 0, 2, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_148513444 {n : ℕ} (hlo : 148513444 ≤ n) (hhi : n ≤ 148659555) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 148659555 [18, 8, 40, 84, 16, 10, 2, 4, 6, 8, 0, 4, 38, 12, 2, 0, 18, 12, 22, 6, 2, 14, 20, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_148659556 {n : ℕ} (hlo : 148659556 ≤ n) (hhi : n ≤ 148805644) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 148805644 [0, 4, 26, 14, 12, 88, 28, 10, 12, 20, 16, 12, 2, 80, 40, 14, 10, 0, 12, 0, 8, 30, 70, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_148805645 {n : ℕ} (hlo : 148805645 ≤ n) (hhi : n ≤ 148866556) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 148866556 [2, 46, 12, 16, 6, 6, 22, 22, 38, 18] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro n hlo hhi
  by_cases h144020027 : n ≤ 144163815
  · exact covered_144020027 (by omega) h144020027
  by_cases h144163816 : n ≤ 144307777
  · exact covered_144163816 (by omega) h144163816
  by_cases h144307778 : n ≤ 144451810
  · exact covered_144307778 (by omega) h144307778
  by_cases h144451811 : n ≤ 144595884
  · exact covered_144451811 (by omega) h144451811
  by_cases h144595885 : n ≤ 144740062
  · exact covered_144595885 (by omega) h144595885
  by_cases h144740063 : n ≤ 144884332
  · exact covered_144740063 (by omega) h144740063
  by_cases h144884333 : n ≤ 145028682
  · exact covered_144884333 (by omega) h144884333
  by_cases h145028683 : n ≤ 145172919
  · exact covered_145028683 (by omega) h145028683
  by_cases h145172920 : n ≤ 145317366
  · exact covered_145172920 (by omega) h145172920
  by_cases h145317367 : n ≤ 145461886
  · exact covered_145317367 (by omega) h145317367
  by_cases h145461887 : n ≤ 145606465
  · exact covered_145461887 (by omega) h145461887
  by_cases h145606466 : n ≤ 145751112
  · exact covered_145606466 (by omega) h145606466
  by_cases h145751113 : n ≤ 145895886
  · exact covered_145751113 (by omega) h145751113
  by_cases h145895887 : n ≤ 146040723
  · exact covered_145895887 (by omega) h145895887
  by_cases h146040724 : n ≤ 146185626
  · exact covered_146040724 (by omega) h146040724
  by_cases h146185627 : n ≤ 146330592
  · exact covered_146185627 (by omega) h146185627
  by_cases h146330593 : n ≤ 146475586
  · exact covered_146330593 (by omega) h146330593
  by_cases h146475587 : n ≤ 146620696
  · exact covered_146475587 (by omega) h146475587
  by_cases h146620697 : n ≤ 146765887
  · exact covered_146620697 (by omega) h146620697
  by_cases h146765888 : n ≤ 146911104
  · exact covered_146765888 (by omega) h146765888
  by_cases h146911105 : n ≤ 147056398
  · exact covered_146911105 (by omega) h146911105
  by_cases h147056399 : n ≤ 147201778
  · exact covered_147056399 (by omega) h147056399
  by_cases h147201779 : n ≤ 147347200
  · exact covered_147201779 (by omega) h147201779
  by_cases h147347201 : n ≤ 147492748
  · exact covered_147347201 (by omega) h147347201
  by_cases h147492749 : n ≤ 147638310
  · exact covered_147492749 (by omega) h147492749
  by_cases h147638311 : n ≤ 147783997
  · exact covered_147638311 (by omega) h147638311
  by_cases h147783998 : n ≤ 147929716
  · exact covered_147783998 (by omega) h147783998
  by_cases h147929717 : n ≤ 148075521
  · exact covered_147929717 (by omega) h147929717
  by_cases h148075522 : n ≤ 148221418
  · exact covered_148075522 (by omega) h148075522
  by_cases h148221419 : n ≤ 148367392
  · exact covered_148221419 (by omega) h148221419
  by_cases h148367393 : n ≤ 148513443
  · exact covered_148367393 (by omega) h148367393
  by_cases h148513444 : n ≤ 148659555
  · exact covered_148513444 (by omega) h148513444
  by_cases h148659556 : n ≤ 148805644
  · exact covered_148659556 (by omega) h148659556
  exact covered_148805645 (by omega) hhi
