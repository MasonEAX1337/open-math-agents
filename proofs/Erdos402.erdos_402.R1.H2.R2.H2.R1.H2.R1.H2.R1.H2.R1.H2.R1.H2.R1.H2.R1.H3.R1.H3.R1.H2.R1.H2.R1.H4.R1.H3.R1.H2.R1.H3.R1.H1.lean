import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1

/-!
# Prime windows from 785,009,556 through 796,264,189
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_785009556 {n : ℕ} (hlo : 785009556 ≤ n) (hhi : n ≤ 785345636) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 785345636 [22, 0, 8, 4, 6, 8, 24, 14, 6, 14, 22, 2, 0, 8, 100, 14, 10, 34, 40, 10, 22, 10, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_785345637 {n : ℕ} (hlo : 785345637 ≤ n) (hhi : n ≤ 785681712) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 785681712 [6, 46, 12, 0, 12, 48, 6, 4, 0, 46, 20, 68, 48, 2, 4, 4, 14, 24, 2, 6, 50, 70, 0, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_785681713 {n : ℕ} (hlo : 785681713 ≤ n) (hhi : n ≤ 786017943) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 786017943 [12, 24, 74, 10, 2, 6, 6, 18, 14, 26, 2, 4, 2, 32, 0, 0, 16, 2, 40, 22, 16, 6, 10, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_786017944 {n : ℕ} (hlo : 786017944 ≤ n) (hhi : n ≤ 786354267) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 786354267 [14, 24, 18, 16, 24, 14, 18, 0, 20, 8, 2, 14, 50, 4, 12, 12, 10, 14, 0, 2, 28, 4, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_786354268 {n : ℕ} (hlo : 786354268 ≤ n) (hhi : n ≤ 786690609) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 786690609 [38, 4, 18, 0, 0, 48, 18, 26, 2, 26, 16, 0, 8, 28, 74, 8, 16, 22, 46, 16, 4, 4, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_786690610 {n : ℕ} (hlo : 786690610 ≤ n) (hhi : n ≤ 787026947) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 787026947 [8, 0, 18, 52, 78, 60, 6, 40, 54, 22, 2, 6, 14, 2, 2, 12, 8, 52, 18, 2, 34, 46, 48, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_787026948 {n : ℕ} (hlo : 787026948 ≤ n) (hhi : n ≤ 787363461) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 787363461 [4, 8, 4, 0, 14, 28, 14, 26, 0, 38, 26, 32, 4, 32, 14, 18, 4, 16, 24, 8, 0, 20, 36, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_787363462 {n : ℕ} (hlo : 787363462 ≤ n) (hhi : n ≤ 787699973) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 787699973 [6, 20, 4, 0, 12, 20, 12, 6, 72, 62, 26, 14, 46, 2, 26, 20, 14, 28, 10, 16, 22, 28, 52, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_787699974 {n : ℕ} (hlo : 787699974 ≤ n) (hhi : n ≤ 788036645) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 788036645 [6, 18, 46, 14, 12, 28, 30, 18, 14, 4, 0, 4, 8, 8, 14, 26, 2, 4, 0, 16, 4, 16, 34, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_788036646 {n : ℕ} (hlo : 788036646 ≤ n) (hhi : n ≤ 788373383) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 788373383 [22, 2, 4, 36, 20, 10, 32, 46, 14, 14, 10, 6, 10, 26, 12, 2, 10, 4, 10, 0, 50, 6, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_788373384 {n : ℕ} (hlo : 788373384 ≤ n) (hhi : n ≤ 788710166) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 788710166 [84, 6, 30, 36, 0, 10, 20, 10, 2, 10, 14, 14, 8, 8, 0, 10, 2, 6, 26, 6, 38, 48, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_788710167 {n : ℕ} (hlo : 788710167 ≤ n) (hhi : n ≤ 789046970) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 789046970 [22, 60, 2, 10, 6, 32, 0, 10, 28, 72, 26, 10, 30, 14, 2, 16, 28, 10, 4, 56, 24, 16, 2, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_789046971 {n : ℕ} (hlo : 789046971 ≤ n) (hhi : n ≤ 789383879) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 789383879 [30, 4, 18, 8, 6, 4, 0, 2, 6, 28, 8, 24, 16, 6, 44, 10, 40, 46, 8, 16, 24, 26, 42, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_789383880 {n : ℕ} (hlo : 789383880 ≤ n) (hhi : n ≤ 789720962) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 789720962 [22, 2, 18, 18, 4, 2, 4, 18, 8, 16, 0, 2, 14, 4, 2, 14, 2, 0, 38, 12, 4, 10, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_789720963 {n : ℕ} (hlo : 789720963 ≤ n) (hhi : n ≤ 790058010) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 790058010 [4, 24, 48, 2, 4, 0, 14, 10, 2, 8, 44, 20, 20, 22, 24, 32, 34, 18, 34, 80, 0, 4, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_790058011 {n : ℕ} (hlo : 790058011 ≤ n) (hhi : n ≤ 790395183) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 790395183 [12, 0, 0, 0, 18, 0, 18, 0, 4, 0, 16, 2, 38, 32, 42, 38, 18, 8, 36, 2, 16, 12, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_790395184 {n : ℕ} (hlo : 790395184 ≤ n) (hhi : n ≤ 790732364) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 790732364 [60, 26, 0, 28, 0, 0, 2, 130, 4, 32, 0, 2, 4, 6, 4, 42, 24, 2, 18, 8, 10, 28, 4, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_790732365 {n : ℕ} (hlo : 790732365 ≤ n) (hhi : n ≤ 791069624) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 791069624 [16, 8, 46, 6, 0, 2, 6, 90, 2, 8, 2, 54, 2, 32, 8, 16, 10, 20, 28, 10, 10, 36, 44, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_791069625 {n : ℕ} (hlo : 791069625 ≤ n) (hhi : n ≤ 791406981) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 791406981 [16, 2, 0, 12, 0, 12, 22, 2, 18, 22, 8, 0, 34, 24, 2, 28, 26, 22, 12, 64, 10, 32, 42, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_791406982 {n : ℕ} (hlo : 791406982 ≤ n) (hhi : n ≤ 791744384) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 791744384 [72, 8, 34, 72, 6, 8, 4, 14, 6, 26, 2, 16, 20, 42, 10, 12, 6, 4, 22, 4, 4, 2, 30, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_791744385 {n : ℕ} (hlo : 791744385 ≤ n) (hhi : n ≤ 792081876) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 792081876 [10, 2, 40, 8, 0, 30, 12, 28, 2, 34, 6, 8, 50, 10, 6, 26, 0, 14, 54, 4, 70, 8, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_792081877 {n : ℕ} (hlo : 792081877 ≤ n) (hhi : n ≤ 792419499) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 792419499 [0, 8, 0, 4, 12, 2, 4, 14, 30, 26, 38, 22, 12, 10, 0, 4, 16, 8, 6, 14, 10, 36, 22, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_792419500 {n : ℕ} (hlo : 792419500 ≤ n) (hhi : n ≤ 792757128) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 792757128 [0, 18, 18, 18, 0, 26, 40, 14, 54, 2, 2, 8, 20, 8, 2, 16, 22, 50, 4, 34, 46, 0, 38, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_792757129 {n : ℕ} (hlo : 792757129 ≤ n) (hhi : n ≤ 793094795) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 793094795 [24, 18, 0, 0, 6, 18, 32, 18, 20, 20, 44, 6, 10, 8, 8, 60, 10, 16, 22, 78, 22, 34, 32, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_793094796 {n : ℕ} (hlo : 793094796 ≤ n) (hhi : n ≤ 793432559) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 793432559 [22, 0, 30, 0, 54, 12, 18, 26, 14, 18, 4, 6, 4, 6, 28, 116, 10, 2, 10, 6, 14, 34, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_793432560 {n : ℕ} (hlo : 793432560 ≤ n) (hhi : n ≤ 793770269) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 793770269 [46, 72, 2, 16, 36, 38, 42, 16, 34, 12, 32, 32, 4, 12, 86, 22, 20, 42, 10, 64, 34, 8, 22, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_793770270 {n : ℕ} (hlo : 793770270 ≤ n) (hhi : n ≤ 794108172) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 794108172 [22, 2, 58, 42, 20, 16, 8, 40, 8, 58, 0, 28, 20, 0, 2, 2, 6, 4, 40, 16, 16, 40, 4, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_794108173 {n : ℕ} (hlo : 794108173 ≤ n) (hhi : n ≤ 794446184) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 794446184 [8, 6, 12, 16, 0, 0, 54, 0, 58, 14, 12, 14, 2, 80, 2, 22, 4, 8, 24, 2, 4, 12, 38, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_794446185 {n : ℕ} (hlo : 794446185 ≤ n) (hhi : n ≤ 794784291) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 794784291 [10, 36, 18, 0, 0, 26, 4, 32, 0, 8, 8, 14, 28, 20, 12, 26, 18, 8, 4, 42, 10, 2, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_794784292 {n : ℕ} (hlo : 794784292 ≤ n) (hhi : n ≤ 795122411) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 795122411 [66, 0, 14, 22, 36, 2, 0, 12, 62, 12, 22, 14, 6, 28, 36, 20, 6, 58, 8, 6, 2, 16, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_795122412 {n : ℕ} (hlo : 795122412 ≤ n) (hhi : n ≤ 795460689) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 795460689 [10, 2, 22, 6, 30, 14, 12, 6, 20, 18, 2, 2, 16, 12, 22, 32, 38, 12, 2, 6, 8, 0, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_795460690 {n : ℕ} (hlo : 795460690 ≤ n) (hhi : n ≤ 795798912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 795798912 [20, 34, 14, 36, 108, 34, 6, 6, 22, 14, 0, 38, 38, 26, 10, 12, 4, 6, 26, 12, 2, 28, 22, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_795798913 {n : ℕ} (hlo : 795798913 ≤ n) (hhi : n ≤ 796137264) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 796137264 [14, 4, 12, 0, 0, 12, 2, 48, 48, 26, 8, 20, 2, 46, 14, 2, 58, 16, 16, 10, 22, 20, 6, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_796137265 {n : ℕ} (hlo : 796137265 ≤ n) (hhi : n ≤ 796264189) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 796264189 [0, 6, 18, 2, 6, 10, 2, 70, 2] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro n hlo hhi
  by_cases h785009556 : n ≤ 785345636
  · exact covered_785009556 (by omega) h785009556
  by_cases h785345637 : n ≤ 785681712
  · exact covered_785345637 (by omega) h785345637
  by_cases h785681713 : n ≤ 786017943
  · exact covered_785681713 (by omega) h785681713
  by_cases h786017944 : n ≤ 786354267
  · exact covered_786017944 (by omega) h786017944
  by_cases h786354268 : n ≤ 786690609
  · exact covered_786354268 (by omega) h786354268
  by_cases h786690610 : n ≤ 787026947
  · exact covered_786690610 (by omega) h786690610
  by_cases h787026948 : n ≤ 787363461
  · exact covered_787026948 (by omega) h787026948
  by_cases h787363462 : n ≤ 787699973
  · exact covered_787363462 (by omega) h787363462
  by_cases h787699974 : n ≤ 788036645
  · exact covered_787699974 (by omega) h787699974
  by_cases h788036646 : n ≤ 788373383
  · exact covered_788036646 (by omega) h788036646
  by_cases h788373384 : n ≤ 788710166
  · exact covered_788373384 (by omega) h788373384
  by_cases h788710167 : n ≤ 789046970
  · exact covered_788710167 (by omega) h788710167
  by_cases h789046971 : n ≤ 789383879
  · exact covered_789046971 (by omega) h789046971
  by_cases h789383880 : n ≤ 789720962
  · exact covered_789383880 (by omega) h789383880
  by_cases h789720963 : n ≤ 790058010
  · exact covered_789720963 (by omega) h789720963
  by_cases h790058011 : n ≤ 790395183
  · exact covered_790058011 (by omega) h790058011
  by_cases h790395184 : n ≤ 790732364
  · exact covered_790395184 (by omega) h790395184
  by_cases h790732365 : n ≤ 791069624
  · exact covered_790732365 (by omega) h790732365
  by_cases h791069625 : n ≤ 791406981
  · exact covered_791069625 (by omega) h791069625
  by_cases h791406982 : n ≤ 791744384
  · exact covered_791406982 (by omega) h791406982
  by_cases h791744385 : n ≤ 792081876
  · exact covered_791744385 (by omega) h791744385
  by_cases h792081877 : n ≤ 792419499
  · exact covered_792081877 (by omega) h792081877
  by_cases h792419500 : n ≤ 792757128
  · exact covered_792419500 (by omega) h792419500
  by_cases h792757129 : n ≤ 793094795
  · exact covered_792757129 (by omega) h792757129
  by_cases h793094796 : n ≤ 793432559
  · exact covered_793094796 (by omega) h793094796
  by_cases h793432560 : n ≤ 793770269
  · exact covered_793432560 (by omega) h793432560
  by_cases h793770270 : n ≤ 794108172
  · exact covered_793770270 (by omega) h793770270
  by_cases h794108173 : n ≤ 794446184
  · exact covered_794108173 (by omega) h794108173
  by_cases h794446185 : n ≤ 794784291
  · exact covered_794446185 (by omega) h794446185
  by_cases h794784292 : n ≤ 795122411
  · exact covered_794784292 (by omega) h794784292
  by_cases h795122412 : n ≤ 795460689
  · exact covered_795122412 (by omega) h795122412
  by_cases h795460690 : n ≤ 795798912
  · exact covered_795460690 (by omega) h795460690
  by_cases h795798913 : n ≤ 796137264
  · exact covered_795798913 (by omega) h795798913
  exact covered_796137265 (by omega) hhi
