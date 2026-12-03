import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1

/-!
# Prime windows from 925,448,288 through 937,665,625
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_925448288 {n : ℕ} (hlo : 925448288 ≤ n) (hhi : n ≤ 925813189) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 925813189 [58, 0, 14, 42, 14, 6, 2, 36, 2, 16, 30, 4, 2, 0, 0, 24, 6, 46, 0, 4, 56, 12, 20, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_925813190 {n : ℕ} (hlo : 925813190 ≤ n) (hhi : n ≤ 926178181) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 926178181 [10, 0, 4, 10, 28, 4, 26, 4, 30, 8, 12, 12, 4, 12, 60, 12, 0, 20, 12, 18, 46, 12, 14, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_926178182 {n : ℕ} (hlo : 926178182 ≤ n) (hhi : n ≤ 926543230) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 926543230 [14, 10, 84, 0, 2, 6, 26, 6, 70, 8, 4, 6, 0, 18, 8, 6, 30, 0, 6, 18, 2, 76, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_926543231 {n : ℕ} (hlo : 926543231 ≤ n) (hhi : n ≤ 926908402) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 926908402 [8, 32, 10, 14, 18, 8, 6, 2, 16, 0, 10, 0, 4, 2, 6, 0, 22, 8, 42, 60, 22, 0, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_926908403 {n : ℕ} (hlo : 926908403 ≤ n) (hhi : n ≤ 927273571) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 927273571 [32, 2, 16, 14, 6, 14, 22, 100, 16, 18, 4, 10, 20, 6, 42, 0, 6, 10, 6, 16, 2, 36, 38, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_927273572 {n : ℕ} (hlo : 927273572 ≤ n) (hhi : n ≤ 927638758) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 927638758 [2, 2, 10, 4, 34, 58, 4, 4, 50, 28, 10, 72, 32, 6, 0, 16, 54, 48, 20, 30, 22, 26, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_927638759 {n : ℕ} (hlo : 927638759 ≤ n) (hhi : n ≤ 928004070) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 928004070 [64, 0, 20, 16, 42, 20, 28, 6, 14, 12, 14, 2, 42, 0, 10, 26, 16, 14, 4, 16, 2, 0, 56, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_928004071 {n : ℕ} (hlo : 928004071 ≤ n) (hhi : n ≤ 928369474) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 928369474 [12, 16, 44, 26, 0, 2, 10, 42, 20, 12, 4, 24, 4, 14, 10, 38, 4, 30, 2, 24, 22, 44, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_928369475 {n : ℕ} (hlo : 928369475 ≤ n) (hhi : n ≤ 928734934) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 928734934 [8, 4, 8, 34, 16, 2, 18, 52, 2, 0, 28, 76, 14, 16, 26, 0, 6, 40, 20, 14, 2, 36, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_928734935 {n : ℕ} (hlo : 928734935 ≤ n) (hhi : n ≤ 929100465) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 929100465 [28, 38, 6, 6, 10, 8, 0, 16, 26, 6, 10, 18, 0, 0, 16, 18, 56, 0, 30, 8, 50, 0, 20, 76] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_929100466 {n : ℕ} (hlo : 929100466 ≤ n) (hhi : n ≤ 929466082) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 929466082 [12, 22, 108, 0, 28, 4, 14, 0, 20, 18, 8, 12, 12, 36, 0, 20, 28, 6, 18, 4, 2, 14, 2, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_929466083 {n : ℕ} (hlo : 929466083 ≤ n) (hhi : n ≤ 929831772) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 929831772 [8, 32, 2, 0, 40, 20, 10, 12, 4, 2, 10, 30, 14, 6, 28, 32, 24, 4, 2, 14, 48, 50, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_929831773 {n : ℕ} (hlo : 929831773 ≤ n) (hhi : n ≤ 930197539) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 930197539 [2, 24, 16, 10, 20, 10, 24, 46, 26, 18, 2, 30, 2, 34, 20, 0, 12, 12, 28, 10, 0, 2, 56, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_930197540 {n : ℕ} (hlo : 930197540 ≤ n) (hhi : n ≤ 930563377) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 930563377 [22, 24, 4, 74, 12, 22, 10, 32, 28, 4, 10, 6, 6, 6, 2, 4, 0, 14, 16, 20, 10, 60, 2, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_930563378 {n : ℕ} (hlo : 930563378 ≤ n) (hhi : n ≤ 930929340) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 930929340 [2, 2, 4, 10, 22, 2, 16, 0, 16, 16, 10, 70, 2, 0, 6, 12, 0, 4, 8, 2, 0, 74, 4, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_930929341 {n : ℕ} (hlo : 930929341 ≤ n) (hhi : n ≤ 931295320) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 931295320 [0, 4, 20, 2, 0, 20, 42, 28, 34, 4, 26, 2, 24, 10, 8, 10, 8, 36, 66, 6, 40, 8, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_931295321 {n : ℕ} (hlo : 931295321 ≤ n) (hhi : n ≤ 931661380) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 931661380 [4, 36, 10, 16, 4, 46, 2, 12, 20, 6, 8, 54, 2, 12, 10, 14, 24, 22, 2, 32, 2, 14, 20, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_931661381 {n : ℕ} (hlo : 931661381 ≤ n) (hhi : n ≤ 932027511) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 932027511 [10, 2, 14, 2, 6, 16, 4, 8, 34, 12, 16, 12, 60, 46, 36, 0, 20, 12, 30, 2, 6, 20, 10, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_932027512 {n : ℕ} (hlo : 932027512 ≤ n) (hhi : n ≤ 932393671) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 932393671 [14, 0, 52, 2, 18, 22, 40, 38, 18, 44, 4, 24, 54, 14, 10, 2, 16, 2, 70, 4, 8, 20, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_932393672 {n : ℕ} (hlo : 932393672 ≤ n) (hhi : n ≤ 932759845) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 932759845 [52, 6, 70, 8, 16, 0, 64, 20, 40, 6, 44, 32, 0, 4, 20, 48, 6, 30, 46, 50, 8, 28, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_932759846 {n : ℕ} (hlo : 932759846 ≤ n) (hhi : n ≤ 933126234) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 933126234 [8, 34, 14, 2, 36, 14, 0, 4, 44, 4, 10, 2, 0, 4, 12, 30, 12, 0, 6, 14, 2, 4, 2, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_933126235 {n : ℕ} (hlo : 933126235 ≤ n) (hhi : n ≤ 933492631) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 933492631 [2, 6, 14, 4, 40, 6, 4, 2, 6, 34, 8, 50, 42, 90, 18, 0, 22, 0, 6, 2, 20, 4, 30, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_933492632 {n : ℕ} (hlo : 933492632 ≤ n) (hhi : n ≤ 933859126) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 933859126 [16, 20, 6, 4, 10, 0, 32, 6, 16, 82, 8, 48, 0, 2, 22, 14, 4, 8, 12, 12, 2, 20, 26, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_933859127 {n : ℕ} (hlo : 933859127 ≤ n) (hhi : n ≤ 934225648) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 934225648 [14, 2, 64, 22, 38, 6, 28, 10, 20, 30, 14, 2, 6, 18, 10, 6, 26, 24, 12, 48, 44, 22, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_934225649 {n : ℕ} (hlo : 934225649 ≤ n) (hhi : n ≤ 934592241) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 934592241 [4, 18, 10, 4, 26, 30, 26, 22, 10, 24, 16, 16, 48, 20, 40, 0, 0, 12, 20, 48, 52, 12, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_934592242 {n : ℕ} (hlo : 934592242 ≤ n) (hhi : n ≤ 934958989) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 934958989 [42, 2, 4, 14, 30, 14, 10, 12, 2, 24, 26, 2, 18, 4, 0, 26, 6, 6, 18, 36, 8, 4, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_934958990 {n : ℕ} (hlo : 934958990 ≤ n) (hhi : n ≤ 935325862) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 935325862 [2, 16, 8, 10, 8, 0, 4, 14, 4, 18, 10, 0, 34, 6, 18, 6, 0, 2, 4, 14, 10, 2, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_935325863 {n : ℕ} (hlo : 935325863 ≤ n) (hhi : n ≤ 935692741) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 935692741 [4, 12, 4, 8, 30, 10, 26, 0, 14, 0, 10, 0, 36, 58, 8, 12, 0, 4, 12, 46, 0, 28, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_935692742 {n : ℕ} (hlo : 935692742 ≤ n) (hhi : n ≤ 936059587) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 936059587 [62, 2, 16, 2, 58, 42, 22, 20, 24, 26, 6, 10, 0, 12, 14, 22, 74, 4, 24, 4, 48, 34, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_936059588 {n : ℕ} (hlo : 936059588 ≤ n) (hhi : n ≤ 936426546) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 936426546 [26, 16, 18, 16, 34, 30, 10, 46, 20, 24, 34, 0, 6, 10, 12, 0, 42, 0, 44, 2, 6, 40, 20, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_936426547 {n : ℕ} (hlo : 936426547 ≤ n) (hhi : n ≤ 936793644) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 936793644 [24, 4, 0, 24, 10, 4, 8, 42, 4, 26, 4, 2, 10, 6, 6, 18, 20, 22, 6, 26, 10, 8, 38, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_936793645 {n : ℕ} (hlo : 936793645 ≤ n) (hhi : n ≤ 937160671) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 937160671 [32, 26, 54, 22, 10, 0, 2, 6, 44, 10, 58, 20, 28, 50, 10, 6, 50, 130, 2, 12, 46, 2, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_937160672 {n : ℕ} (hlo : 937160672 ≤ n) (hhi : n ≤ 937527855) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 937527855 [46, 0, 38, 0, 10, 4, 10, 2, 28, 16, 46, 30, 38, 24, 16, 2, 30, 16, 26, 12, 22, 18, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_937527856 {n : ℕ} (hlo : 937527856 ≤ n) (hhi : n ≤ 937665625) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 937665625 [0, 4, 6, 6, 2, 10, 0, 2, 24] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n hlo hhi
  by_cases h925448288 : n ≤ 925813189
  · exact covered_925448288 (by omega) h925448288
  by_cases h925813190 : n ≤ 926178181
  · exact covered_925813190 (by omega) h925813190
  by_cases h926178182 : n ≤ 926543230
  · exact covered_926178182 (by omega) h926178182
  by_cases h926543231 : n ≤ 926908402
  · exact covered_926543231 (by omega) h926543231
  by_cases h926908403 : n ≤ 927273571
  · exact covered_926908403 (by omega) h926908403
  by_cases h927273572 : n ≤ 927638758
  · exact covered_927273572 (by omega) h927273572
  by_cases h927638759 : n ≤ 928004070
  · exact covered_927638759 (by omega) h927638759
  by_cases h928004071 : n ≤ 928369474
  · exact covered_928004071 (by omega) h928004071
  by_cases h928369475 : n ≤ 928734934
  · exact covered_928369475 (by omega) h928369475
  by_cases h928734935 : n ≤ 929100465
  · exact covered_928734935 (by omega) h928734935
  by_cases h929100466 : n ≤ 929466082
  · exact covered_929100466 (by omega) h929100466
  by_cases h929466083 : n ≤ 929831772
  · exact covered_929466083 (by omega) h929466083
  by_cases h929831773 : n ≤ 930197539
  · exact covered_929831773 (by omega) h929831773
  by_cases h930197540 : n ≤ 930563377
  · exact covered_930197540 (by omega) h930197540
  by_cases h930563378 : n ≤ 930929340
  · exact covered_930563378 (by omega) h930563378
  by_cases h930929341 : n ≤ 931295320
  · exact covered_930929341 (by omega) h930929341
  by_cases h931295321 : n ≤ 931661380
  · exact covered_931295321 (by omega) h931295321
  by_cases h931661381 : n ≤ 932027511
  · exact covered_931661381 (by omega) h931661381
  by_cases h932027512 : n ≤ 932393671
  · exact covered_932027512 (by omega) h932027512
  by_cases h932393672 : n ≤ 932759845
  · exact covered_932393672 (by omega) h932393672
  by_cases h932759846 : n ≤ 933126234
  · exact covered_932759846 (by omega) h932759846
  by_cases h933126235 : n ≤ 933492631
  · exact covered_933126235 (by omega) h933126235
  by_cases h933492632 : n ≤ 933859126
  · exact covered_933492632 (by omega) h933492632
  by_cases h933859127 : n ≤ 934225648
  · exact covered_933859127 (by omega) h933859127
  by_cases h934225649 : n ≤ 934592241
  · exact covered_934225649 (by omega) h934225649
  by_cases h934592242 : n ≤ 934958989
  · exact covered_934592242 (by omega) h934592242
  by_cases h934958990 : n ≤ 935325862
  · exact covered_934958990 (by omega) h934958990
  by_cases h935325863 : n ≤ 935692741
  · exact covered_935325863 (by omega) h935325863
  by_cases h935692742 : n ≤ 936059587
  · exact covered_935692742 (by omega) h935692742
  by_cases h936059588 : n ≤ 936426546
  · exact covered_936059588 (by omega) h936059588
  by_cases h936426547 : n ≤ 936793644
  · exact covered_936426547 (by omega) h936426547
  by_cases h936793645 : n ≤ 937160671
  · exact covered_936793645 (by omega) h936793645
  by_cases h937160672 : n ≤ 937527855
  · exact covered_937160672 (by omega) h937160672
  exact covered_937527856 (by omega) hhi
