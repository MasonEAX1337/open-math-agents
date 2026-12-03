import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-!
# Prime windows from 842,114,025 through 853,784,421
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_842114025 {n : ℕ} (hlo : 842114025 ≤ n) (hhi : n ≤ 842462048) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 842462048 [60, 2, 58, 50, 10, 24, 14, 4, 20, 4, 18, 2, 8, 2, 32, 10, 2, 60, 26, 6, 74, 18, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_842462049 {n : ℕ} (hlo : 842462049 ≤ n) (hhi : n ≤ 842810257) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 842810257 [0, 4, 4, 42, 12, 28, 2, 10, 14, 18, 18, 12, 20, 16, 2, 0, 2, 10, 8, 14, 24, 8, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_842810258 {n : ℕ} (hlo : 842810258 ≤ n) (hhi : n ≤ 843158504) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 843158504 [2, 4, 24, 36, 28, 6, 6, 2, 18, 28, 14, 6, 16, 2, 0, 2, 52, 6, 4, 8, 24, 32, 28, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_843158505 {n : ℕ} (hlo : 843158505 ≤ n) (hhi : n ≤ 843506821) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 843506821 [12, 14, 16, 24, 12, 6, 2, 10, 32, 0, 0, 0, 14, 10, 0, 10, 12, 16, 14, 40, 14, 28, 34, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_843506822 {n : ℕ} (hlo : 843506822 ≤ n) (hhi : n ≤ 843855070) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 843855070 [2, 4, 6, 24, 10, 26, 106, 80, 22, 24, 38, 38, 12, 4, 72, 2, 44, 10, 0, 10, 16, 24, 28, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_843855071 {n : ℕ} (hlo : 843855071 ≤ n) (hhi : n ≤ 844203421) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 844203421 [4, 16, 8, 6, 0, 30, 32, 36, 12, 52, 2, 6, 4, 20, 14, 12, 20, 14, 88, 10, 14, 6, 104, 72] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_844203422 {n : ℕ} (hlo : 844203422 ≤ n) (hhi : n ≤ 844551902) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 844551902 [34, 8, 10, 8, 40, 0, 36, 6, 30, 18, 6, 50, 14, 16, 50, 6, 28, 8, 0, 12, 16, 16, 28, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_844551903 {n : ℕ} (hlo : 844551903 ≤ n) (hhi : n ≤ 844900420) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 844900420 [42, 8, 16, 24, 14, 18, 6, 0, 22, 8, 4, 28, 2, 74, 2, 12, 58, 36, 14, 76, 10, 52, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_844900421 {n : ℕ} (hlo : 844900421 ≤ n) (hhi : n ≤ 845249125) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 845249125 [2, 6, 10, 22, 8, 10, 8, 12, 36, 10, 0, 16, 42, 10, 6, 2, 8, 2, 10, 14, 16, 4, 6, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_845249126 {n : ℕ} (hlo : 845249126 ≤ n) (hhi : n ≤ 845597836) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 845597836 [14, 24, 2, 2, 6, 18, 6, 36, 40, 26, 0, 18, 32, 8, 8, 20, 8, 32, 44, 40, 18, 16, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_845597837 {n : ℕ} (hlo : 845597837 ≤ n) (hhi : n ≤ 845946676) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 845946676 [10, 14, 6, 4, 6, 30, 14, 0, 4, 12, 0, 16, 14, 48, 8, 50, 14, 10, 18, 6, 8, 30, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_845946677 {n : ℕ} (hlo : 845946677 ≤ n) (hhi : n ≤ 846295511) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 846295511 [4, 58, 40, 22, 8, 0, 6, 16, 0, 36, 12, 26, 4, 0, 10, 20, 6, 100, 0, 10, 64, 6, 10, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_846295512 {n : ℕ} (hlo : 846295512 ≤ n) (hhi : n ≤ 846644458) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 846644458 [10, 4, 6, 4, 2, 4, 0, 36, 8, 40, 36, 38, 4, 6, 16, 24, 68, 2, 20, 4, 10, 28, 18, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_846644459 {n : ℕ} (hlo : 846644459 ≤ n) (hhi : n ≤ 846993505) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 846993505 [38, 4, 12, 18, 4, 6, 32, 12, 18, 28, 20, 0, 8, 40, 8, 6, 4, 0, 44, 0, 14, 4, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_846993506 {n : ℕ} (hlo : 846993506 ≤ n) (hhi : n ≤ 847342609) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 847342609 [8, 6, 22, 46, 6, 0, 6, 2, 16, 12, 30, 10, 2, 12, 38, 14, 46, 30, 8, 18, 2, 4, 10, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_847342610 {n : ℕ} (hlo : 847342610 ≤ n) (hhi : n ≤ 847691774) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 847691774 [22, 4, 2, 44, 12, 58, 6, 24, 20, 0, 10, 8, 22, 56, 2, 6, 10, 8, 30, 16, 12, 14, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_847691775 {n : ℕ} (hlo : 847691775 ≤ n) (hhi : n ≤ 848041007) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 848041007 [16, 12, 86, 12, 18, 54, 6, 6, 2, 12, 12, 0, 16, 2, 18, 40, 2, 38, 0, 6, 32, 0, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_848041008 {n : ℕ} (hlo : 848041008 ≤ n) (hhi : n ≤ 848390255) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 848390255 [94, 12, 2, 6, 0, 56, 6, 6, 10, 38, 10, 20, 40, 20, 8, 6, 10, 2, 56, 2, 22, 36, 10, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_848390256 {n : ℕ} (hlo : 848390256 ≤ n) (hhi : n ≤ 848739577) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 848739577 [78, 14, 18, 58, 2, 4, 6, 48, 2, 6, 4, 152, 8, 14, 8, 2, 26, 4, 6, 6, 22, 20, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_848739578 {n : ℕ} (hlo : 848739578 ≤ n) (hhi : n ≤ 849089080) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 849089080 [14, 28, 0, 30, 6, 16, 2, 0, 0, 6, 0, 0, 2, 20, 10, 20, 12, 2, 16, 10, 20, 34, 30, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_849089081 {n : ℕ} (hlo : 849089081 ≤ n) (hhi : n ≤ 849438602) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 849438602 [40, 4, 16, 12, 12, 6, 28, 0, 2, 6, 34, 8, 14, 4, 74, 26, 14, 24, 2, 22, 0, 2, 0, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_849438603 {n : ℕ} (hlo : 849438603 ≤ n) (hhi : n ≤ 849788137) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 849788137 [34, 28, 6, 0, 28, 18, 42, 2, 6, 10, 18, 26, 4, 30, 16, 0, 50, 20, 2, 42, 22, 34, 20, 60] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_849788138 {n : ℕ} (hlo : 849788138 ≤ n) (hhi : n ≤ 850137773) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 850137773 [8, 10, 0, 12, 4, 6, 42, 56, 52, 0, 8, 2, 12, 14, 8, 8, 8, 22, 20, 58, 28, 38, 18, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_850137774 {n : ℕ} (hlo : 850137774 ≤ n) (hhi : n ≤ 850487527) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 850487527 [4, 28, 18, 0, 16, 26, 12, 48, 18, 82, 0, 14, 4, 2, 20, 8, 12, 4, 12, 6, 16, 2, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_850487528 {n : ℕ} (hlo : 850487528 ≤ n) (hhi : n ≤ 850837303) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 850837303 [16, 40, 10, 24, 18, 10, 0, 48, 36, 12, 50, 18, 4, 6, 8, 2, 40, 14, 0, 6, 44, 46, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_850837304 {n : ℕ} (hlo : 850837304 ≤ n) (hhi : n ≤ 851187208) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 851187208 [40, 38, 36, 12, 34, 0, 6, 18, 12, 14, 0, 0, 2, 2, 8, 22, 30, 10, 0, 18, 14, 10, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_851187209 {n : ℕ} (hlo : 851187209 ≤ n) (hhi : n ≤ 851537146) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 851537146 [4, 22, 14, 8, 18, 10, 12, 20, 16, 8, 34, 8, 8, 14, 80, 26, 4, 26, 20, 10, 32, 12, 26, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_851537147 {n : ℕ} (hlo : 851537147 ≤ n) (hhi : n ≤ 851887168) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 851887168 [14, 12, 8, 26, 4, 6, 0, 24, 0, 0, 12, 62, 34, 2, 38, 6, 14, 22, 50, 40, 2, 22, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_851887169 {n : ℕ} (hlo : 851887169 ≤ n) (hhi : n ≤ 852237290) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 852237290 [16, 32, 4, 0, 32, 18, 0, 4, 38, 22, 30, 38, 4, 20, 0, 4, 12, 16, 0, 22, 4, 28, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_852237291 {n : ℕ} (hlo : 852237291 ≤ n) (hhi : n ≤ 852587455) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 852587455 [10, 22, 0, 12, 18, 34, 8, 22, 20, 16, 24, 8, 22, 32, 50, 2, 6, 10, 18, 36, 14, 0, 16, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_852587456 {n : ℕ} (hlo : 852587456 ≤ n) (hhi : n ≤ 852937666) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 852937666 [2, 6, 2, 36, 6, 12, 56, 12, 0, 4, 12, 64, 12, 16, 20, 50, 12, 46, 18, 36, 16, 8, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_852937667 {n : ℕ} (hlo : 852937667 ≤ n) (hhi : n ≤ 853287997) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 853287997 [4, 2, 0, 16, 32, 4, 0, 18, 14, 10, 6, 26, 40, 8, 12, 20, 4, 0, 22, 4, 28, 38, 10, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_853287998 {n : ℕ} (hlo : 853287998 ≤ n) (hhi : n ≤ 853638377) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 853638377 [2, 12, 32, 0, 24, 12, 6, 44, 4, 8, 10, 20, 2, 4, 6, 26, 16, 2, 0, 34, 28, 22, 78, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_853638378 {n : ℕ} (hlo : 853638378 ≤ n) (hhi : n ≤ 853784421) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 853784421 [4, 10, 4, 2, 18, 6, 46, 14, 0, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro n hlo hhi
  by_cases h842114025 : n ≤ 842462048
  · exact covered_842114025 (by omega) h842114025
  by_cases h842462049 : n ≤ 842810257
  · exact covered_842462049 (by omega) h842462049
  by_cases h842810258 : n ≤ 843158504
  · exact covered_842810258 (by omega) h842810258
  by_cases h843158505 : n ≤ 843506821
  · exact covered_843158505 (by omega) h843158505
  by_cases h843506822 : n ≤ 843855070
  · exact covered_843506822 (by omega) h843506822
  by_cases h843855071 : n ≤ 844203421
  · exact covered_843855071 (by omega) h843855071
  by_cases h844203422 : n ≤ 844551902
  · exact covered_844203422 (by omega) h844203422
  by_cases h844551903 : n ≤ 844900420
  · exact covered_844551903 (by omega) h844551903
  by_cases h844900421 : n ≤ 845249125
  · exact covered_844900421 (by omega) h844900421
  by_cases h845249126 : n ≤ 845597836
  · exact covered_845249126 (by omega) h845249126
  by_cases h845597837 : n ≤ 845946676
  · exact covered_845597837 (by omega) h845597837
  by_cases h845946677 : n ≤ 846295511
  · exact covered_845946677 (by omega) h845946677
  by_cases h846295512 : n ≤ 846644458
  · exact covered_846295512 (by omega) h846295512
  by_cases h846644459 : n ≤ 846993505
  · exact covered_846644459 (by omega) h846644459
  by_cases h846993506 : n ≤ 847342609
  · exact covered_846993506 (by omega) h846993506
  by_cases h847342610 : n ≤ 847691774
  · exact covered_847342610 (by omega) h847342610
  by_cases h847691775 : n ≤ 848041007
  · exact covered_847691775 (by omega) h847691775
  by_cases h848041008 : n ≤ 848390255
  · exact covered_848041008 (by omega) h848041008
  by_cases h848390256 : n ≤ 848739577
  · exact covered_848390256 (by omega) h848390256
  by_cases h848739578 : n ≤ 849089080
  · exact covered_848739578 (by omega) h848739578
  by_cases h849089081 : n ≤ 849438602
  · exact covered_849089081 (by omega) h849089081
  by_cases h849438603 : n ≤ 849788137
  · exact covered_849438603 (by omega) h849438603
  by_cases h849788138 : n ≤ 850137773
  · exact covered_849788138 (by omega) h849788138
  by_cases h850137774 : n ≤ 850487527
  · exact covered_850137774 (by omega) h850137774
  by_cases h850487528 : n ≤ 850837303
  · exact covered_850487528 (by omega) h850487528
  by_cases h850837304 : n ≤ 851187208
  · exact covered_850837304 (by omega) h850837304
  by_cases h851187209 : n ≤ 851537146
  · exact covered_851187209 (by omega) h851187209
  by_cases h851537147 : n ≤ 851887168
  · exact covered_851537147 (by omega) h851537147
  by_cases h851887169 : n ≤ 852237290
  · exact covered_851887169 (by omega) h851887169
  by_cases h852237291 : n ≤ 852587455
  · exact covered_852237291 (by omega) h852237291
  by_cases h852587456 : n ≤ 852937666
  · exact covered_852587456 (by omega) h852587456
  by_cases h852937667 : n ≤ 853287997
  · exact covered_852937667 (by omega) h852937667
  by_cases h853287998 : n ≤ 853638377
  · exact covered_853287998 (by omega) h853287998
  exact covered_853638378 (by omega) hhi
