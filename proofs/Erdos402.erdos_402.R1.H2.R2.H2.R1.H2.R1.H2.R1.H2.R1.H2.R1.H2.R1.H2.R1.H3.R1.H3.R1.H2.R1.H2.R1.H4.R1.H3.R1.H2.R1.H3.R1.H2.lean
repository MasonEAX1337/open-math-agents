import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1

/-!
# Prime windows from 796,264,190 through 807,599,108
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_796264190 {n : ℕ} (hlo : 796264190 ≤ n) (hhi : n ≤ 796602627) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 796602627 [10, 12, 16, 8, 24, 26, 4, 4, 62, 46, 18, 40, 4, 20, 12, 6, 18, 6, 4, 8, 42, 6, 12, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_796602628 {n : ℕ} (hlo : 796602628 ≤ n) (hhi : n ≤ 796941156) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 796941156 [6, 26, 62, 16, 6, 22, 14, 20, 16, 0, 14, 22, 46, 18, 8, 12, 44, 40, 14, 0, 0, 10, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_796941157 {n : ℕ} (hlo : 796941157 ≤ n) (hhi : n ≤ 797279775) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 797279775 [74, 12, 14, 22, 0, 10, 50, 16, 2, 0, 14, 0, 2, 28, 16, 26, 40, 0, 12, 2, 4, 18, 2, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_797279776 {n : ℕ} (hlo : 797279776 ≤ n) (hhi : n ≤ 797618428) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 797618428 [8, 8, 20, 0, 28, 6, 10, 20, 12, 64, 2, 28, 0, 14, 88, 14, 4, 20, 24, 40, 20, 4, 8, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_797618429 {n : ℕ} (hlo : 797618429 ≤ n) (hhi : n ≤ 797957185) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 797957185 [26, 4, 12, 46, 6, 2, 16, 2, 48, 4, 52, 14, 42, 2, 4, 24, 14, 4, 0, 36, 6, 2, 4, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_797957186 {n : ℕ} (hlo : 797957186 ≤ n) (hhi : n ≤ 798295941) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 798295941 [10, 0, 8, 22, 60, 10, 32, 4, 50, 24, 52, 10, 28, 32, 18, 0, 16, 0, 20, 40, 12, 14, 60, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_798295942 {n : ℕ} (hlo : 798295942 ≤ n) (hhi : n ≤ 798634819) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 798634819 [0, 28, 14, 18, 8, 32, 22, 16, 10, 34, 8, 6, 8, 10, 18, 4, 48, 2, 16, 12, 26, 12, 64, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_798634820 {n : ℕ} (hlo : 798634820 ≤ n) (hhi : n ≤ 798973807) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 798973807 [8, 14, 2, 2, 8, 4, 14, 4, 26, 30, 22, 4, 16, 14, 24, 16, 6, 8, 34, 14, 58, 36, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_798973808 {n : ℕ} (hlo : 798973808 ≤ n) (hhi : n ≤ 799312788) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 799312788 [2, 88, 0, 8, 68, 20, 8, 6, 26, 100, 28, 0, 26, 0, 2, 0, 44, 6, 0, 0, 0, 22, 2, 74] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_799312789 {n : ℕ} (hlo : 799312789 ≤ n) (hhi : n ≤ 799651921) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 799651921 [6, 2, 50, 28, 14, 26, 6, 12, 38, 6, 28, 14, 18, 2, 36, 0, 6, 4, 6, 0, 14, 16, 20, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_799651922 {n : ℕ} (hlo : 799651922 ≤ n) (hhi : n ≤ 799991104) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 799991104 [26, 14, 56, 50, 4, 20, 0, 24, 2, 34, 18, 26, 4, 22, 30, 0, 0, 0, 4, 6, 30, 8, 0, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_799991105 {n : ℕ} (hlo : 799991105 ≤ n) (hhi : n ≤ 800330335) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 800330335 [2, 2, 14, 8, 4, 48, 20, 64, 0, 8, 4, 52, 28, 0, 34, 10, 92, 22, 14, 12, 18, 0, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_800330336 {n : ℕ} (hlo : 800330336 ≤ n) (hhi : n ≤ 800669697) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 800669697 [2, 34, 0, 20, 20, 16, 8, 14, 10, 42, 10, 10, 4, 68, 10, 20, 10, 2, 10, 2, 16, 0, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_800669698 {n : ℕ} (hlo : 800669698 ≤ n) (hhi : n ≤ 801009138) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 801009138 [8, 18, 32, 10, 0, 38, 16, 14, 28, 6, 46, 8, 0, 32, 0, 12, 12, 6, 6, 4, 0, 8, 16, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_801009139 {n : ℕ} (hlo : 801009139 ≤ n) (hhi : n ≤ 801348625) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 801348625 [30, 2, 10, 6, 14, 2, 38, 22, 40, 6, 34, 16, 10, 16, 4, 4, 38, 18, 22, 8, 0, 6, 6, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_801348626 {n : ℕ} (hlo : 801348626 ≤ n) (hhi : n ≤ 801688101) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 801688101 [14, 8, 40, 30, 16, 6, 20, 76, 64, 12, 82, 2, 12, 20, 46, 6, 0, 32, 16, 2, 0, 22, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_801688102 {n : ℕ} (hlo : 801688102 ≤ n) (hhi : n ≤ 802027630) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 802027630 [6, 44, 2, 76, 2, 0, 20, 24, 14, 82, 4, 94, 12, 4, 22, 6, 42, 36, 4, 0, 18, 12, 18, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_802027631 {n : ℕ} (hlo : 802027631 ≤ n) (hhi : n ≤ 802367305) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 802367305 [10, 20, 6, 20, 34, 20, 30, 0, 2, 0, 34, 8, 6, 28, 20, 12, 0, 50, 0, 16, 6, 12, 38, 66] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_802367306 {n : ℕ} (hlo : 802367306 ≤ n) (hhi : n ≤ 802707031) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 802707031 [8, 20, 20, 8, 44, 28, 30, 0, 8, 64, 6, 50, 4, 10, 16, 6, 8, 6, 22, 44, 30, 24, 12, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_802707032 {n : ℕ} (hlo : 802707032 ≤ n) (hhi : n ≤ 803046906) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 803046906 [14, 2, 8, 4, 2, 6, 20, 30, 10, 20, 12, 10, 22, 8, 28, 30, 24, 2, 34, 12, 6, 18, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_803046907 {n : ℕ} (hlo : 803046907 ≤ n) (hhi : n ≤ 803386833) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 803386833 [14, 86, 2, 2, 20, 8, 24, 10, 34, 18, 2, 0, 8, 0, 32, 14, 0, 18, 0, 6, 16, 42, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_803386834 {n : ℕ} (hlo : 803386834 ≤ n) (hhi : n ≤ 803726850) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 803726850 [0, 4, 2, 20, 8, 0, 10, 34, 20, 16, 18, 68, 0, 10, 14, 20, 0, 10, 14, 10, 12, 14, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_803726851 {n : ℕ} (hlo : 803726851 ≤ n) (hhi : n ≤ 804066877) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 804066877 [12, 8, 34, 32, 0, 26, 44, 34, 22, 30, 4, 20, 4, 18, 68, 8, 46, 6, 0, 2, 0, 22, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_804066878 {n : ℕ} (hlo : 804066878 ≤ n) (hhi : n ≤ 804406968) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 804406968 [26, 8, 4, 8, 62, 36, 22, 28, 8, 18, 22, 20, 34, 0, 10, 0, 10, 26, 58, 20, 18, 6, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_804406969 {n : ℕ} (hlo : 804406969 ≤ n) (hhi : n ≤ 804747195) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 804747195 [0, 82, 20, 8, 0, 20, 8, 6, 20, 36, 4, 4, 32, 4, 16, 24, 8, 0, 0, 0, 12, 12, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_804747196 {n : ℕ} (hlo : 804747196 ≤ n) (hhi : n ≤ 805087443) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 805087443 [12, 20, 10, 0, 28, 30, 2, 72, 14, 12, 8, 6, 16, 4, 2, 6, 20, 4, 0, 24, 42, 20, 28, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_805087444 {n : ℕ} (hlo : 805087444 ≤ n) (hhi : n ≤ 805427757) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 805427757 [30, 20, 56, 52, 2, 6, 16, 20, 66, 10, 26, 6, 2, 6, 10, 0, 0, 0, 6, 12, 0, 88, 14, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_805427758 {n : ℕ} (hlo : 805427758 ≤ n) (hhi : n ≤ 805768242) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 805768242 [2, 2, 6, 22, 42, 4, 0, 30, 4, 4, 10, 2, 4, 6, 4, 6, 10, 12, 26, 16, 26, 6, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_805768243 {n : ℕ} (hlo : 805768243 ≤ n) (hhi : n ≤ 806108716) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 806108716 [32, 0, 10, 6, 20, 8, 34, 14, 6, 4, 10, 50, 10, 12, 28, 60, 4, 18, 6, 0, 0, 14, 76, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_806108717 {n : ℕ} (hlo : 806108717 ≤ n) (hhi : n ≤ 806449284) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 806449284 [16, 24, 8, 4, 0, 2, 20, 10, 4, 4, 46, 10, 42, 16, 20, 36, 18, 20, 4, 24, 14, 6, 24, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_806449285 {n : ℕ} (hlo : 806449285 ≤ n) (hhi : n ≤ 806789886) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 806789886 [12, 16, 38, 14, 6, 4, 50, 8, 4, 22, 16, 10, 30, 20, 16, 24, 26, 24, 42, 6, 28, 14, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_806789887 {n : ℕ} (hlo : 806789887 ≤ n) (hhi : n ≤ 807130557) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 807130557 [6, 46, 6, 50, 8, 16, 50, 62, 10, 6, 2, 0, 4, 10, 34, 0, 4, 12, 24, 14, 18, 22, 42, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_807130558 {n : ℕ} (hlo : 807130558 ≤ n) (hhi : n ≤ 807471298) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 807471298 [2, 12, 2, 16, 0, 4, 24, 4, 10, 4, 18, 14, 12, 4, 40, 28, 26, 40, 42, 66, 44, 30, 4, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_807471299 {n : ℕ} (hlo : 807471299 ≤ n) (hhi : n ≤ 807599108) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 807599108 [20, 4, 0, 16, 26, 32, 6, 0, 44] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro n hlo hhi
  by_cases h796264190 : n ≤ 796602627
  · exact covered_796264190 (by omega) h796264190
  by_cases h796602628 : n ≤ 796941156
  · exact covered_796602628 (by omega) h796602628
  by_cases h796941157 : n ≤ 797279775
  · exact covered_796941157 (by omega) h796941157
  by_cases h797279776 : n ≤ 797618428
  · exact covered_797279776 (by omega) h797279776
  by_cases h797618429 : n ≤ 797957185
  · exact covered_797618429 (by omega) h797618429
  by_cases h797957186 : n ≤ 798295941
  · exact covered_797957186 (by omega) h797957186
  by_cases h798295942 : n ≤ 798634819
  · exact covered_798295942 (by omega) h798295942
  by_cases h798634820 : n ≤ 798973807
  · exact covered_798634820 (by omega) h798634820
  by_cases h798973808 : n ≤ 799312788
  · exact covered_798973808 (by omega) h798973808
  by_cases h799312789 : n ≤ 799651921
  · exact covered_799312789 (by omega) h799312789
  by_cases h799651922 : n ≤ 799991104
  · exact covered_799651922 (by omega) h799651922
  by_cases h799991105 : n ≤ 800330335
  · exact covered_799991105 (by omega) h799991105
  by_cases h800330336 : n ≤ 800669697
  · exact covered_800330336 (by omega) h800330336
  by_cases h800669698 : n ≤ 801009138
  · exact covered_800669698 (by omega) h800669698
  by_cases h801009139 : n ≤ 801348625
  · exact covered_801009139 (by omega) h801009139
  by_cases h801348626 : n ≤ 801688101
  · exact covered_801348626 (by omega) h801348626
  by_cases h801688102 : n ≤ 802027630
  · exact covered_801688102 (by omega) h801688102
  by_cases h802027631 : n ≤ 802367305
  · exact covered_802027631 (by omega) h802027631
  by_cases h802367306 : n ≤ 802707031
  · exact covered_802367306 (by omega) h802367306
  by_cases h802707032 : n ≤ 803046906
  · exact covered_802707032 (by omega) h802707032
  by_cases h803046907 : n ≤ 803386833
  · exact covered_803046907 (by omega) h803046907
  by_cases h803386834 : n ≤ 803726850
  · exact covered_803386834 (by omega) h803386834
  by_cases h803726851 : n ≤ 804066877
  · exact covered_803726851 (by omega) h803726851
  by_cases h804066878 : n ≤ 804406968
  · exact covered_804066878 (by omega) h804066878
  by_cases h804406969 : n ≤ 804747195
  · exact covered_804406969 (by omega) h804406969
  by_cases h804747196 : n ≤ 805087443
  · exact covered_804747196 (by omega) h804747196
  by_cases h805087444 : n ≤ 805427757
  · exact covered_805087444 (by omega) h805087444
  by_cases h805427758 : n ≤ 805768242
  · exact covered_805427758 (by omega) h805427758
  by_cases h805768243 : n ≤ 806108716
  · exact covered_805768243 (by omega) h805768243
  by_cases h806108717 : n ≤ 806449284
  · exact covered_806108717 (by omega) h806108717
  by_cases h806449285 : n ≤ 806789886
  · exact covered_806449285 (by omega) h806449285
  by_cases h806789887 : n ≤ 807130557
  · exact covered_806789887 (by omega) h806789887
  by_cases h807130558 : n ≤ 807471298
  · exact covered_807130558 (by omega) h807130558
  exact covered_807471299 (by omega) hhi
