import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-!
# Prime windows from 158,794,591 through 163,875,421
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_158794591 {n : ℕ} (hlo : 158794591 ≤ n) (hhi : n ≤ 158945707) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 158945707 [18, 2, 46, 6, 4, 16, 2, 4, 0, 4, 6, 6, 30, 16, 8, 4, 8, 4, 10, 6, 56, 2, 16, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_158945708 {n : ℕ} (hlo : 158945708 ≤ n) (hhi : n ≤ 159096817) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 159096817 [82, 0, 12, 68, 0, 8, 4, 10, 90, 10, 10, 6, 6, 2, 6, 0, 12, 12, 14, 6, 34, 26, 0, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_159096818 {n : ℕ} (hlo : 159096818 ≤ n) (hhi : n ≤ 159248041) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 159248041 [2, 38, 6, 14, 18, 28, 10, 10, 16, 14, 20, 4, 18, 8, 12, 0, 34, 2, 20, 20, 8, 20, 2, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_159248042 {n : ℕ} (hlo : 159248042 ≤ n) (hhi : n ≤ 159399364) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 159399364 [20, 2, 36, 8, 12, 10, 2, 4, 40, 4, 2, 10, 8, 34, 14, 16, 2, 4, 46, 2, 0, 22, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_159399365 {n : ℕ} (hlo : 159399365 ≤ n) (hhi : n ≤ 159550789) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 159550789 [10, 24, 6, 8, 18, 8, 10, 6, 4, 4, 0, 4, 6, 12, 2, 0, 4, 20, 14, 30, 2, 2, 14, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_159550790 {n : ℕ} (hlo : 159550790 ≤ n) (hhi : n ≤ 159702144) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 159702144 [40, 8, 20, 0, 32, 36, 4, 16, 2, 4, 0, 0, 20, 42, 118, 8, 12, 0, 54, 10, 38, 68, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_159702145 {n : ℕ} (hlo : 159702145 ≤ n) (hhi : n ≤ 159853623) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 159853623 [2, 8, 4, 2, 54, 14, 24, 22, 46, 14, 0, 12, 68, 34, 14, 12, 60, 24, 6, 8, 4, 0, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_159853624 {n : ℕ} (hlo : 159853624 ≤ n) (hhi : n ≤ 160005231) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 160005231 [38, 0, 10, 18, 4, 8, 0, 8, 16, 48, 18, 0, 34, 6, 8, 4, 14, 10, 22, 8, 0, 22, 24, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_160005232 {n : ℕ} (hlo : 160005232 ≤ n) (hhi : n ≤ 160156872) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 160156872 [20, 20, 4, 14, 58, 6, 10, 20, 16, 22, 14, 4, 2, 42, 6, 28, 2, 10, 10, 2, 30, 2, 22, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_160156873 {n : ℕ} (hlo : 160156873 ≤ n) (hhi : n ≤ 160308576) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 160308576 [2, 12, 6, 4, 44, 28, 4, 16, 18, 38, 6, 6, 2, 30, 6, 46, 14, 22, 2, 64, 2, 20, 6, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_160308577 {n : ℕ} (hlo : 160308577 ≤ n) (hhi : n ≤ 160460364) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 160460364 [36, 40, 20, 28, 10, 30, 2, 12, 2, 6, 6, 10, 12, 30, 2, 0, 4, 24, 22, 12, 40, 2, 36, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_160460365 {n : ℕ} (hlo : 160460365 ≤ n) (hhi : n ≤ 160612245) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 160612245 [48, 8, 0, 2, 22, 0, 10, 26, 12, 2, 32, 12, 6, 58, 0, 0, 32, 46, 2, 10, 8, 6, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_160612246 {n : ℕ} (hlo : 160612246 ≤ n) (hhi : n ≤ 160764105) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 160764105 [2, 24, 78, 2, 18, 14, 4, 0, 4, 86, 8, 0, 30, 106, 18, 8, 16, 42, 4, 20, 0, 4, 38, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_160764106 {n : ℕ} (hlo : 160764106 ≤ n) (hhi : n ≤ 160916131) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 160916131 [0, 4, 28, 2, 12, 10, 56, 12, 4, 20, 12, 12, 6, 8, 30, 12, 18, 6, 2, 20, 14, 2, 30, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_160916132 {n : ℕ} (hlo : 160916132 ≤ n) (hhi : n ≤ 161068209) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 161068209 [20, 26, 10, 18, 22, 16, 14, 10, 12, 46, 10, 2, 30, 40, 0, 14, 4, 6, 2, 4, 6, 20, 2, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_161068210 {n : ℕ} (hlo : 161068210 ≤ n) (hhi : n ≤ 161220312) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 161220312 [32, 8, 22, 56, 24, 4, 2, 46, 22, 76, 50, 22, 6, 24, 18, 0, 12, 6, 26, 8, 4, 8, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_161220313 {n : ℕ} (hlo : 161220313 ≤ n) (hhi : n ≤ 161372493) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 161372493 [2, 42, 46, 10, 16, 48, 2, 4, 0, 2, 6, 18, 50, 28, 0, 2, 18, 18, 12, 10, 14, 80, 18, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_161372494 {n : ℕ} (hlo : 161372494 ≤ n) (hhi : n ≤ 161524831) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 161524831 [0, 8, 26, 6, 16, 14, 10, 24, 4, 2, 0, 10, 8, 6, 0, 58, 2, 12, 30, 8, 26, 6, 4, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_161524832 {n : ℕ} (hlo : 161524832 ≤ n) (hhi : n ≤ 161677282) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 161677282 [22, 8, 6, 0, 14, 10, 10, 0, 4, 10, 8, 0, 14, 6, 22, 8, 0, 36, 4, 4, 6, 10, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_161677283 {n : ℕ} (hlo : 161677283 ≤ n) (hhi : n ≤ 161829679) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 161829679 [4, 6, 26, 0, 88, 40, 8, 16, 0, 44, 6, 12, 4, 56, 0, 0, 4, 18, 20, 0, 2, 44, 34, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_161829680 {n : ℕ} (hlo : 161829680 ≤ n) (hhi : n ≤ 161982163) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 161982163 [22, 42, 8, 58, 4, 28, 10, 0, 14, 22, 10, 32, 0, 10, 8, 36, 6, 28, 12, 20, 10, 48, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_161982164 {n : ℕ} (hlo : 161982164 ≤ n) (hhi : n ≤ 162134743) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 162134743 [10, 48, 8, 36, 4, 14, 12, 14, 6, 4, 4, 4, 24, 18, 12, 12, 8, 0, 0, 6, 14, 34, 54, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_162134744 {n : ℕ} (hlo : 162134744 ≤ n) (hhi : n ≤ 162287344) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 162287344 [16, 6, 80, 16, 58, 10, 4, 16, 16, 24, 4, 42, 0, 12, 10, 8, 22, 24, 32, 24, 14, 10, 50, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_162287345 {n : ℕ} (hlo : 162287345 ≤ n) (hhi : n ≤ 162440101) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 162440101 [16, 0, 16, 40, 8, 6, 20, 10, 22, 6, 2, 20, 16, 32, 4, 8, 4, 24, 26, 6, 14, 8, 20, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_162440102 {n : ℕ} (hlo : 162440102 ≤ n) (hhi : n ≤ 162592872) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 162592872 [14, 32, 8, 18, 70, 8, 28, 0, 4, 26, 4, 0, 36, 14, 0, 16, 48, 2, 10, 46, 20, 12, 8, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_162592873 {n : ℕ} (hlo : 162592873 ≤ n) (hhi : n ≤ 162745764) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 162745764 [2, 12, 4, 4, 8, 12, 14, 12, 4, 8, 0, 6, 24, 30, 6, 42, 0, 16, 86, 0, 14, 22, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_162745765 {n : ℕ} (hlo : 162745765 ≤ n) (hhi : n ≤ 162898648) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 162898648 [8, 8, 50, 32, 4, 10, 12, 22, 10, 80, 6, 6, 22, 32, 12, 18, 46, 2, 0, 12, 44, 16, 18, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_162898649 {n : ℕ} (hlo : 162898649 ≤ n) (hhi : n ≤ 163051630) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 163051630 [40, 8, 8, 26, 22, 40, 18, 26, 52, 6, 8, 8, 48, 4, 2, 4, 30, 0, 30, 8, 8, 22, 38, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_163051631 {n : ℕ} (hlo : 163051631 ≤ n) (hhi : n ≤ 163204761) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 163204761 [2, 2, 4, 4, 14, 4, 22, 16, 4, 12, 52, 4, 12, 0, 12, 6, 20, 28, 24, 4, 24, 10, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_163204762 {n : ℕ} (hlo : 163204762 ≤ n) (hhi : n ≤ 163357977) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 163357977 [2, 0, 10, 8, 0, 28, 2, 16, 64, 10, 12, 6, 0, 0, 0, 22, 26, 10, 2, 2, 2, 12, 32, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_163357978 {n : ℕ} (hlo : 163357978 ≤ n) (hhi : n ≤ 163511218) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 163511218 [18, 32, 16, 10, 2, 0, 40, 44, 12, 20, 0, 4, 6, 18, 20, 42, 12, 0, 4, 14, 38, 2, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_163511219 {n : ℕ} (hlo : 163511219 ≤ n) (hhi : n ≤ 163664497) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 163664497 [8, 94, 2, 16, 4, 2, 34, 0, 22, 14, 40, 38, 6, 0, 30, 4, 8, 22, 2, 68, 0, 10, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_163664498 {n : ℕ} (hlo : 163664498 ≤ n) (hhi : n ≤ 163817880) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 163817880 [8, 10, 26, 2, 0, 14, 54, 2, 4, 34, 0, 4, 2, 22, 12, 14, 12, 18, 0, 0, 4, 24, 26, 82] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_163817881 {n : ℕ} (hlo : 163817881 ≤ n) (hhi : n ≤ 163875421) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 163875421 [42, 10, 0, 0, 16, 20, 10, 16, 18] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h158794591 : n ≤ 158945707
  · exact covered_158794591 (by omega) h158794591
  by_cases h158945708 : n ≤ 159096817
  · exact covered_158945708 (by omega) h158945708
  by_cases h159096818 : n ≤ 159248041
  · exact covered_159096818 (by omega) h159096818
  by_cases h159248042 : n ≤ 159399364
  · exact covered_159248042 (by omega) h159248042
  by_cases h159399365 : n ≤ 159550789
  · exact covered_159399365 (by omega) h159399365
  by_cases h159550790 : n ≤ 159702144
  · exact covered_159550790 (by omega) h159550790
  by_cases h159702145 : n ≤ 159853623
  · exact covered_159702145 (by omega) h159702145
  by_cases h159853624 : n ≤ 160005231
  · exact covered_159853624 (by omega) h159853624
  by_cases h160005232 : n ≤ 160156872
  · exact covered_160005232 (by omega) h160005232
  by_cases h160156873 : n ≤ 160308576
  · exact covered_160156873 (by omega) h160156873
  by_cases h160308577 : n ≤ 160460364
  · exact covered_160308577 (by omega) h160308577
  by_cases h160460365 : n ≤ 160612245
  · exact covered_160460365 (by omega) h160460365
  by_cases h160612246 : n ≤ 160764105
  · exact covered_160612246 (by omega) h160612246
  by_cases h160764106 : n ≤ 160916131
  · exact covered_160764106 (by omega) h160764106
  by_cases h160916132 : n ≤ 161068209
  · exact covered_160916132 (by omega) h160916132
  by_cases h161068210 : n ≤ 161220312
  · exact covered_161068210 (by omega) h161068210
  by_cases h161220313 : n ≤ 161372493
  · exact covered_161220313 (by omega) h161220313
  by_cases h161372494 : n ≤ 161524831
  · exact covered_161372494 (by omega) h161372494
  by_cases h161524832 : n ≤ 161677282
  · exact covered_161524832 (by omega) h161524832
  by_cases h161677283 : n ≤ 161829679
  · exact covered_161677283 (by omega) h161677283
  by_cases h161829680 : n ≤ 161982163
  · exact covered_161829680 (by omega) h161829680
  by_cases h161982164 : n ≤ 162134743
  · exact covered_161982164 (by omega) h161982164
  by_cases h162134744 : n ≤ 162287344
  · exact covered_162134744 (by omega) h162134744
  by_cases h162287345 : n ≤ 162440101
  · exact covered_162287345 (by omega) h162287345
  by_cases h162440102 : n ≤ 162592872
  · exact covered_162440102 (by omega) h162440102
  by_cases h162592873 : n ≤ 162745764
  · exact covered_162592873 (by omega) h162592873
  by_cases h162745765 : n ≤ 162898648
  · exact covered_162745765 (by omega) h162745765
  by_cases h162898649 : n ≤ 163051630
  · exact covered_162898649 (by omega) h162898649
  by_cases h163051631 : n ≤ 163204761
  · exact covered_163051631 (by omega) h163051631
  by_cases h163204762 : n ≤ 163357977
  · exact covered_163204762 (by omega) h163204762
  by_cases h163357978 : n ≤ 163511218
  · exact covered_163357978 (by omega) h163357978
  by_cases h163511219 : n ≤ 163664497
  · exact covered_163511219 (by omega) h163511219
  by_cases h163664498 : n ≤ 163817880
  · exact covered_163664498 (by omega) h163664498
  exact covered_163817881 (by omega) hhi
