import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
# Prime windows from 773,821,090 through 785,009,555
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_773821090 {n : ℕ} (hlo : 773821090 ≤ n) (hhi : n ≤ 774154767) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 774154767 [2, 4, 10, 14, 22, 28, 28, 0, 50, 6, 0, 14, 12, 0, 28, 8, 0, 14, 30, 20, 28, 38, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_774154768 {n : ℕ} (hlo : 774154768 ≤ n) (hhi : n ≤ 774488473) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 774488473 [12, 12, 22, 26, 4, 0, 88, 16, 46, 6, 6, 18, 16, 32, 16, 2, 12, 32, 24, 4, 2, 20, 32, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_774488474 {n : ℕ} (hlo : 774488474 ≤ n) (hhi : n ≤ 774822316) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 774822316 [4, 4, 2, 6, 2, 0, 2, 24, 8, 38, 4, 0, 8, 4, 0, 12, 98, 18, 16, 20, 2, 0, 10, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_774822317 {n : ℕ} (hlo : 774822317 ≤ n) (hhi : n ≤ 775156161) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 775156161 [2, 12, 56, 0, 44, 46, 10, 30, 4, 52, 0, 20, 48, 22, 8, 34, 20, 24, 8, 10, 6, 2, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_775156162 {n : ℕ} (hlo : 775156162 ≤ n) (hhi : n ≤ 775490067) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 775490067 [12, 18, 4, 34, 10, 14, 12, 56, 16, 14, 0, 0, 30, 24, 78, 24, 10, 2, 4, 18, 44, 8, 56, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_775490068 {n : ℕ} (hlo : 775490068 ≤ n) (hhi : n ≤ 775824090) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 775824090 [62, 26, 4, 0, 10, 2, 10, 22, 0, 10, 20, 18, 22, 6, 62, 6, 4, 8, 4, 20, 2, 12, 26, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_775824091 {n : ℕ} (hlo : 775824091 ≤ n) (hhi : n ≤ 776158140) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 776158140 [30, 10, 30, 2, 24, 64, 16, 28, 28, 12, 82, 0, 6, 6, 26, 4, 12, 34, 8, 2, 12, 34, 2, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_776158141 {n : ℕ} (hlo : 776158141 ≤ n) (hhi : n ≤ 776492397) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 776492397 [0, 34, 4, 12, 2, 0, 8, 4, 12, 6, 16, 0, 8, 18, 6, 6, 30, 8, 8, 6, 16, 14, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_776492398 {n : ℕ} (hlo : 776492398 ≤ n) (hhi : n ≤ 776826652) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 776826652 [2, 8, 0, 16, 14, 48, 22, 2, 46, 2, 12, 40, 8, 10, 26, 4, 38, 0, 4, 0, 22, 2, 8, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_776826653 {n : ℕ} (hlo : 776826653 ≤ n) (hhi : n ≤ 777160948) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 777160948 [56, 10, 0, 10, 38, 0, 22, 8, 0, 12, 6, 30, 0, 6, 24, 4, 48, 32, 4, 8, 26, 18, 38, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_777160949 {n : ℕ} (hlo : 777160949 ≤ n) (hhi : n ≤ 777495387) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 777495387 [10, 8, 18, 2, 28, 18, 16, 8, 0, 0, 6, 10, 2, 18, 28, 0, 42, 4, 6, 28, 20, 2, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_777495388 {n : ℕ} (hlo : 777495388 ≤ n) (hhi : n ≤ 777829761) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 777829761 [18, 0, 2, 36, 16, 80, 46, 36, 26, 2, 10, 42, 12, 54, 20, 42, 12, 0, 52, 2, 6, 4, 2, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_777829762 {n : ℕ} (hlo : 777829762 ≤ n) (hhi : n ≤ 778164246) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 778164246 [20, 14, 10, 12, 8, 30, 44, 12, 22, 30, 28, 12, 72, 2, 10, 20, 28, 4, 2, 20, 26, 12, 40, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_778164247 {n : ℕ} (hlo : 778164247 ≤ n) (hhi : n ≤ 778498867) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 778498867 [12, 16, 22, 18, 14, 0, 16, 44, 48, 16, 38, 0, 4, 6, 24, 0, 8, 0, 4, 30, 14, 22, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_778498868 {n : ℕ} (hlo : 778498868 ≤ n) (hhi : n ≤ 778833522) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 778833522 [14, 4, 22, 34, 0, 8, 4, 6, 38, 90, 0, 8, 10, 36, 6, 6, 36, 10, 12, 28, 2, 12, 4, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_778833523 {n : ℕ} (hlo : 778833523 ≤ n) (hhi : n ≤ 779168212) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 779168212 [8, 40, 20, 24, 4, 10, 28, 32, 22, 36, 2, 16, 54, 8, 0, 22, 66, 4, 6, 32, 22, 14, 38, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_779168213 {n : ℕ} (hlo : 779168213 ≤ n) (hhi : n ≤ 779503033) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 779503033 [28, 20, 42, 14, 12, 8, 34, 36, 16, 30, 0, 30, 22, 2, 24, 12, 0, 6, 2, 8, 2, 20, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_779503034 {n : ℕ} (hlo : 779503034 ≤ n) (hhi : n ≤ 779837856) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 779837856 [16, 10, 2, 18, 22, 26, 42, 4, 50, 14, 28, 12, 54, 2, 40, 32, 24, 6, 2, 46, 26, 30, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_779837857 {n : ℕ} (hlo : 779837857 ≤ n) (hhi : n ≤ 780172762) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 780172762 [0, 112, 40, 28, 4, 78, 22, 16, 8, 0, 12, 26, 18, 0, 16, 8, 18, 20, 12, 4, 2, 26, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_780172763 {n : ℕ} (hlo : 780172763 ≤ n) (hhi : n ≤ 780507670) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 780507670 [22, 4, 64, 58, 16, 10, 2, 16, 22, 2, 52, 8, 34, 56, 36, 28, 48, 8, 8, 68, 46, 18, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_780507671 {n : ℕ} (hlo : 780507671 ≤ n) (hhi : n ≤ 780842671) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 780842671 [10, 2, 42, 14, 40, 64, 12, 14, 30, 18, 78, 64, 18, 2, 36, 22, 0, 28, 38, 14, 24, 20, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_780842672 {n : ℕ} (hlo : 780842672 ≤ n) (hhi : n ≤ 781177810) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 781177810 [16, 34, 44, 36, 4, 16, 8, 28, 22, 24, 8, 46, 14, 4, 2, 24, 4, 14, 8, 86, 10, 2, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_781177811 {n : ℕ} (hlo : 781177811 ≤ n) (hhi : n ≤ 781513044) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 781513044 [20, 30, 28, 28, 2, 4, 10, 16, 0, 10, 20, 0, 82, 0, 44, 0, 36, 12, 8, 8, 32, 2, 32, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_781513045 {n : ℕ} (hlo : 781513045 ≤ n) (hhi : n ≤ 781848370) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 781848370 [6, 4, 18, 8, 28, 18, 16, 10, 4, 10, 20, 24, 16, 8, 10, 14, 10, 28, 24, 2, 4, 12, 68, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_781848371 {n : ℕ} (hlo : 781848371 ≤ n) (hhi : n ≤ 782183752) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 782183752 [14, 28, 0, 8, 10, 12, 14, 16, 10, 0, 12, 20, 24, 18, 22, 0, 20, 2, 14, 32, 44, 18, 38, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_782183753 {n : ℕ} (hlo : 782183753 ≤ n) (hhi : n ≤ 782519311) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 782519311 [4, 10, 8, 4, 0, 2, 4, 0, 4, 48, 12, 16, 24, 2, 0, 0, 0, 20, 12, 2, 2, 28, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_782519312 {n : ℕ} (hlo : 782519312 ≤ n) (hhi : n ≤ 782854749) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 782854749 [10, 32, 4, 84, 50, 4, 18, 32, 6, 42, 12, 4, 6, 20, 52, 38, 54, 0, 40, 8, 6, 4, 6, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_782854750 {n : ℕ} (hlo : 782854750 ≤ n) (hhi : n ≤ 783190336) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 783190336 [26, 34, 2, 46, 16, 6, 20, 6, 8, 8, 10, 12, 30, 12, 0, 24, 6, 38, 8, 16, 14, 32, 62, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_783190337 {n : ℕ} (hlo : 783190337 ≤ n) (hhi : n ≤ 783526006) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 783526006 [16, 38, 28, 16, 16, 22, 18, 26, 16, 8, 10, 6, 20, 58, 8, 34, 0, 8, 40, 12, 16, 0, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_783526007 {n : ℕ} (hlo : 783526007 ≤ n) (hhi : n ≤ 783861748) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 783861748 [26, 22, 24, 14, 10, 28, 16, 0, 14, 66, 38, 12, 12, 12, 24, 16, 12, 4, 6, 14, 2, 14, 26, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_783861749 {n : ℕ} (hlo : 783861749 ≤ n) (hhi : n ≤ 784197600) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 784197600 [16, 4, 28, 2, 54, 4, 10, 22, 16, 10, 26, 10, 24, 0, 24, 8, 12, 18, 2, 2, 20, 2, 14, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_784197601 {n : ℕ} (hlo : 784197601 ≤ n) (hhi : n ≤ 784533529) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 784533529 [12, 22, 28, 6, 34, 2, 12, 20, 16, 6, 26, 6, 28, 2, 6, 10, 0, 8, 22, 26, 8, 14, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_784533530 {n : ℕ} (hlo : 784533530 ≤ n) (hhi : n ≤ 784869564) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 784869564 [8, 0, 8, 16, 36, 8, 4, 0, 4, 16, 12, 2, 16, 6, 6, 14, 4, 2, 10, 20, 6, 22, 36, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_784869565 {n : ℕ} (hlo : 784869565 ≤ n) (hhi : n ≤ 785009555) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 785009555 [18, 36, 50, 16, 12, 8, 4, 12, 4, 42] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases h773821090 : n ≤ 774154767
  · exact covered_773821090 (by omega) h773821090
  by_cases h774154768 : n ≤ 774488473
  · exact covered_774154768 (by omega) h774154768
  by_cases h774488474 : n ≤ 774822316
  · exact covered_774488474 (by omega) h774488474
  by_cases h774822317 : n ≤ 775156161
  · exact covered_774822317 (by omega) h774822317
  by_cases h775156162 : n ≤ 775490067
  · exact covered_775156162 (by omega) h775156162
  by_cases h775490068 : n ≤ 775824090
  · exact covered_775490068 (by omega) h775490068
  by_cases h775824091 : n ≤ 776158140
  · exact covered_775824091 (by omega) h775824091
  by_cases h776158141 : n ≤ 776492397
  · exact covered_776158141 (by omega) h776158141
  by_cases h776492398 : n ≤ 776826652
  · exact covered_776492398 (by omega) h776492398
  by_cases h776826653 : n ≤ 777160948
  · exact covered_776826653 (by omega) h776826653
  by_cases h777160949 : n ≤ 777495387
  · exact covered_777160949 (by omega) h777160949
  by_cases h777495388 : n ≤ 777829761
  · exact covered_777495388 (by omega) h777495388
  by_cases h777829762 : n ≤ 778164246
  · exact covered_777829762 (by omega) h777829762
  by_cases h778164247 : n ≤ 778498867
  · exact covered_778164247 (by omega) h778164247
  by_cases h778498868 : n ≤ 778833522
  · exact covered_778498868 (by omega) h778498868
  by_cases h778833523 : n ≤ 779168212
  · exact covered_778833523 (by omega) h778833523
  by_cases h779168213 : n ≤ 779503033
  · exact covered_779168213 (by omega) h779168213
  by_cases h779503034 : n ≤ 779837856
  · exact covered_779503034 (by omega) h779503034
  by_cases h779837857 : n ≤ 780172762
  · exact covered_779837857 (by omega) h779837857
  by_cases h780172763 : n ≤ 780507670
  · exact covered_780172763 (by omega) h780172763
  by_cases h780507671 : n ≤ 780842671
  · exact covered_780507671 (by omega) h780507671
  by_cases h780842672 : n ≤ 781177810
  · exact covered_780842672 (by omega) h780842672
  by_cases h781177811 : n ≤ 781513044
  · exact covered_781177811 (by omega) h781177811
  by_cases h781513045 : n ≤ 781848370
  · exact covered_781513045 (by omega) h781513045
  by_cases h781848371 : n ≤ 782183752
  · exact covered_781848371 (by omega) h781848371
  by_cases h782183753 : n ≤ 782519311
  · exact covered_782183753 (by omega) h782183753
  by_cases h782519312 : n ≤ 782854749
  · exact covered_782519312 (by omega) h782519312
  by_cases h782854750 : n ≤ 783190336
  · exact covered_782854750 (by omega) h782854750
  by_cases h783190337 : n ≤ 783526006
  · exact covered_783190337 (by omega) h783190337
  by_cases h783526007 : n ≤ 783861748
  · exact covered_783526007 (by omega) h783526007
  by_cases h783861749 : n ≤ 784197600
  · exact covered_783861749 (by omega) h783861749
  by_cases h784197601 : n ≤ 784533529
  · exact covered_784197601 (by omega) h784197601
  by_cases h784533530 : n ≤ 784869564
  · exact covered_784533530 (by omega) h784533530
  exact covered_784869565 (by omega) hhi
