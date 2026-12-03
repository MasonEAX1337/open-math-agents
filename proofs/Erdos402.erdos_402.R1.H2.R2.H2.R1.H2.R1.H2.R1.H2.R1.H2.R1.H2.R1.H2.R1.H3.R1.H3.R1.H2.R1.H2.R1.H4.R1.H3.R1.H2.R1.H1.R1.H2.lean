import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
# Prime windows from 729,896,986 through 740,750,548
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_729896986 {n : ℕ} (hlo : 729896986 ≤ n) (hhi : n ≤ 730221003) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 730221003 [8, 48, 0, 22, 14, 24, 10, 18, 70, 2, 18, 8, 2, 10, 94, 10, 0, 52, 4, 14, 28, 0, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_730221004 {n : ℕ} (hlo : 730221004 ≤ n) (hhi : n ≤ 730545015) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 730545015 [78, 2, 54, 18, 4, 4, 36, 14, 38, 52, 78, 76, 30, 22, 22, 24, 8, 0, 8, 16, 12, 16, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_730545016 {n : ℕ} (hlo : 730545016 ≤ n) (hhi : n ≤ 730869116) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 730869116 [0, 0, 32, 6, 52, 14, 14, 10, 12, 94, 2, 0, 38, 48, 56, 42, 14, 30, 56, 12, 8, 24, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_730869117 {n : ℕ} (hlo : 730869117 ≤ n) (hhi : n ≤ 731193276) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 731193276 [24, 58, 20, 22, 12, 8, 8, 20, 26, 20, 68, 10, 2, 10, 22, 62, 6, 50, 42, 62, 0, 0, 40, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_731193277 {n : ℕ} (hlo : 731193277 ≤ n) (hhi : n ≤ 731517683) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 731517683 [0, 8, 10, 2, 0, 12, 10, 0, 4, 8, 2, 24, 34, 26, 16, 6, 16, 8, 12, 14, 0, 28, 14, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_731517684 {n : ℕ} (hlo : 731517684 ≤ n) (hhi : n ≤ 731842133) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 731842133 [0, 18, 16, 0, 42, 4, 20, 20, 6, 2, 10, 44, 8, 10, 4, 34, 20, 4, 0, 14, 22, 2, 12, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_731842134 {n : ℕ} (hlo : 731842134 ≤ n) (hhi : n ≤ 732166611) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 732166611 [18, 4, 20, 78, 4, 22, 12, 10, 0, 22, 2, 2, 20, 2, 12, 28, 14, 0, 50, 4, 0, 54, 16, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_732166612 {n : ℕ} (hlo : 732166612 ≤ n) (hhi : n ≤ 732491112) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 732491112 [30, 60, 12, 2, 36, 48, 28, 6, 38, 32, 2, 34, 2, 14, 10, 30, 2, 24, 14, 24, 22, 24, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_732491113 {n : ℕ} (hlo : 732491113 ≤ n) (hhi : n ≤ 732815766) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 732815766 [24, 0, 30, 12, 0, 4, 24, 2, 16, 26, 18, 2, 2, 0, 10, 26, 0, 38, 42, 14, 0, 52, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_732815767 {n : ℕ} (hlo : 732815767 ≤ n) (hhi : n ≤ 733140410) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 733140410 [0, 42, 12, 36, 18, 20, 38, 16, 14, 12, 10, 32, 6, 4, 24, 28, 56, 16, 12, 40, 2, 48, 0, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_733140411 {n : ℕ} (hlo : 733140411 ≤ n) (hhi : n ≤ 733465172) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 733465172 [22, 14, 12, 10, 36, 16, 26, 14, 6, 26, 14, 14, 34, 44, 46, 4, 12, 2, 12, 20, 4, 6, 14, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_733465173 {n : ℕ} (hlo : 733465173 ≤ n) (hhi : n ≤ 733789994) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 733789994 [16, 0, 14, 36, 24, 20, 20, 2, 12, 8, 26, 22, 8, 8, 28, 52, 28, 4, 10, 36, 16, 46, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_733789995 {n : ℕ} (hlo : 733789995 ≤ n) (hhi : n ≤ 734114876) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 734114876 [0, 6, 70, 6, 60, 58, 6, 2, 8, 32, 26, 40, 0, 52, 34, 10, 0, 4, 2, 30, 4, 12, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_734114877 {n : ℕ} (hlo : 734114877 ≤ n) (hhi : n ≤ 734439854) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 734439854 [36, 4, 2, 0, 6, 0, 44, 8, 26, 4, 8, 12, 4, 8, 28, 24, 14, 34, 6, 44, 76, 8, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_734439855 {n : ℕ} (hlo : 734439855 ≤ n) (hhi : n ≤ 734764890) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 734764890 [18, 30, 4, 0, 2, 20, 30, 16, 6, 32, 50, 14, 10, 56, 24, 2, 22, 6, 16, 2, 40, 12, 14, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_734764891 {n : ℕ} (hlo : 734764891 ≤ n) (hhi : n ≤ 735090066) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 735090066 [14, 16, 24, 0, 12, 28, 12, 28, 8, 2, 0, 10, 26, 32, 6, 10, 2, 10, 6, 2, 10, 36, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_735090067 {n : ℕ} (hlo : 735090067 ≤ n) (hhi : n ≤ 735415215) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 735415215 [0, 24, 14, 16, 24, 8, 32, 10, 12, 50, 52, 8, 18, 54, 4, 14, 0, 16, 2, 48, 2, 30, 62, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_735415216 {n : ℕ} (hlo : 735415216 ≤ n) (hhi : n ≤ 735740517) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 735740517 [8, 0, 12, 34, 44, 2, 6, 4, 2, 20, 8, 6, 58, 34, 4, 10, 2, 0, 8, 6, 8, 26, 30, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_735740518 {n : ℕ} (hlo : 735740518 ≤ n) (hhi : n ≤ 736065825) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 736065825 [32, 6, 18, 28, 54, 22, 12, 2, 10, 2, 74, 8, 12, 10, 30, 10, 20, 6, 10, 14, 42, 4, 8, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_736065826 {n : ℕ} (hlo : 736065826 ≤ n) (hhi : n ≤ 736391303) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 736391303 [20, 16, 18, 44, 22, 4, 2, 12, 10, 2, 2, 38, 2, 8, 0, 8, 0, 10, 28, 14, 10, 0, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_736391304 {n : ℕ} (hlo : 736391304 ≤ n) (hhi : n ≤ 736716767) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 736716767 [18, 30, 12, 0, 0, 42, 4, 6, 20, 20, 40, 6, 8, 54, 40, 76, 8, 6, 28, 2, 4, 12, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_736716768 {n : ℕ} (hlo : 736716768 ≤ n) (hhi : n ≤ 737042336) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 737042336 [4, 12, 14, 18, 10, 22, 2, 18, 44, 4, 6, 52, 42, 6, 34, 8, 16, 0, 2, 10, 18, 24, 18, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_737042337 {n : ℕ} (hlo : 737042337 ≤ n) (hhi : n ≤ 737368002) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 737368002 [0, 12, 12, 18, 34, 2, 28, 2, 6, 10, 12, 8, 52, 20, 24, 2, 54, 10, 10, 8, 4, 8, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_737368003 {n : ℕ} (hlo : 737368003 ≤ n) (hhi : n ≤ 737693669) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 737693669 [24, 48, 44, 16, 6, 8, 2, 4, 26, 8, 8, 14, 2, 56, 28, 10, 46, 10, 4, 28, 10, 60, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_737693670 {n : ℕ} (hlo : 737693670 ≤ n) (hhi : n ≤ 738019412) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 738019412 [22, 78, 26, 22, 36, 8, 20, 4, 30, 10, 54, 4, 14, 8, 4, 0, 2, 40, 0, 26, 6, 22, 0, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_738019413 {n : ℕ} (hlo : 738019413 ≤ n) (hhi : n ≤ 738345311) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 738345311 [22, 0, 8, 0, 10, 16, 0, 52, 6, 4, 30, 2, 10, 16, 14, 6, 2, 30, 2, 18, 2, 38, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_738345312 {n : ℕ} (hlo : 738345312 ≤ n) (hhi : n ≤ 738671166) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 738671166 [46, 8, 48, 22, 56, 12, 40, 24, 28, 18, 10, 20, 54, 18, 10, 10, 8, 6, 26, 6, 10, 48, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_738671167 {n : ℕ} (hlo : 738671167 ≤ n) (hhi : n ≤ 738997137) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 738997137 [24, 0, 6, 24, 6, 16, 42, 2, 34, 30, 2, 44, 2, 12, 22, 44, 4, 6, 20, 16, 16, 6, 32, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_738997138 {n : ℕ} (hlo : 738997138 ≤ n) (hhi : n ≤ 739323131) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 739323131 [14, 46, 0, 30, 78, 20, 4, 20, 38, 8, 18, 10, 14, 0, 40, 54, 14, 4, 60, 2, 6, 28, 6, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_739323132 {n : ℕ} (hlo : 739323132 ≤ n) (hhi : n ≤ 739649265) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 739649265 [12, 24, 0, 10, 12, 2, 24, 4, 8, 62, 2, 20, 48, 50, 10, 10, 4, 36, 26, 10, 24, 2, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_739649266 {n : ℕ} (hlo : 739649266 ≤ n) (hhi : n ≤ 739975503) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 739975503 [0, 6, 44, 16, 0, 12, 20, 2, 10, 8, 26, 14, 14, 18, 4, 24, 22, 2, 0, 2, 30, 4, 16, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_739975504 {n : ℕ} (hlo : 739975504 ≤ n) (hhi : n ≤ 740301789) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 740301789 [20, 22, 6, 18, 30, 38, 42, 4, 2, 32, 14, 24, 10, 24, 0, 14, 0, 4, 22, 10, 14, 0, 36, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_740301790 {n : ℕ} (hlo : 740301790 ≤ n) (hhi : n ≤ 740628152) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 740628152 [2, 0, 10, 18, 18, 8, 6, 62, 4, 26, 2, 8, 0, 4, 14, 48, 50, 48, 8, 34, 4, 0, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_740628153 {n : ℕ} (hlo : 740628153 ≤ n) (hhi : n ≤ 740750548) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 740750548 [6, 16, 42, 0, 32, 18, 38, 2, 6] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h729896986 : n ≤ 730221003
  · exact covered_729896986 (by omega) h729896986
  by_cases h730221004 : n ≤ 730545015
  · exact covered_730221004 (by omega) h730221004
  by_cases h730545016 : n ≤ 730869116
  · exact covered_730545016 (by omega) h730545016
  by_cases h730869117 : n ≤ 731193276
  · exact covered_730869117 (by omega) h730869117
  by_cases h731193277 : n ≤ 731517683
  · exact covered_731193277 (by omega) h731193277
  by_cases h731517684 : n ≤ 731842133
  · exact covered_731517684 (by omega) h731517684
  by_cases h731842134 : n ≤ 732166611
  · exact covered_731842134 (by omega) h731842134
  by_cases h732166612 : n ≤ 732491112
  · exact covered_732166612 (by omega) h732166612
  by_cases h732491113 : n ≤ 732815766
  · exact covered_732491113 (by omega) h732491113
  by_cases h732815767 : n ≤ 733140410
  · exact covered_732815767 (by omega) h732815767
  by_cases h733140411 : n ≤ 733465172
  · exact covered_733140411 (by omega) h733140411
  by_cases h733465173 : n ≤ 733789994
  · exact covered_733465173 (by omega) h733465173
  by_cases h733789995 : n ≤ 734114876
  · exact covered_733789995 (by omega) h733789995
  by_cases h734114877 : n ≤ 734439854
  · exact covered_734114877 (by omega) h734114877
  by_cases h734439855 : n ≤ 734764890
  · exact covered_734439855 (by omega) h734439855
  by_cases h734764891 : n ≤ 735090066
  · exact covered_734764891 (by omega) h734764891
  by_cases h735090067 : n ≤ 735415215
  · exact covered_735090067 (by omega) h735090067
  by_cases h735415216 : n ≤ 735740517
  · exact covered_735415216 (by omega) h735415216
  by_cases h735740518 : n ≤ 736065825
  · exact covered_735740518 (by omega) h735740518
  by_cases h736065826 : n ≤ 736391303
  · exact covered_736065826 (by omega) h736065826
  by_cases h736391304 : n ≤ 736716767
  · exact covered_736391304 (by omega) h736391304
  by_cases h736716768 : n ≤ 737042336
  · exact covered_736716768 (by omega) h736716768
  by_cases h737042337 : n ≤ 737368002
  · exact covered_737042337 (by omega) h737042337
  by_cases h737368003 : n ≤ 737693669
  · exact covered_737368003 (by omega) h737368003
  by_cases h737693670 : n ≤ 738019412
  · exact covered_737693670 (by omega) h737693670
  by_cases h738019413 : n ≤ 738345311
  · exact covered_738019413 (by omega) h738019413
  by_cases h738345312 : n ≤ 738671166
  · exact covered_738345312 (by omega) h738345312
  by_cases h738671167 : n ≤ 738997137
  · exact covered_738671167 (by omega) h738671167
  by_cases h738997138 : n ≤ 739323131
  · exact covered_738997138 (by omega) h738997138
  by_cases h739323132 : n ≤ 739649265
  · exact covered_739323132 (by omega) h739323132
  by_cases h739649266 : n ≤ 739975503
  · exact covered_739649266 (by omega) h739649266
  by_cases h739975504 : n ≤ 740301789
  · exact covered_739975504 (by omega) h739975504
  by_cases h740301790 : n ≤ 740628152
  · exact covered_740301790 (by omega) h740301790
  exact covered_740628153 (by omega) hhi
