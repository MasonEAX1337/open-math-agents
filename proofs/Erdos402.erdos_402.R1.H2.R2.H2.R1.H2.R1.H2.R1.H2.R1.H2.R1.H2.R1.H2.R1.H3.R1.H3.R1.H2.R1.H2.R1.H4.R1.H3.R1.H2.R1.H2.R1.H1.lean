import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
# Prime windows from 751,698,359 through 762,712,568
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_751698359 {n : ℕ} (hlo : 751698359 ≤ n) (hhi : n ≤ 752027252) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 752027252 [8, 24, 4, 18, 0, 10, 2, 10, 18, 2, 10, 32, 8, 14, 8, 14, 22, 0, 4, 16, 56, 34, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_752027253 {n : ℕ} (hlo : 752027253 ≤ n) (hhi : n ≤ 752356105) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 752356105 [4, 42, 4, 12, 70, 42, 42, 44, 28, 24, 38, 6, 74, 2, 32, 16, 18, 2, 22, 2, 22, 6, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_752356106 {n : ℕ} (hlo : 752356106 ≤ n) (hhi : n ≤ 752685101) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 752685101 [4, 8, 10, 18, 42, 8, 10, 0, 42, 54, 14, 0, 2, 16, 12, 8, 44, 20, 8, 28, 24, 14, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_752685102 {n : ℕ} (hlo : 752685102 ≤ n) (hhi : n ≤ 753014191) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 753014191 [0, 10, 2, 32, 6, 10, 6, 12, 26, 6, 6, 2, 2, 20, 6, 10, 50, 6, 26, 12, 2, 16, 100, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_753014192 {n : ℕ} (hlo : 753014192 ≤ n) (hhi : n ≤ 753343337) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 753343337 [10, 2, 18, 22, 14, 24, 10, 18, 72, 24, 26, 8, 12, 14, 10, 18, 2, 20, 10, 8, 24, 16, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_753343338 {n : ℕ} (hlo : 753343338 ≤ n) (hhi : n ≤ 753672602) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 753672602 [22, 0, 20, 26, 10, 6, 14, 22, 12, 2, 0, 18, 2, 14, 2, 22, 2, 20, 12, 24, 32, 4, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_753672603 {n : ℕ} (hlo : 753672603 ≤ n) (hhi : n ≤ 754001885) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 754001885 [12, 58, 22, 16, 6, 0, 2, 58, 18, 2, 0, 6, 14, 4, 6, 14, 10, 20, 8, 16, 62, 18, 14, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_754001886 {n : ℕ} (hlo : 754001886 ≤ n) (hhi : n ≤ 754331294) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 754331294 [12, 26, 6, 16, 6, 38, 6, 0, 4, 0, 30, 10, 12, 26, 22, 12, 4, 6, 16, 4, 8, 24, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_754331295 {n : ℕ} (hlo : 754331295 ≤ n) (hhi : n ≤ 754660775) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 754660775 [10, 6, 2, 14, 12, 10, 0, 6, 12, 32, 0, 0, 10, 12, 2, 16, 14, 26, 32, 32, 42, 8, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_754660776 {n : ℕ} (hlo : 754660776 ≤ n) (hhi : n ≤ 754990184) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 754990184 [4, 6, 26, 0, 116, 42, 40, 20, 16, 6, 20, 8, 32, 18, 20, 4, 8, 90, 2, 4, 0, 10, 64, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_754990185 {n : ℕ} (hlo : 754990185 ≤ n) (hhi : n ≤ 755319791) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 755319791 [12, 2, 12, 6, 4, 12, 26, 28, 2, 42, 12, 0, 8, 4, 0, 26, 4, 18, 44, 10, 16, 12, 40, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_755319792 {n : ℕ} (hlo : 755319792 ≤ n) (hhi : n ≤ 755649401) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 755649401 [0, 4, 4, 0, 4, 0, 2, 46, 20, 22, 6, 80, 8, 14, 22, 48, 4, 24, 32, 22, 12, 10, 56, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_755649402 {n : ℕ} (hlo : 755649402 ≤ n) (hhi : n ≤ 755979076) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 755979076 [16, 16, 22, 2, 0, 0, 24, 30, 4, 2, 16, 38, 4, 6, 44, 22, 60, 10, 12, 108, 34, 10, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_755979077 {n : ℕ} (hlo : 755979077 ≤ n) (hhi : n ≤ 756308782) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 756308782 [16, 22, 40, 54, 6, 22, 38, 54, 24, 6, 18, 56, 2, 32, 32, 14, 36, 10, 8, 2, 0, 82, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_756308783 {n : ℕ} (hlo : 756308783 ≤ n) (hhi : n ≤ 756638582) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 756638582 [26, 22, 0, 16, 62, 22, 8, 4, 20, 10, 14, 20, 60, 14, 16, 6, 28, 6, 64, 32, 34, 40, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_756638583 {n : ℕ} (hlo : 756638583 ≤ n) (hhi : n ≤ 756968530) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 756968530 [16, 66, 2, 44, 6, 96, 0, 22, 2, 10, 18, 10, 0, 4, 0, 2, 2, 2, 32, 6, 14, 12, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_756968531 {n : ℕ} (hlo : 756968531 ≤ n) (hhi : n ≤ 757298521) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 757298521 [2, 6, 10, 6, 28, 84, 6, 6, 44, 28, 6, 10, 48, 10, 2, 14, 36, 44, 14, 0, 4, 10, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_757298522 {n : ℕ} (hlo : 757298522 ≤ n) (hhi : n ≤ 757628671) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 757628671 [10, 20, 16, 12, 6, 6, 12, 8, 4, 6, 6, 20, 22, 2, 6, 2, 14, 26, 2, 4, 18, 10, 22, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_757628672 {n : ℕ} (hlo : 757628672 ≤ n) (hhi : n ≤ 757958780) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 757958780 [20, 16, 16, 30, 20, 0, 6, 0, 18, 34, 2, 0, 16, 2, 6, 16, 0, 58, 26, 38, 30, 94, 10, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_757958781 {n : ℕ} (hlo : 757958781 ≤ n) (hhi : n ≤ 758288960) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 758288960 [12, 8, 88, 2, 30, 4, 6, 36, 0, 18, 12, 4, 6, 32, 32, 14, 26, 16, 8, 20, 76, 22, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_758288961 {n : ℕ} (hlo : 758288961 ≤ n) (hhi : n ≤ 758619235) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 758619235 [10, 10, 4, 2, 22, 2, 60, 18, 0, 12, 36, 0, 46, 30, 20, 8, 22, 0, 4, 8, 36, 38, 0, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_758619236 {n : ℕ} (hlo : 758619236 ≤ n) (hhi : n ≤ 758949586) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 758949586 [10, 58, 2, 8, 16, 6, 6, 36, 6, 2, 16, 2, 4, 2, 36, 4, 18, 50, 40, 16, 2, 52, 46, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_758949587 {n : ℕ} (hlo : 758949587 ≤ n) (hhi : n ≤ 759280013) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 759280013 [34, 28, 34, 36, 34, 44, 4, 0, 18, 14, 12, 26, 6, 8, 16, 8, 12, 16, 0, 28, 18, 2, 10, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_759280014 {n : ℕ} (hlo : 759280014 ≤ n) (hhi : n ≤ 759610537) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 759610537 [4, 6, 2, 2, 42, 0, 12, 12, 6, 12, 6, 2, 96, 20, 8, 40, 6, 20, 10, 38, 12, 10, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_759610538 {n : ℕ} (hlo : 759610538 ≤ n) (hhi : n ≤ 759941164) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 759941164 [4, 2, 10, 18, 6, 2, 4, 36, 42, 0, 6, 26, 46, 8, 36, 22, 2, 0, 2, 18, 2, 0, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_759941165 {n : ℕ} (hlo : 759941165 ≤ n) (hhi : n ≤ 760271830) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 760271830 [8, 0, 14, 12, 8, 22, 0, 14, 4, 0, 2, 96, 32, 20, 14, 10, 24, 20, 14, 24, 4, 14, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_760271831 {n : ℕ} (hlo : 760271831 ≤ n) (hhi : n ≤ 760602511) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 760602511 [20, 4, 18, 6, 0, 0, 12, 52, 74, 18, 16, 4, 48, 8, 58, 2, 44, 12, 2, 24, 20, 36, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_760602512 {n : ℕ} (hlo : 760602512 ≤ n) (hhi : n ≤ 760933289) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 760933289 [14, 18, 20, 2, 6, 16, 8, 18, 0, 64, 44, 6, 8, 4, 0, 8, 8, 4, 32, 16, 38, 36, 52, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_760933290 {n : ℕ} (hlo : 760933290 ≤ n) (hhi : n ≤ 761264239) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 761264239 [18, 10, 2, 8, 10, 8, 24, 0, 0, 34, 0, 4, 14, 0, 2, 2, 8, 2, 2, 10, 12, 2, 28, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_761264240 {n : ℕ} (hlo : 761264240 ≤ n) (hhi : n ≤ 761595079) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 761595079 [8, 34, 10, 36, 84, 14, 12, 22, 50, 12, 0, 18, 20, 20, 56, 16, 56, 18, 8, 48, 8, 18, 40, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_761595080 {n : ℕ} (hlo : 761595080 ≤ n) (hhi : n ≤ 761926133) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 761926133 [16, 8, 12, 16, 2, 10, 24, 6, 12, 12, 6, 10, 8, 6, 8, 22, 20, 14, 38, 4, 22, 4, 38, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_761926134 {n : ℕ} (hlo : 761926134 ≤ n) (hhi : n ≤ 762257203) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 762257203 [24, 8, 4, 8, 10, 0, 32, 10, 12, 26, 30, 18, 10, 2, 12, 26, 8, 22, 38, 38, 30, 2, 36, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_762257204 {n : ℕ} (hlo : 762257204 ≤ n) (hhi : n ≤ 762588404) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 762588404 [16, 62, 0, 4, 6, 2, 22, 12, 8, 0, 30, 8, 2, 20, 44, 6, 4, 18, 4, 22, 4, 10, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_762588405 {n : ℕ} (hlo : 762588405 ≤ n) (hhi : n ≤ 762712568) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 762712568 [6, 26, 40, 56, 16, 42, 20, 18, 6] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h751698359 : n ≤ 752027252
  · exact covered_751698359 (by omega) h751698359
  by_cases h752027253 : n ≤ 752356105
  · exact covered_752027253 (by omega) h752027253
  by_cases h752356106 : n ≤ 752685101
  · exact covered_752356106 (by omega) h752356106
  by_cases h752685102 : n ≤ 753014191
  · exact covered_752685102 (by omega) h752685102
  by_cases h753014192 : n ≤ 753343337
  · exact covered_753014192 (by omega) h753014192
  by_cases h753343338 : n ≤ 753672602
  · exact covered_753343338 (by omega) h753343338
  by_cases h753672603 : n ≤ 754001885
  · exact covered_753672603 (by omega) h753672603
  by_cases h754001886 : n ≤ 754331294
  · exact covered_754001886 (by omega) h754001886
  by_cases h754331295 : n ≤ 754660775
  · exact covered_754331295 (by omega) h754331295
  by_cases h754660776 : n ≤ 754990184
  · exact covered_754660776 (by omega) h754660776
  by_cases h754990185 : n ≤ 755319791
  · exact covered_754990185 (by omega) h754990185
  by_cases h755319792 : n ≤ 755649401
  · exact covered_755319792 (by omega) h755319792
  by_cases h755649402 : n ≤ 755979076
  · exact covered_755649402 (by omega) h755649402
  by_cases h755979077 : n ≤ 756308782
  · exact covered_755979077 (by omega) h755979077
  by_cases h756308783 : n ≤ 756638582
  · exact covered_756308783 (by omega) h756308783
  by_cases h756638583 : n ≤ 756968530
  · exact covered_756638583 (by omega) h756638583
  by_cases h756968531 : n ≤ 757298521
  · exact covered_756968531 (by omega) h756968531
  by_cases h757298522 : n ≤ 757628671
  · exact covered_757298522 (by omega) h757298522
  by_cases h757628672 : n ≤ 757958780
  · exact covered_757628672 (by omega) h757628672
  by_cases h757958781 : n ≤ 758288960
  · exact covered_757958781 (by omega) h757958781
  by_cases h758288961 : n ≤ 758619235
  · exact covered_758288961 (by omega) h758288961
  by_cases h758619236 : n ≤ 758949586
  · exact covered_758619236 (by omega) h758619236
  by_cases h758949587 : n ≤ 759280013
  · exact covered_758949587 (by omega) h758949587
  by_cases h759280014 : n ≤ 759610537
  · exact covered_759280014 (by omega) h759280014
  by_cases h759610538 : n ≤ 759941164
  · exact covered_759610538 (by omega) h759610538
  by_cases h759941165 : n ≤ 760271830
  · exact covered_759941165 (by omega) h759941165
  by_cases h760271831 : n ≤ 760602511
  · exact covered_760271831 (by omega) h760271831
  by_cases h760602512 : n ≤ 760933289
  · exact covered_760602512 (by omega) h760602512
  by_cases h760933290 : n ≤ 761264239
  · exact covered_760933290 (by omega) h760933290
  by_cases h761264240 : n ≤ 761595079
  · exact covered_761264240 (by omega) h761264240
  by_cases h761595080 : n ≤ 761926133
  · exact covered_761595080 (by omega) h761595080
  by_cases h761926134 : n ≤ 762257203
  · exact covered_761926134 (by omega) h761926134
  by_cases h762257204 : n ≤ 762588404
  · exact covered_762257204 (by omega) h762257204
  exact covered_762588405 (by omega) hhi
