import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1

/-!
# Prime windows from 974,813,592 through 987,367,261
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_974813592 {n : ℕ} (hlo : 974813592 ≤ n) (hhi : n ≤ 975188123) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 975188123 [24, 0, 10, 0, 2, 4, 6, 20, 80, 26, 50, 8, 16, 14, 2, 4, 2, 60, 10, 4, 8, 4, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_975188124 {n : ℕ} (hlo : 975188124 ≤ n) (hhi : n ≤ 975562674) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 975562674 [4, 12, 60, 30, 20, 18, 72, 2, 2, 20, 14, 12, 2, 70, 66, 8, 10, 0, 14, 22, 6, 4, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_975562675 {n : ℕ} (hlo : 975562675 ≤ n) (hhi : n ≤ 975937317) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 975937317 [32, 4, 38, 34, 8, 6, 6, 4, 16, 0, 8, 28, 26, 38, 18, 46, 16, 20, 28, 22, 10, 10, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_975937318 {n : ℕ} (hlo : 975937318 ≤ n) (hhi : n ≤ 976311980) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 976311980 [24, 26, 0, 52, 0, 30, 54, 6, 8, 8, 4, 36, 10, 6, 44, 10, 20, 12, 46, 56, 6, 28, 8, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_976311981 {n : ℕ} (hlo : 976311981 ≤ n) (hhi : n ≤ 976686852) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 976686852 [4, 12, 0, 8, 0, 16, 12, 18, 4, 42, 2, 8, 2, 8, 20, 2, 28, 4, 4, 4, 6, 4, 22, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_976686853 {n : ℕ} (hlo : 976686853 ≤ n) (hhi : n ≤ 977061756) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 977061756 [42, 6, 6, 6, 8, 18, 24, 0, 8, 0, 16, 26, 0, 40, 24, 16, 2, 4, 22, 6, 10, 38, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_977061757 {n : ℕ} (hlo : 977061757 ≤ n) (hhi : n ≤ 977436762) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 977436762 [14, 12, 6, 0, 10, 8, 6, 36, 24, 10, 0, 8, 20, 4, 12, 28, 16, 4, 2, 12, 14, 16, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_977436763 {n : ℕ} (hlo : 977436763 ≤ n) (hhi : n ≤ 977811740) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 977811740 [8, 16, 20, 0, 4, 14, 30, 18, 36, 8, 50, 16, 0, 2, 14, 52, 4, 10, 8, 30, 58, 62, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_977811741 {n : ℕ} (hlo : 977811741 ≤ n) (hhi : n ≤ 978186785) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 978186785 [4, 30, 44, 0, 10, 20, 28, 6, 50, 4, 0, 46, 2, 2, 26, 26, 58, 22, 20, 16, 24, 4, 16, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_978186786 {n : ℕ} (hlo : 978186786 ≤ n) (hhi : n ≤ 978561926) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 978561926 [10, 2, 24, 0, 6, 16, 32, 4, 4, 30, 2, 16, 2, 18, 22, 30, 4, 10, 30, 46, 26, 88, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_978561927 {n : ℕ} (hlo : 978561927 ≤ n) (hhi : n ≤ 978937161) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 978937161 [40, 8, 34, 0, 6, 32, 0, 34, 14, 2, 8, 4, 20, 12, 28, 14, 34, 22, 32, 18, 4, 14, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_978937162 {n : ℕ} (hlo : 978937162 ≤ n) (hhi : n ≤ 979312524) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 979312524 [12, 0, 24, 0, 6, 12, 0, 18, 4, 20, 26, 0, 10, 20, 14, 2, 38, 0, 4, 28, 2, 36, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_979312525 {n : ℕ} (hlo : 979312525 ≤ n) (hhi : n ≤ 979687892) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 979687892 [50, 16, 24, 14, 10, 12, 6, 6, 28, 12, 40, 26, 8, 48, 28, 0, 0, 38, 12, 8, 0, 22, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_979687893 {n : ℕ} (hlo : 979687893 ≤ n) (hhi : n ≤ 980063357) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 980063357 [28, 2, 12, 0, 10, 36, 18, 12, 2, 8, 14, 34, 12, 2, 8, 20, 0, 14, 0, 32, 46, 40, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_980063358 {n : ℕ} (hlo : 980063358 ≤ n) (hhi : n ≤ 980438931) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 980438931 [12, 4, 2, 4, 12, 24, 38, 4, 8, 14, 8, 10, 0, 20, 20, 10, 4, 20, 36, 8, 10, 12, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_980438932 {n : ℕ} (hlo : 980438932 ≤ n) (hhi : n ≤ 980814494) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 980814494 [2, 42, 40, 8, 0, 10, 12, 6, 16, 8, 44, 8, 6, 2, 38, 10, 8, 12, 50, 28, 16, 12, 16, 70] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_980814495 {n : ℕ} (hlo : 980814495 ≤ n) (hhi : n ≤ 981190107) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 981190107 [36, 16, 0, 0, 26, 24, 0, 48, 8, 12, 2, 16, 0, 46, 18, 46, 8, 40, 42, 82, 14, 6, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_981190108 {n : ℕ} (hlo : 981190108 ≤ n) (hhi : n ≤ 981565760) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 981565760 [74, 0, 30, 52, 24, 6, 12, 2, 68, 38, 6, 4, 20, 0, 14, 28, 44, 6, 2, 40, 12, 50, 28, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_981565761 {n : ℕ} (hlo : 981565761 ≤ n) (hhi : n ≤ 981941609) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 981941609 [4, 0, 8, 16, 0, 12, 6, 2, 30, 2, 16, 2, 0, 50, 32, 20, 12, 4, 8, 30, 20, 18, 10, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_981941610 {n : ℕ} (hlo : 981941610 ≤ n) (hhi : n ≤ 982317533) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 982317533 [10, 6, 2, 28, 8, 28, 6, 8, 2, 0, 16, 30, 28, 0, 22, 18, 16, 12, 8, 46, 4, 6, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_982317534 {n : ℕ} (hlo : 982317534 ≤ n) (hhi : n ≤ 982693361) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 982693361 [6, 6, 40, 38, 22, 6, 14, 0, 20, 8, 6, 4, 102, 10, 56, 6, 76, 30, 20, 48, 22, 92, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_982693362 {n : ℕ} (hlo : 982693362 ≤ n) (hhi : n ≤ 983069378) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 983069378 [24, 48, 0, 10, 14, 10, 6, 18, 32, 26, 22, 38, 24, 32, 2, 20, 0, 32, 10, 0, 8, 0, 22, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_983069379 {n : ℕ} (hlo : 983069379 ≤ n) (hhi : n ≤ 983445515) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 983445515 [10, 26, 4, 12, 2, 0, 0, 6, 0, 14, 10, 14, 12, 10, 54, 38, 0, 20, 10, 0, 8, 6, 40, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_983445516 {n : ℕ} (hlo : 983445516 ≤ n) (hhi : n ≤ 983821653) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 983821653 [4, 8, 0, 66, 10, 12, 20, 18, 38, 20, 48, 46, 12, 20, 22, 6, 36, 4, 4, 28, 16, 16, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_983821654 {n : ℕ} (hlo : 983821654 ≤ n) (hhi : n ≤ 984197898) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 984197898 [38, 64, 20, 6, 42, 4, 18, 24, 14, 10, 24, 8, 8, 10, 24, 2, 10, 34, 0, 2, 0, 10, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_984197899 {n : ℕ} (hlo : 984197899 ≤ n) (hhi : n ≤ 984574223) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 984574223 [0, 2, 6, 0, 4, 32, 4, 14, 8, 6, 28, 44, 24, 20, 28, 14, 4, 2, 48, 16, 26, 0, 8, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_984574224 {n : ℕ} (hlo : 984574224 ≤ n) (hhi : n ≤ 984950657) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 984950657 [4, 14, 6, 0, 34, 8, 4, 8, 32, 8, 6, 2, 8, 4, 6, 26, 0, 4, 10, 14, 24, 62, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_984950658 {n : ℕ} (hlo : 984950658 ≤ n) (hhi : n ≤ 985327079) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 985327079 [28, 24, 2, 30, 12, 6, 0, 16, 16, 30, 10, 8, 6, 74, 74, 2, 10, 4, 30, 16, 32, 30, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_985327080 {n : ℕ} (hlo : 985327080 ≤ n) (hhi : n ≤ 985703589) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 985703589 [48, 0, 18, 60, 4, 8, 12, 6, 0, 2, 56, 34, 12, 8, 4, 0, 0, 2, 10, 28, 6, 34, 62, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_985703590 {n : ℕ} (hlo : 985703590 ≤ n) (hhi : n ≤ 986080196) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 986080196 [6, 0, 36, 14, 6, 28, 6, 6, 4, 12, 8, 80, 2, 8, 20, 16, 4, 4, 22, 20, 0, 38, 0, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_986080197 {n : ℕ} (hlo : 986080197 ≤ n) (hhi : n ≤ 986456823) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 986456823 [4, 62, 6, 12, 18, 60, 12, 4, 16, 18, 26, 38, 14, 8, 28, 36, 16, 0, 14, 18, 8, 30, 20, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_986456824 {n : ℕ} (hlo : 986456824 ≤ n) (hhi : n ≤ 986833517) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 986833517 [18, 8, 42, 16, 0, 26, 60, 34, 2, 44, 4, 12, 4, 32, 0, 34, 2, 64, 66, 14, 4, 10, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_986833518 {n : ℕ} (hlo : 986833518 ≤ n) (hhi : n ≤ 987210312) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 987210312 [6, 18, 6, 40, 2, 0, 0, 18, 24, 8, 10, 24, 2, 14, 2, 74, 4, 30, 40, 10, 56, 12, 8, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_987210313 {n : ℕ} (hlo : 987210313 ≤ n) (hhi : n ≤ 987367261) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 987367261 [32, 34, 20, 34, 2, 42, 30, 34, 2, 98] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro n hlo hhi
  by_cases h974813592 : n ≤ 975188123
  · exact covered_974813592 (by omega) h974813592
  by_cases h975188124 : n ≤ 975562674
  · exact covered_975188124 (by omega) h975188124
  by_cases h975562675 : n ≤ 975937317
  · exact covered_975562675 (by omega) h975562675
  by_cases h975937318 : n ≤ 976311980
  · exact covered_975937318 (by omega) h975937318
  by_cases h976311981 : n ≤ 976686852
  · exact covered_976311981 (by omega) h976311981
  by_cases h976686853 : n ≤ 977061756
  · exact covered_976686853 (by omega) h976686853
  by_cases h977061757 : n ≤ 977436762
  · exact covered_977061757 (by omega) h977061757
  by_cases h977436763 : n ≤ 977811740
  · exact covered_977436763 (by omega) h977436763
  by_cases h977811741 : n ≤ 978186785
  · exact covered_977811741 (by omega) h977811741
  by_cases h978186786 : n ≤ 978561926
  · exact covered_978186786 (by omega) h978186786
  by_cases h978561927 : n ≤ 978937161
  · exact covered_978561927 (by omega) h978561927
  by_cases h978937162 : n ≤ 979312524
  · exact covered_978937162 (by omega) h978937162
  by_cases h979312525 : n ≤ 979687892
  · exact covered_979312525 (by omega) h979312525
  by_cases h979687893 : n ≤ 980063357
  · exact covered_979687893 (by omega) h979687893
  by_cases h980063358 : n ≤ 980438931
  · exact covered_980063358 (by omega) h980063358
  by_cases h980438932 : n ≤ 980814494
  · exact covered_980438932 (by omega) h980438932
  by_cases h980814495 : n ≤ 981190107
  · exact covered_980814495 (by omega) h980814495
  by_cases h981190108 : n ≤ 981565760
  · exact covered_981190108 (by omega) h981190108
  by_cases h981565761 : n ≤ 981941609
  · exact covered_981565761 (by omega) h981565761
  by_cases h981941610 : n ≤ 982317533
  · exact covered_981941610 (by omega) h981941610
  by_cases h982317534 : n ≤ 982693361
  · exact covered_982317534 (by omega) h982317534
  by_cases h982693362 : n ≤ 983069378
  · exact covered_982693362 (by omega) h982693362
  by_cases h983069379 : n ≤ 983445515
  · exact covered_983069379 (by omega) h983069379
  by_cases h983445516 : n ≤ 983821653
  · exact covered_983445516 (by omega) h983445516
  by_cases h983821654 : n ≤ 984197898
  · exact covered_983821654 (by omega) h983821654
  by_cases h984197899 : n ≤ 984574223
  · exact covered_984197899 (by omega) h984197899
  by_cases h984574224 : n ≤ 984950657
  · exact covered_984574224 (by omega) h984574224
  by_cases h984950658 : n ≤ 985327079
  · exact covered_984950658 (by omega) h984950658
  by_cases h985327080 : n ≤ 985703589
  · exact covered_985327080 (by omega) h985327080
  by_cases h985703590 : n ≤ 986080196
  · exact covered_985703590 (by omega) h985703590
  by_cases h986080197 : n ≤ 986456823
  · exact covered_986080197 (by omega) h986080197
  by_cases h986456824 : n ≤ 986833517
  · exact covered_986456824 (by omega) h986456824
  by_cases h986833518 : n ≤ 987210312
  · exact covered_986833518 (by omega) h986833518
  exact covered_987210313 (by omega) hhi
