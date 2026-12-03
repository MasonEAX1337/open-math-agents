import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1

/-!
# Prime windows from 129,973,493 through 134,573,621
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_129973493 {n : ℕ} (hlo : 129973493 ≤ n) (hhi : n ≤ 130110105) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 130110105 [52, 18, 10, 24, 10, 10, 10, 20, 12, 10, 10, 56, 10, 0, 2, 42, 22, 44, 30, 6, 22, 8, 28, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_130110106 {n : ℕ} (hlo : 130110106 ≤ n) (hhi : n ≤ 130246831) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 130246831 [0, 8, 2, 22, 20, 4, 4, 2, 0, 4, 8, 0, 52, 36, 12, 48, 16, 42, 32, 34, 26, 0, 32, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_130246832 {n : ℕ} (hlo : 130246832 ≤ n) (hhi : n ≤ 130383714) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 130383714 [2, 4, 6, 22, 12, 6, 2, 0, 26, 6, 16, 26, 10, 20, 12, 10, 0, 6, 0, 8, 36, 8, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_130383715 {n : ℕ} (hlo : 130383715 ≤ n) (hhi : n ≤ 130520568) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 130520568 [68, 12, 28, 20, 12, 18, 26, 18, 22, 28, 16, 22, 8, 14, 0, 24, 4, 18, 0, 56, 4, 8, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_130520569 {n : ℕ} (hlo : 130520569 ≤ n) (hhi : n ≤ 130657521) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 130657521 [20, 6, 26, 26, 10, 28, 8, 4, 6, 14, 18, 50, 46, 0, 12, 2, 0, 10, 8, 30, 12, 0, 2, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_130657522 {n : ℕ} (hlo : 130657522 ≤ n) (hhi : n ≤ 130794607) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 130794607 [12, 4, 14, 6, 2, 46, 12, 16, 14, 6, 2, 16, 4, 38, 16, 0, 8, 0, 22, 8, 12, 8, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_130794608 {n : ℕ} (hlo : 130794608 ≤ n) (hhi : n ≤ 130931727) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 130931727 [14, 38, 16, 14, 12, 0, 2, 18, 14, 10, 0, 20, 6, 6, 58, 6, 44, 22, 6, 8, 16, 4, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_130931728 {n : ℕ} (hlo : 130931728 ≤ n) (hhi : n ≤ 131068945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 131068945 [8, 8, 48, 2, 2, 10, 16, 4, 6, 10, 2, 24, 2, 18, 24, 26, 22, 6, 18, 2, 4, 14, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_131068946 {n : ℕ} (hlo : 131068946 ≤ n) (hhi : n ≤ 131206146) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 131206146 [20, 8, 2, 10, 42, 28, 12, 16, 32, 28, 4, 52, 24, 0, 46, 66, 0, 8, 10, 8, 24, 12, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_131206147 {n : ℕ} (hlo : 131206147 ≤ n) (hhi : n ≤ 131343534) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 131343534 [14, 8, 0, 40, 12, 4, 6, 4, 20, 0, 8, 6, 16, 6, 34, 0, 14, 0, 12, 4, 12, 4, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_131343535 {n : ℕ} (hlo : 131343535 ≤ n) (hhi : n ≤ 131480938) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 131480938 [2, 12, 10, 62, 0, 24, 38, 22, 0, 10, 58, 4, 10, 12, 4, 8, 10, 24, 18, 0, 8, 2, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_131480939 {n : ℕ} (hlo : 131480939 ≤ n) (hhi : n ≤ 131618370) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 131618370 [4, 14, 78, 16, 6, 24, 16, 4, 4, 44, 6, 32, 4, 26, 6, 18, 36, 12, 12, 12, 0, 8, 8, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_131618371 {n : ℕ} (hlo : 131618371 ≤ n) (hhi : n ≤ 131755930) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 131755930 [2, 6, 4, 42, 2, 24, 2, 10, 12, 16, 20, 6, 22, 18, 12, 10, 0, 24, 8, 12, 40, 8, 8, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_131755931 {n : ℕ} (hlo : 131755931 ≤ n) (hhi : n ≤ 131893486) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 131893486 [40, 0, 10, 18, 26, 116, 0, 14, 6, 16, 2, 28, 0, 14, 2, 34, 2, 12, 4, 18, 14, 94, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_131893487 {n : ℕ} (hlo : 131893487 ≤ n) (hhi : n ≤ 132031192) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 132031192 [4, 2, 2, 6, 10, 12, 36, 8, 6, 8, 16, 42, 10, 2, 36, 20, 16, 8, 6, 10, 8, 18, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_132031193 {n : ℕ} (hlo : 132031193 ≤ n) (hhi : n ≤ 132168915) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 132168915 [46, 20, 12, 10, 6, 20, 4, 16, 70, 4, 6, 26, 4, 24, 18, 30, 10, 12, 8, 6, 18, 28, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_132168916 {n : ℕ} (hlo : 132168916 ≤ n) (hhi : n ≤ 132306726) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 132306726 [14, 14, 0, 40, 2, 20, 10, 38, 6, 10, 26, 0, 4, 8, 32, 0, 36, 6, 16, 2, 54, 0, 6, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_132306727 {n : ℕ} (hlo : 132306727 ≤ n) (hhi : n ≤ 132444598) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 132444598 [2, 18, 2, 34, 2, 18, 0, 8, 16, 6, 16, 98, 36, 16, 10, 2, 28, 20, 10, 0, 32, 18, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_132444599 {n : ℕ} (hlo : 132444599 ≤ n) (hhi : n ≤ 132582571) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 132582571 [4, 14, 0, 32, 26, 20, 4, 0, 14, 10, 12, 4, 4, 38, 14, 12, 0, 24, 48, 6, 22, 36, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_132582572 {n : ℕ} (hlo : 132582572 ≤ n) (hhi : n ≤ 132720607) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 132720607 [2, 10, 36, 22, 6, 68, 28, 0, 26, 4, 34, 6, 26, 6, 6, 28, 26, 10, 0, 2, 0, 0, 26, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_132720608 {n : ℕ} (hlo : 132720608 ≤ n) (hhi : n ≤ 132858679) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 132858679 [8, 16, 12, 8, 20, 2, 30, 8, 16, 48, 44, 10, 60, 8, 32, 16, 6, 6, 0, 14, 4, 26, 2, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_132858680 {n : ℕ} (hlo : 132858680 ≤ n) (hhi : n ≤ 132996798) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 132996798 [10, 68, 8, 24, 34, 2, 74, 16, 10, 4, 22, 64, 12, 8, 42, 14, 6, 0, 0, 40, 6, 20, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_132996799 {n : ℕ} (hlo : 132996799 ≤ n) (hhi : n ≤ 133135018) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 133135018 [80, 8, 18, 10, 0, 4, 4, 28, 4, 22, 20, 22, 16, 10, 18, 0, 12, 50, 48, 0, 16, 30, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_133135019 {n : ℕ} (hlo : 133135019 ≤ n) (hhi : n ≤ 133273347) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 133273347 [10, 18, 2, 10, 6, 20, 12, 16, 2, 66, 4, 16, 2, 6, 4, 8, 12, 34, 2, 10, 42, 32, 8, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_133273348 {n : ℕ} (hlo : 133273348 ≤ n) (hhi : n ≤ 133411750) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 133411750 [36, 22, 12, 2, 10, 2, 2, 12, 64, 4, 28, 16, 4, 2, 24, 12, 44, 4, 8, 18, 0, 24, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_133411751 {n : ℕ} (hlo : 133411751 ≤ n) (hhi : n ≤ 133550218) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 133550218 [20, 16, 6, 22, 6, 8, 0, 2, 10, 94, 34, 0, 40, 32, 6, 8, 0, 4, 14, 0, 16, 0, 10, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_133550219 {n : ℕ} (hlo : 133550219 ≤ n) (hhi : n ≤ 133688737) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 133688737 [8, 20, 2, 20, 10, 18, 6, 40, 2, 4, 24, 16, 56, 0, 0, 22, 38, 72, 0, 22, 12, 0, 14, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_133688738 {n : ℕ} (hlo : 133688738 ≤ n) (hhi : n ≤ 133827444) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 133827444 [4, 14, 2, 0, 34, 2, 4, 10, 10, 10, 2, 0, 2, 22, 2, 10, 12, 6, 6, 20, 4, 0, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_133827445 {n : ℕ} (hlo : 133827445 ≤ n) (hhi : n ≤ 133966047) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 133966047 [20, 2, 48, 28, 60, 14, 0, 28, 2, 28, 16, 28, 10, 24, 0, 48, 52, 24, 0, 18, 50, 6, 18, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_133966048 {n : ℕ} (hlo : 133966048 ≤ n) (hhi : n ≤ 134104789) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 134104789 [66, 8, 14, 16, 8, 2, 8, 48, 22, 4, 28, 16, 10, 8, 8, 4, 26, 24, 16, 42, 18, 0, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_134104790 {n : ℕ} (hlo : 134104790 ≤ n) (hhi : n ≤ 134243619) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 134243619 [32, 32, 56, 2, 16, 12, 4, 4, 12, 34, 26, 0, 16, 4, 6, 16, 8, 28, 20, 18, 16, 0, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_134243620 {n : ℕ} (hlo : 134243620 ≤ n) (hhi : n ≤ 134382541) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 134382541 [2, 54, 32, 22, 14, 8, 14, 0, 10, 44, 18, 2, 0, 10, 4, 8, 6, 36, 12, 6, 28, 2, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_134382542 {n : ℕ} (hlo : 134382542 ≤ n) (hhi : n ≤ 134521503) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 134521503 [40, 6, 8, 2, 10, 54, 10, 4, 18, 2, 18, 46, 16, 14, 8, 18, 34, 8, 4, 60, 8, 6, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_134521504 {n : ℕ} (hlo : 134521504 ≤ n) (hhi : n ≤ 134573621) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 134573621 [20, 6, 40, 48, 2, 32, 0, 20, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro n hlo hhi
  by_cases h129973493 : n ≤ 130110105
  · exact covered_129973493 (by omega) h129973493
  by_cases h130110106 : n ≤ 130246831
  · exact covered_130110106 (by omega) h130110106
  by_cases h130246832 : n ≤ 130383714
  · exact covered_130246832 (by omega) h130246832
  by_cases h130383715 : n ≤ 130520568
  · exact covered_130383715 (by omega) h130383715
  by_cases h130520569 : n ≤ 130657521
  · exact covered_130520569 (by omega) h130520569
  by_cases h130657522 : n ≤ 130794607
  · exact covered_130657522 (by omega) h130657522
  by_cases h130794608 : n ≤ 130931727
  · exact covered_130794608 (by omega) h130794608
  by_cases h130931728 : n ≤ 131068945
  · exact covered_130931728 (by omega) h130931728
  by_cases h131068946 : n ≤ 131206146
  · exact covered_131068946 (by omega) h131068946
  by_cases h131206147 : n ≤ 131343534
  · exact covered_131206147 (by omega) h131206147
  by_cases h131343535 : n ≤ 131480938
  · exact covered_131343535 (by omega) h131343535
  by_cases h131480939 : n ≤ 131618370
  · exact covered_131480939 (by omega) h131480939
  by_cases h131618371 : n ≤ 131755930
  · exact covered_131618371 (by omega) h131618371
  by_cases h131755931 : n ≤ 131893486
  · exact covered_131755931 (by omega) h131755931
  by_cases h131893487 : n ≤ 132031192
  · exact covered_131893487 (by omega) h131893487
  by_cases h132031193 : n ≤ 132168915
  · exact covered_132031193 (by omega) h132031193
  by_cases h132168916 : n ≤ 132306726
  · exact covered_132168916 (by omega) h132168916
  by_cases h132306727 : n ≤ 132444598
  · exact covered_132306727 (by omega) h132306727
  by_cases h132444599 : n ≤ 132582571
  · exact covered_132444599 (by omega) h132444599
  by_cases h132582572 : n ≤ 132720607
  · exact covered_132582572 (by omega) h132582572
  by_cases h132720608 : n ≤ 132858679
  · exact covered_132720608 (by omega) h132720608
  by_cases h132858680 : n ≤ 132996798
  · exact covered_132858680 (by omega) h132858680
  by_cases h132996799 : n ≤ 133135018
  · exact covered_132996799 (by omega) h132996799
  by_cases h133135019 : n ≤ 133273347
  · exact covered_133135019 (by omega) h133135019
  by_cases h133273348 : n ≤ 133411750
  · exact covered_133273348 (by omega) h133273348
  by_cases h133411751 : n ≤ 133550218
  · exact covered_133411751 (by omega) h133411751
  by_cases h133550219 : n ≤ 133688737
  · exact covered_133550219 (by omega) h133550219
  by_cases h133688738 : n ≤ 133827444
  · exact covered_133688738 (by omega) h133688738
  by_cases h133827445 : n ≤ 133966047
  · exact covered_133827445 (by omega) h133827445
  by_cases h133966048 : n ≤ 134104789
  · exact covered_133966048 (by omega) h133966048
  by_cases h134104790 : n ≤ 134243619
  · exact covered_134104790 (by omega) h134104790
  by_cases h134243620 : n ≤ 134382541
  · exact covered_134243620 (by omega) h134243620
  by_cases h134382542 : n ≤ 134521503
  · exact covered_134382542 (by omega) h134382542
  exact covered_134521504 (by omega) hhi
