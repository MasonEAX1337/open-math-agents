import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1

/-!
# Prime windows from 987,367,262 through 1,000,000,000
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_987367262 {n : ℕ} (hlo : 987367262 ≤ n) (hhi : n ≤ 987744205) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 987744205 [4, 30, 10, 24, 14, 10, 10, 2, 10, 4, 16, 58, 10, 0, 28, 30, 12, 24, 6, 20, 22, 2, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_987744206 {n : ℕ} (hlo : 987744206 ≤ n) (hhi : n ≤ 988121179) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 988121179 [58, 2, 12, 8, 10, 24, 28, 0, 8, 10, 22, 0, 14, 12, 0, 0, 12, 6, 10, 102, 56, 34, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_988121180 {n : ℕ} (hlo : 988121180 ≤ n) (hhi : n ≤ 988498207) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 988498207 [22, 42, 26, 8, 34, 14, 14, 16, 30, 14, 6, 50, 10, 28, 18, 0, 20, 10, 44, 4, 42, 14, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_988498208 {n : ℕ} (hlo : 988498208 ≤ n) (hhi : n ≤ 988875367) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 988875367 [52, 6, 34, 20, 18, 4, 14, 28, 4, 10, 4, 4, 12, 8, 8, 12, 16, 0, 12, 30, 12, 6, 40, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_988875368 {n : ℕ} (hlo : 988875368 ≤ n) (hhi : n ≤ 989252532) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 989252532 [14, 16, 12, 40, 2, 48, 4, 0, 22, 8, 60, 38, 12, 2, 42, 20, 42, 10, 24, 0, 6, 2, 24, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_989252533 {n : ℕ} (hlo : 989252533 ≤ n) (hhi : n ≤ 989629828) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 989629828 [18, 8, 16, 32, 0, 8, 0, 34, 34, 10, 14, 48, 14, 28, 8, 0, 4, 0, 38, 0, 16, 0, 20, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_989629829 {n : ℕ} (hlo : 989629829 ≤ n) (hhi : n ≤ 990007174) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 990007174 [14, 2, 4, 6, 4, 38, 2, 0, 2, 34, 34, 22, 10, 22, 24, 0, 60, 14, 34, 20, 42, 4, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_990007175 {n : ℕ} (hlo : 990007175 ≤ n) (hhi : n ≤ 990384649) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 990384649 [2, 16, 6, 16, 6, 2, 18, 8, 10, 10, 4, 12, 44, 10, 12, 0, 0, 8, 6, 16, 6, 8, 44, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_990384650 {n : ℕ} (hlo : 990384650 ≤ n) (hhi : n ≤ 990762070) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 990762070 [20, 68, 34, 26, 0, 2, 10, 6, 44, 18, 20, 48, 22, 34, 6, 12, 70, 14, 18, 18, 22, 6, 28, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_990762071 {n : ℕ} (hlo : 990762071 ≤ n) (hhi : n ≤ 991139530) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 991139530 [20, 28, 56, 48, 2, 8, 10, 6, 14, 22, 126, 70, 4, 8, 32, 10, 6, 32, 6, 22, 18, 0, 2, 68] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_991139531 {n : ℕ} (hlo : 991139531 ≤ n) (hhi : n ≤ 991517130) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 991517130 [34, 2, 32, 2, 0, 40, 70, 2, 0, 22, 20, 36, 26, 66, 58, 2, 24, 4, 2, 6, 6, 6, 2, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_991517131 {n : ℕ} (hlo : 991517131 ≤ n) (hhi : n ≤ 991894869) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 991894869 [2, 6, 14, 22, 36, 20, 12, 34, 10, 4, 4, 26, 16, 40, 2, 4, 0, 2, 16, 14, 12, 12, 30, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_991894870 {n : ℕ} (hlo : 991894870 ≤ n) (hhi : n ≤ 992272629) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 992272629 [6, 22, 6, 50, 28, 14, 20, 46, 34, 12, 10, 46, 22, 16, 28, 2, 10, 54, 0, 0, 14, 4, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_992272630 {n : ℕ} (hlo : 992272630 ≤ n) (hhi : n ≤ 992650485) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 992650485 [2, 92, 18, 14, 10, 0, 0, 32, 30, 4, 16, 28, 4, 2, 14, 0, 30, 0, 12, 10, 12, 48, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_992650486 {n : ℕ} (hlo : 992650486 ≤ n) (hhi : n ≤ 993028411) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 993028411 [50, 12, 14, 2, 38, 28, 10, 10, 26, 0, 4, 20, 6, 4, 96, 4, 12, 6, 0, 18, 2, 42, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_993028412 {n : ℕ} (hlo : 993028412 ≤ n) (hhi : n ≤ 993406351) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 993406351 [20, 34, 6, 2, 4, 24, 42, 10, 8, 48, 2, 58, 6, 4, 22, 0, 8, 48, 12, 0, 18, 76, 62, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_993406352 {n : ℕ} (hlo : 993406352 ≤ n) (hhi : n ≤ 993784399) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 993784399 [16, 20, 0, 34, 0, 4, 62, 12, 22, 8, 4, 4, 0, 2, 12, 44, 4, 18, 80, 0, 0, 64, 26, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_993784400 {n : ℕ} (hlo : 993784400 ≤ n) (hhi : n ≤ 994162537) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 994162537 [2, 26, 82, 14, 6, 16, 8, 18, 4, 14, 18, 2, 28, 6, 10, 6, 2, 0, 22, 26, 52, 18, 4, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_994162538 {n : ℕ} (hlo : 994162538 ≤ n) (hhi : n ≤ 994540738) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 994540738 [4, 6, 20, 22, 18, 2, 4, 16, 12, 34, 8, 36, 38, 24, 10, 8, 34, 8, 0, 30, 46, 18, 22, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_994540739 {n : ℕ} (hlo : 994540739 ≤ n) (hhi : n ≤ 994919022) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 994919022 [44, 2, 4, 30, 20, 20, 6, 32, 40, 0, 2, 6, 40, 58, 6, 40, 2, 0, 22, 6, 14, 6, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_994919023 {n : ℕ} (hlo : 994919023 ≤ n) (hhi : n ≤ 995297403) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 995297403 [2, 18, 40, 20, 2, 12, 4, 6, 20, 22, 6, 26, 22, 10, 20, 0, 16, 2, 4, 18, 0, 44, 24, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_995297404 {n : ℕ} (hlo : 995297404 ≤ n) (hhi : n ≤ 995675772) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 995675772 [44, 20, 14, 2, 38, 6, 24, 4, 2, 30, 46, 70, 10, 70, 24, 0, 24, 28, 0, 2, 4, 14, 8, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_995675773 {n : ℕ} (hlo : 995675773 ≤ n) (hhi : n ≤ 996054202) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 996054202 [12, 8, 10, 44, 6, 8, 18, 44, 0, 38, 0, 44, 10, 0, 78, 12, 6, 30, 0, 42, 22, 24, 74, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_996054203 {n : ℕ} (hlo : 996054203 ≤ n) (hhi : n ≤ 996432778) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 996432778 [16, 8, 6, 10, 0, 26, 34, 4, 24, 16, 8, 30, 50, 46, 12, 18, 24, 36, 6, 0, 2, 12, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_996432779 {n : ℕ} (hlo : 996432779 ≤ n) (hhi : n ≤ 996811396) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 996811396 [8, 44, 62, 40, 6, 8, 18, 20, 48, 2, 24, 10, 14, 4, 0, 0, 2, 34, 0, 14, 4, 14, 54, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_996811397 {n : ℕ} (hlo : 996811397 ≤ n) (hhi : n ≤ 997190110) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 997190110 [2, 8, 10, 2, 20, 2, 8, 12, 46, 14, 16, 0, 4, 10, 6, 0, 46, 6, 0, 18, 68, 88, 26, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_997190111 {n : ℕ} (hlo : 997190111 ≤ n) (hhi : n ≤ 997568934) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 997568934 [4, 8, 18, 10, 24, 20, 12, 16, 46, 14, 36, 14, 10, 4, 6, 20, 0, 0, 36, 4, 14, 0, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_997568935 {n : ℕ} (hlo : 997568935 ≤ n) (hhi : n ≤ 997947729) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 997947729 [8, 8, 2, 72, 26, 14, 6, 2, 4, 12, 44, 12, 22, 8, 6, 0, 18, 78, 20, 18, 66, 0, 68, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_997947730 {n : ℕ} (hlo : 997947730 ≤ n) (hhi : n ≤ 998326575) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 998326575 [36, 34, 6, 26, 32, 32, 18, 16, 4, 62, 34, 10, 6, 14, 18, 24, 30, 62, 6, 54, 10, 8, 24, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_998326576 {n : ℕ} (hlo : 998326576 ≤ n) (hhi : n ≤ 998705568) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 998705568 [84, 22, 24, 16, 0, 2, 12, 28, 14, 6, 10, 20, 4, 28, 14, 22, 24, 2, 10, 24, 0, 24, 20, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_998705569 {n : ℕ} (hlo : 998705569 ≤ n) (hhi : n ≤ 999084586) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 999084586 [44, 18, 20, 34, 68, 12, 54, 8, 18, 38, 6, 44, 34, 6, 12, 24, 10, 6, 0, 30, 18, 6, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_999084587 {n : ℕ} (hlo : 999084587 ≤ n) (hhi : n ≤ 999463747) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 999463747 [16, 0, 28, 2, 56, 2, 14, 28, 24, 8, 16, 18, 4, 10, 0, 78, 10, 0, 6, 2, 6, 34, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_999463748 {n : ℕ} (hlo : 999463748 ≤ n) (hhi : n ≤ 999842977) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 999842977 [14, 26, 16, 8, 12, 10, 4, 22, 28, 16, 2, 18, 4, 46, 10, 62, 4, 8, 22, 8, 40, 8, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_999842978 {n : ℕ} (hlo : 999842978 ≤ n) (hhi : n ≤ 1000000000) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 1000000000 [38, 20, 2, 2, 20, 22, 34, 4, 44, 6] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro n hlo hhi
  by_cases h987367262 : n ≤ 987744205
  · exact covered_987367262 (by omega) h987367262
  by_cases h987744206 : n ≤ 988121179
  · exact covered_987744206 (by omega) h987744206
  by_cases h988121180 : n ≤ 988498207
  · exact covered_988121180 (by omega) h988121180
  by_cases h988498208 : n ≤ 988875367
  · exact covered_988498208 (by omega) h988498208
  by_cases h988875368 : n ≤ 989252532
  · exact covered_988875368 (by omega) h988875368
  by_cases h989252533 : n ≤ 989629828
  · exact covered_989252533 (by omega) h989252533
  by_cases h989629829 : n ≤ 990007174
  · exact covered_989629829 (by omega) h989629829
  by_cases h990007175 : n ≤ 990384649
  · exact covered_990007175 (by omega) h990007175
  by_cases h990384650 : n ≤ 990762070
  · exact covered_990384650 (by omega) h990384650
  by_cases h990762071 : n ≤ 991139530
  · exact covered_990762071 (by omega) h990762071
  by_cases h991139531 : n ≤ 991517130
  · exact covered_991139531 (by omega) h991139531
  by_cases h991517131 : n ≤ 991894869
  · exact covered_991517131 (by omega) h991517131
  by_cases h991894870 : n ≤ 992272629
  · exact covered_991894870 (by omega) h991894870
  by_cases h992272630 : n ≤ 992650485
  · exact covered_992272630 (by omega) h992272630
  by_cases h992650486 : n ≤ 993028411
  · exact covered_992650486 (by omega) h992650486
  by_cases h993028412 : n ≤ 993406351
  · exact covered_993028412 (by omega) h993028412
  by_cases h993406352 : n ≤ 993784399
  · exact covered_993406352 (by omega) h993406352
  by_cases h993784400 : n ≤ 994162537
  · exact covered_993784400 (by omega) h993784400
  by_cases h994162538 : n ≤ 994540738
  · exact covered_994162538 (by omega) h994162538
  by_cases h994540739 : n ≤ 994919022
  · exact covered_994540739 (by omega) h994540739
  by_cases h994919023 : n ≤ 995297403
  · exact covered_994919023 (by omega) h994919023
  by_cases h995297404 : n ≤ 995675772
  · exact covered_995297404 (by omega) h995297404
  by_cases h995675773 : n ≤ 996054202
  · exact covered_995675773 (by omega) h995675773
  by_cases h996054203 : n ≤ 996432778
  · exact covered_996054203 (by omega) h996054203
  by_cases h996432779 : n ≤ 996811396
  · exact covered_996432779 (by omega) h996432779
  by_cases h996811397 : n ≤ 997190110
  · exact covered_996811397 (by omega) h996811397
  by_cases h997190111 : n ≤ 997568934
  · exact covered_997190111 (by omega) h997190111
  by_cases h997568935 : n ≤ 997947729
  · exact covered_997568935 (by omega) h997568935
  by_cases h997947730 : n ≤ 998326575
  · exact covered_997947730 (by omega) h997947730
  by_cases h998326576 : n ≤ 998705568
  · exact covered_998326576 (by omega) h998326576
  by_cases h998705569 : n ≤ 999084586
  · exact covered_998705569 (by omega) h998705569
  by_cases h999084587 : n ≤ 999463747
  · exact covered_999084587 (by omega) h999084587
  by_cases h999463748 : n ≤ 999842977
  · exact covered_999463748 (by omega) h999463748
  exact covered_999842978 (by omega) hhi
