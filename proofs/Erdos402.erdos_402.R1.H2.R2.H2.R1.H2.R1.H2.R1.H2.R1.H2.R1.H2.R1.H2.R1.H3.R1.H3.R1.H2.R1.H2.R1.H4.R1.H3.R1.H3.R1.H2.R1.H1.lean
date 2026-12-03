import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

/-!
# Prime windows from 889,248,136 through 901,224,172
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_889248136 {n : ℕ} (hlo : 889248136 ≤ n) (hhi : n ≤ 889605873) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 889605873 [8, 44, 50, 12, 28, 36, 4, 4, 4, 4, 6, 16, 2, 16, 8, 12, 0, 4, 14, 4, 0, 24, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_889605874 {n : ℕ} (hlo : 889605874 ≤ n) (hhi : n ≤ 889963557) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 889963557 [24, 8, 44, 62, 34, 24, 42, 38, 4, 10, 10, 54, 70, 14, 32, 0, 24, 10, 6, 12, 0, 2, 36, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_889963558 {n : ℕ} (hlo : 889963558 ≤ n) (hhi : n ≤ 890321311) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 890321311 [14, 12, 8, 182, 14, 26, 52, 10, 28, 4, 16, 42, 32, 6, 18, 42, 0, 12, 22, 2, 6, 18, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_890321312 {n : ℕ} (hlo : 890321312 ≤ n) (hhi : n ≤ 890679192) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 890679192 [14, 2, 94, 6, 20, 16, 4, 2, 18, 38, 16, 4, 0, 34, 18, 10, 12, 6, 36, 26, 0, 36, 40, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_890679193 {n : ℕ} (hlo : 890679193 ≤ n) (hhi : n ≤ 891037147) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 891037147 [32, 48, 14, 8, 38, 4, 26, 28, 28, 8, 12, 4, 28, 2, 42, 30, 0, 16, 0, 14, 60, 0, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_891037148 {n : ℕ} (hlo : 891037148 ≤ n) (hhi : n ≤ 891395157) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 891395157 [76, 8, 14, 2, 26, 6, 38, 40, 4, 64, 22, 4, 10, 22, 12, 18, 4, 24, 2, 6, 16, 42, 0, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_891395158 {n : ℕ} (hlo : 891395158 ≤ n) (hhi : n ≤ 891753211) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 891753211 [8, 8, 8, 6, 98, 50, 8, 4, 0, 64, 8, 12, 20, 40, 18, 30, 48, 0, 48, 24, 4, 24, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_891753212 {n : ℕ} (hlo : 891753212 ≤ n) (hhi : n ≤ 892111359) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 892111359 [4, 14, 2, 24, 14, 22, 54, 6, 46, 38, 4, 12, 80, 78, 4, 22, 0, 14, 10, 0, 24, 0, 14, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_892111360 {n : ℕ} (hlo : 892111360 ≤ n) (hhi : n ≤ 892469646) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 892469646 [30, 2, 16, 8, 0, 62, 14, 0, 14, 10, 10, 4, 10, 12, 22, 34, 24, 2, 16, 8, 4, 8, 34, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_892469647 {n : ℕ} (hlo : 892469647 ≤ n) (hhi : n ≤ 892828006) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 892828006 [2, 0, 10, 30, 26, 44, 8, 6, 38, 18, 2, 6, 26, 18, 8, 0, 8, 24, 10, 0, 2, 36, 4, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_892828007 {n : ℕ} (hlo : 892828007 ≤ n) (hhi : n ≤ 893186413) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 893186413 [26, 8, 76, 2, 26, 14, 2, 4, 22, 16, 28, 32, 30, 26, 4, 6, 20, 10, 0, 32, 0, 12, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_893186414 {n : ℕ} (hlo : 893186414 ≤ n) (hhi : n ≤ 893544880) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 893544880 [40, 6, 20, 4, 20, 18, 26, 24, 26, 28, 10, 0, 34, 22, 14, 6, 0, 56, 16, 6, 8, 16, 14, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_893544881 {n : ℕ} (hlo : 893544881 ≤ n) (hhi : n ≤ 893903455) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 893903455 [20, 8, 4, 14, 12, 4, 0, 0, 22, 10, 16, 26, 16, 12, 26, 38, 48, 22, 6, 2, 16, 24, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_893903456 {n : ℕ} (hlo : 893903456 ≤ n) (hhi : n ≤ 894261994) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 894261994 [4, 6, 20, 4, 24, 44, 28, 10, 62, 4, 24, 38, 12, 26, 30, 24, 6, 22, 6, 6, 0, 92, 78, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_894261995 {n : ℕ} (hlo : 894261995 ≤ n) (hhi : n ≤ 894620680) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 894620680 [26, 8, 4, 0, 14, 4, 56, 10, 2, 28, 36, 4, 8, 24, 32, 0, 0, 20, 40, 0, 66, 18, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_894620681 {n : ℕ} (hlo : 894620681 ≤ n) (hhi : n ≤ 894979357) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 894979357 [20, 10, 66, 2, 4, 12, 10, 80, 34, 36, 44, 22, 10, 22, 40, 26, 18, 10, 12, 26, 6, 16, 24, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_894979358 {n : ℕ} (hlo : 894979358 ≤ n) (hhi : n ≤ 895338246) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 895338246 [32, 28, 32, 8, 20, 6, 8, 30, 2, 30, 10, 10, 16, 8, 12, 0, 4, 14, 4, 2, 18, 4, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_895338247 {n : ℕ} (hlo : 895338247 ≤ n) (hhi : n ≤ 895697094) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 895697094 [0, 8, 14, 22, 38, 14, 20, 74, 10, 12, 8, 48, 4, 44, 16, 50, 40, 8, 10, 6, 0, 48, 36, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_895697095 {n : ℕ} (hlo : 895697095 ≤ n) (hhi : n ≤ 896056134) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 896056134 [38, 0, 10, 8, 2, 8, 0, 12, 28, 2, 0, 40, 10, 4, 20, 6, 2, 16, 6, 6, 50, 22, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_896056135 {n : ℕ} (hlo : 896056135 ≤ n) (hhi : n ≤ 896415145) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 896415145 [0, 38, 2, 14, 10, 6, 8, 28, 46, 6, 32, 6, 68, 18, 20, 20, 16, 32, 6, 0, 54, 52, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_896415146 {n : ℕ} (hlo : 896415146 ≤ n) (hhi : n ≤ 896774262) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 896774262 [8, 38, 20, 8, 28, 0, 20, 4, 4, 4, 12, 14, 46, 12, 26, 30, 14, 6, 22, 56, 10, 32, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_896774263 {n : ℕ} (hlo : 896774263 ≤ n) (hhi : n ≤ 897133450) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 897133450 [8, 36, 4, 32, 0, 46, 6, 24, 50, 16, 0, 10, 8, 0, 32, 14, 4, 8, 12, 30, 22, 12, 38, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_897133451 {n : ℕ} (hlo : 897133451 ≤ n) (hhi : n ≤ 897492661) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 897492661 [2, 22, 2, 80, 0, 14, 2, 0, 8, 0, 88, 14, 132, 14, 18, 82, 12, 6, 0, 26, 10, 0, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_897492662 {n : ℕ} (hlo : 897492662 ≤ n) (hhi : n ≤ 897851991) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 897851991 [20, 22, 0, 28, 0, 4, 6, 66, 2, 70, 6, 2, 6, 28, 80, 6, 0, 8, 0, 22, 14, 10, 2, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_897851992 {n : ℕ} (hlo : 897851992 ≤ n) (hhi : n ≤ 898211406) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 898211406 [6, 20, 2, 20, 82, 20, 6, 0, 2, 22, 82, 10, 16, 6, 8, 2, 18, 52, 12, 0, 0, 6, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_898211407 {n : ℕ} (hlo : 898211407 ≤ n) (hhi : n ≤ 898570879) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 898570879 [90, 8, 38, 2, 20, 2, 8, 10, 6, 32, 42, 28, 2, 12, 8, 12, 26, 40, 2, 0, 6, 4, 26, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_898570880 {n : ℕ} (hlo : 898570880 ≤ n) (hhi : n ≤ 898930428) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 898930428 [76, 8, 20, 8, 8, 30, 26, 4, 4, 4, 18, 4, 28, 28, 32, 14, 10, 24, 0, 0, 44, 12, 24, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_898930429 {n : ℕ} (hlo : 898930429 ≤ n) (hhi : n ≤ 899289943) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 899289943 [38, 24, 50, 50, 8, 20, 10, 38, 36, 16, 22, 56, 0, 34, 28, 4, 134, 6, 10, 2, 4, 24, 30, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_899289944 {n : ℕ} (hlo : 899289944 ≤ n) (hhi : n ≤ 899649672) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 899649672 [4, 14, 0, 38, 2, 40, 36, 12, 22, 4, 4, 20, 22, 6, 2, 20, 4, 6, 20, 4, 14, 16, 44, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_899649673 {n : ℕ} (hlo : 899649673 ≤ n) (hhi : n ≤ 900009501) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 900009501 [2, 12, 16, 2, 6, 8, 28, 4, 20, 48, 38, 0, 14, 0, 34, 4, 2, 6, 0, 24, 4, 30, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_900009502 {n : ℕ} (hlo : 900009502 ≤ n) (hhi : n ≤ 900369298) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 900369298 [14, 2, 12, 2, 8, 8, 40, 70, 10, 2, 16, 58, 4, 76, 4, 48, 2, 66, 6, 6, 42, 12, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_900369299 {n : ℕ} (hlo : 900369299 ≤ n) (hhi : n ≤ 900729180) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 900729180 [4, 12, 16, 6, 10, 0, 4, 22, 10, 22, 20, 0, 2, 18, 8, 6, 48, 24, 2, 10, 26, 18, 42, 158] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_900729181 {n : ℕ} (hlo : 900729181 ≤ n) (hhi : n ≤ 901089150) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 901089150 [20, 6, 26, 38, 14, 4, 20, 4, 28, 4, 22, 58, 8, 16, 54, 16, 2, 36, 30, 10, 12, 12, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_901089151 {n : ℕ} (hlo : 901089151 ≤ n) (hhi : n ≤ 901224172) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 901224172 [20, 18, 4, 30, 2, 26, 4, 20, 18] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h889248136 : n ≤ 889605873
  · exact covered_889248136 (by omega) h889248136
  by_cases h889605874 : n ≤ 889963557
  · exact covered_889605874 (by omega) h889605874
  by_cases h889963558 : n ≤ 890321311
  · exact covered_889963558 (by omega) h889963558
  by_cases h890321312 : n ≤ 890679192
  · exact covered_890321312 (by omega) h890321312
  by_cases h890679193 : n ≤ 891037147
  · exact covered_890679193 (by omega) h890679193
  by_cases h891037148 : n ≤ 891395157
  · exact covered_891037148 (by omega) h891037148
  by_cases h891395158 : n ≤ 891753211
  · exact covered_891395158 (by omega) h891395158
  by_cases h891753212 : n ≤ 892111359
  · exact covered_891753212 (by omega) h891753212
  by_cases h892111360 : n ≤ 892469646
  · exact covered_892111360 (by omega) h892111360
  by_cases h892469647 : n ≤ 892828006
  · exact covered_892469647 (by omega) h892469647
  by_cases h892828007 : n ≤ 893186413
  · exact covered_892828007 (by omega) h892828007
  by_cases h893186414 : n ≤ 893544880
  · exact covered_893186414 (by omega) h893186414
  by_cases h893544881 : n ≤ 893903455
  · exact covered_893544881 (by omega) h893544881
  by_cases h893903456 : n ≤ 894261994
  · exact covered_893903456 (by omega) h893903456
  by_cases h894261995 : n ≤ 894620680
  · exact covered_894261995 (by omega) h894261995
  by_cases h894620681 : n ≤ 894979357
  · exact covered_894620681 (by omega) h894620681
  by_cases h894979358 : n ≤ 895338246
  · exact covered_894979358 (by omega) h894979358
  by_cases h895338247 : n ≤ 895697094
  · exact covered_895338247 (by omega) h895338247
  by_cases h895697095 : n ≤ 896056134
  · exact covered_895697095 (by omega) h895697095
  by_cases h896056135 : n ≤ 896415145
  · exact covered_896056135 (by omega) h896056135
  by_cases h896415146 : n ≤ 896774262
  · exact covered_896415146 (by omega) h896415146
  by_cases h896774263 : n ≤ 897133450
  · exact covered_896774263 (by omega) h896774263
  by_cases h897133451 : n ≤ 897492661
  · exact covered_897133451 (by omega) h897133451
  by_cases h897492662 : n ≤ 897851991
  · exact covered_897492662 (by omega) h897492662
  by_cases h897851992 : n ≤ 898211406
  · exact covered_897851992 (by omega) h897851992
  by_cases h898211407 : n ≤ 898570879
  · exact covered_898211407 (by omega) h898211407
  by_cases h898570880 : n ≤ 898930428
  · exact covered_898570880 (by omega) h898570880
  by_cases h898930429 : n ≤ 899289943
  · exact covered_898930429 (by omega) h898930429
  by_cases h899289944 : n ≤ 899649672
  · exact covered_899289944 (by omega) h899289944
  by_cases h899649673 : n ≤ 900009501
  · exact covered_899649673 (by omega) h899649673
  by_cases h900009502 : n ≤ 900369298
  · exact covered_900009502 (by omega) h900009502
  by_cases h900369299 : n ≤ 900729180
  · exact covered_900369299 (by omega) h900369299
  by_cases h900729181 : n ≤ 901089150
  · exact covered_900729181 (by omega) h900729181
  exact covered_901089151 (by omega) hhi
