import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1

/-!
# Prime windows from 697,790,094 through 708,416,523
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_697790094 {n : ℕ} (hlo : 697790094 ≤ n) (hhi : n ≤ 698106979) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 698106979 [4, 42, 0, 24, 0, 14, 30, 36, 0, 18, 16, 0, 10, 14, 12, 8, 14, 0, 34, 4, 8, 0, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_698106980 {n : ℕ} (hlo : 698106980 ≤ n) (hhi : n ≤ 698423945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 698423945 [2, 14, 4, 8, 36, 4, 6, 2, 46, 2, 20, 14, 4, 12, 2, 10, 0, 12, 14, 24, 22, 14, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_698423946 {n : ℕ} (hlo : 698423946 ≤ n) (hhi : n ≤ 698740957) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 698740957 [4, 0, 6, 0, 0, 24, 6, 8, 10, 16, 8, 14, 2, 14, 18, 22, 6, 34, 36, 4, 8, 10, 0, 94] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_698740958 {n : ℕ} (hlo : 698740958 ≤ n) (hhi : n ≤ 699057931) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 699057931 [22, 10, 24, 14, 12, 60, 30, 4, 24, 22, 44, 8, 0, 28, 0, 20, 34, 22, 10, 62, 18, 82, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_699057932 {n : ℕ} (hlo : 699057932 ≤ n) (hhi : n ≤ 699375059) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 699375059 [52, 6, 6, 22, 44, 6, 0, 0, 6, 14, 2, 12, 26, 26, 40, 2, 8, 2, 6, 62, 24, 2, 18, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_699375060 {n : ℕ} (hlo : 699375060 ≤ n) (hhi : n ≤ 699692236) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 699692236 [16, 12, 14, 30, 42, 16, 24, 8, 28, 4, 8, 8, 2, 2, 8, 42, 2, 60, 2, 54, 28, 2, 6, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_699692237 {n : ℕ} (hlo : 699692237 ≤ n) (hhi : n ≤ 700009442) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 700009442 [10, 66, 16, 12, 6, 0, 60, 14, 30, 8, 24, 26, 20, 46, 6, 26, 50, 0, 16, 2, 16, 30, 38, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_700009443 {n : ℕ} (hlo : 700009443 ≤ n) (hhi : n ≤ 700326803) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 700326803 [4, 0, 12, 36, 20, 24, 18, 0, 40, 10, 18, 8, 2, 10, 18, 8, 20, 0, 22, 22, 4, 34, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_700326804 {n : ℕ} (hlo : 700326804 ≤ n) (hhi : n ≤ 700644131) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 700644131 [0, 84, 12, 6, 0, 12, 36, 18, 10, 52, 0, 28, 20, 68, 6, 40, 14, 4, 80, 6, 20, 24, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_700644132 {n : ℕ} (hlo : 700644132 ≤ n) (hhi : n ≤ 700961561) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 700961561 [0, 102, 16, 18, 2, 16, 0, 0, 8, 0, 16, 30, 8, 4, 14, 30, 20, 66, 22, 38, 16, 22, 6, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_700961562 {n : ℕ} (hlo : 700961562 ≤ n) (hhi : n ≤ 701279126) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 701279126 [0, 48, 0, 10, 66, 2, 6, 18, 10, 4, 6, 10, 0, 38, 16, 2, 2, 8, 28, 6, 2, 18, 70, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_701279127 {n : ℕ} (hlo : 701279127 ≤ n) (hhi : n ≤ 701596733) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 701596733 [0, 16, 12, 26, 24, 4, 42, 8, 54, 14, 6, 56, 10, 14, 12, 22, 12, 0, 4, 28, 28, 2, 30, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_701596734 {n : ℕ} (hlo : 701596734 ≤ n) (hhi : n ≤ 701914433) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 701914433 [10, 36, 30, 0, 2, 10, 36, 2, 0, 12, 32, 4, 12, 52, 8, 24, 10, 14, 0, 4, 22, 32, 46, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_701914434 {n : ℕ} (hlo : 701914434 ≤ n) (hhi : n ≤ 702232231) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 702232231 [10, 0, 0, 38, 6, 6, 64, 12, 30, 4, 0, 40, 18, 20, 4, 6, 20, 12, 20, 22, 6, 2, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_702232232 {n : ℕ} (hlo : 702232232 ≤ n) (hhi : n ≤ 702550102) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 702550102 [4, 0, 10, 54, 14, 10, 14, 18, 6, 0, 4, 48, 16, 38, 8, 0, 4, 32, 12, 44, 6, 8, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_702550103 {n : ℕ} (hlo : 702550103 ≤ n) (hhi : n ≤ 702868009) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 702868009 [16, 6, 0, 4, 8, 4, 14, 42, 4, 20, 10, 14, 44, 0, 14, 10, 0, 4, 10, 30, 20, 114, 16, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_702868010 {n : ℕ} (hlo : 702868010 ≤ n) (hhi : n ≤ 703186007) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 703186007 [10, 12, 6, 0, 10, 8, 10, 8, 0, 44, 6, 2, 26, 52, 0, 8, 14, 100, 12, 8, 12, 8, 22, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_703186008 {n : ℕ} (hlo : 703186008 ≤ n) (hhi : n ≤ 703504087) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 703504087 [42, 12, 42, 46, 0, 12, 18, 0, 2, 2, 2, 14, 42, 10, 6, 38, 14, 22, 6, 10, 4, 4, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_703504088 {n : ℕ} (hlo : 703504088 ≤ n) (hhi : n ≤ 703822259) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 703822259 [2, 2, 12, 18, 6, 12, 46, 66, 8, 6, 38, 2, 10, 6, 4, 0, 10, 8, 4, 24, 4, 16, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_703822260 {n : ℕ} (hlo : 703822260 ≤ n) (hhi : n ≤ 704140469) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 704140469 [0, 30, 0, 4, 2, 22, 20, 6, 4, 2, 4, 44, 2, 6, 2, 22, 8, 34, 20, 12, 104, 10, 4, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_704140470 {n : ℕ} (hlo : 704140470 ≤ n) (hhi : n ≤ 704458760) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 704458760 [18, 22, 24, 12, 12, 20, 6, 10, 2, 0, 8, 2, 38, 8, 2, 16, 14, 2, 4, 12, 22, 52, 62, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_704458761 {n : ℕ} (hlo : 704458761 ≤ n) (hhi : n ≤ 704777074) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 704777074 [64, 20, 12, 4, 24, 8, 0, 28, 32, 8, 8, 90, 16, 2, 0, 8, 10, 28, 4, 50, 46, 10, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_704777075 {n : ℕ} (hlo : 704777075 ≤ n) (hhi : n ≤ 705095432) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 705095432 [8, 18, 0, 60, 2, 4, 14, 22, 62, 8, 12, 16, 14, 32, 92, 60, 2, 60, 10, 2, 12, 4, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_705095433 {n : ℕ} (hlo : 705095433 ≤ n) (hhi : n ≤ 705413914) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 705413914 [58, 0, 38, 0, 16, 2, 4, 2, 16, 62, 14, 4, 6, 8, 10, 0, 10, 28, 58, 40, 38, 12, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_705413915 {n : ℕ} (hlo : 705413915 ≤ n) (hhi : n ≤ 705732469) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 705732469 [38, 36, 36, 2, 24, 0, 28, 18, 36, 10, 6, 16, 32, 26, 0, 4, 14, 14, 18, 20, 4, 12, 10, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_705732470 {n : ℕ} (hlo : 705732470 ≤ n) (hhi : n ≤ 706050994) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 706050994 [28, 66, 4, 32, 40, 50, 0, 22, 14, 6, 10, 60, 10, 8, 12, 20, 10, 40, 16, 40, 4, 80, 0, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_706050995 {n : ℕ} (hlo : 706050995 ≤ n) (hhi : n ≤ 706369700) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 706369700 [10, 6, 12, 34, 14, 34, 30, 8, 0, 20, 8, 26, 6, 16, 42, 14, 22, 14, 12, 2, 34, 4, 12, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_706369701 {n : ℕ} (hlo : 706369701 ≤ n) (hhi : n ≤ 706688465) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 706688465 [0, 12, 66, 4, 8, 24, 10, 0, 44, 38, 12, 38, 14, 2, 20, 10, 2, 20, 18, 4, 20, 12, 46, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_706688466 {n : ℕ} (hlo : 706688466 ≤ n) (hhi : n ≤ 707007353) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 707007353 [58, 32, 4, 2, 28, 0, 6, 2, 4, 34, 14, 0, 16, 26, 8, 18, 2, 42, 4, 20, 4, 6, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_707007354 {n : ℕ} (hlo : 707007354 ≤ n) (hhi : n ≤ 707326324) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 707326324 [34, 2, 6, 24, 16, 2, 4, 6, 8, 14, 2, 6, 4, 12, 16, 2, 6, 16, 48, 2, 0, 22, 28, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_707326325 {n : ℕ} (hlo : 707326325 ≤ n) (hhi : n ≤ 707645366) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 707645366 [10, 0, 6, 36, 10, 6, 6, 2, 34, 50, 50, 4, 8, 2, 12, 20, 8, 4, 0, 2, 0, 10, 4, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_707645367 {n : ℕ} (hlo : 707645367 ≤ n) (hhi : n ≤ 707964358) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 707964358 [22, 14, 18, 30, 6, 0, 4, 30, 42, 28, 36, 16, 12, 8, 26, 46, 66, 0, 56, 24, 14, 46, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_707964359 {n : ℕ} (hlo : 707964359 ≤ n) (hhi : n ≤ 708283532) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 708283532 [4, 12, 22, 42, 24, 0, 0, 0, 2, 2, 0, 94, 20, 6, 4, 32, 2, 4, 20, 18, 4, 20, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_708283533 {n : ℕ} (hlo : 708283533 ≤ n) (hhi : n ≤ 708416523) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 708416523 [22, 2, 66, 0, 0, 18, 10, 8, 40, 16] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro n hlo hhi
  by_cases h697790094 : n ≤ 698106979
  · exact covered_697790094 (by omega) h697790094
  by_cases h698106980 : n ≤ 698423945
  · exact covered_698106980 (by omega) h698106980
  by_cases h698423946 : n ≤ 698740957
  · exact covered_698423946 (by omega) h698423946
  by_cases h698740958 : n ≤ 699057931
  · exact covered_698740958 (by omega) h698740958
  by_cases h699057932 : n ≤ 699375059
  · exact covered_699057932 (by omega) h699057932
  by_cases h699375060 : n ≤ 699692236
  · exact covered_699375060 (by omega) h699375060
  by_cases h699692237 : n ≤ 700009442
  · exact covered_699692237 (by omega) h699692237
  by_cases h700009443 : n ≤ 700326803
  · exact covered_700009443 (by omega) h700009443
  by_cases h700326804 : n ≤ 700644131
  · exact covered_700326804 (by omega) h700326804
  by_cases h700644132 : n ≤ 700961561
  · exact covered_700644132 (by omega) h700644132
  by_cases h700961562 : n ≤ 701279126
  · exact covered_700961562 (by omega) h700961562
  by_cases h701279127 : n ≤ 701596733
  · exact covered_701279127 (by omega) h701279127
  by_cases h701596734 : n ≤ 701914433
  · exact covered_701596734 (by omega) h701596734
  by_cases h701914434 : n ≤ 702232231
  · exact covered_701914434 (by omega) h701914434
  by_cases h702232232 : n ≤ 702550102
  · exact covered_702232232 (by omega) h702232232
  by_cases h702550103 : n ≤ 702868009
  · exact covered_702550103 (by omega) h702550103
  by_cases h702868010 : n ≤ 703186007
  · exact covered_702868010 (by omega) h702868010
  by_cases h703186008 : n ≤ 703504087
  · exact covered_703186008 (by omega) h703186008
  by_cases h703504088 : n ≤ 703822259
  · exact covered_703504088 (by omega) h703504088
  by_cases h703822260 : n ≤ 704140469
  · exact covered_703822260 (by omega) h703822260
  by_cases h704140470 : n ≤ 704458760
  · exact covered_704140470 (by omega) h704140470
  by_cases h704458761 : n ≤ 704777074
  · exact covered_704458761 (by omega) h704458761
  by_cases h704777075 : n ≤ 705095432
  · exact covered_704777075 (by omega) h704777075
  by_cases h705095433 : n ≤ 705413914
  · exact covered_705095433 (by omega) h705095433
  by_cases h705413915 : n ≤ 705732469
  · exact covered_705413915 (by omega) h705413915
  by_cases h705732470 : n ≤ 706050994
  · exact covered_705732470 (by omega) h705732470
  by_cases h706050995 : n ≤ 706369700
  · exact covered_706050995 (by omega) h706050995
  by_cases h706369701 : n ≤ 706688465
  · exact covered_706369701 (by omega) h706369701
  by_cases h706688466 : n ≤ 707007353
  · exact covered_706688466 (by omega) h706688466
  by_cases h707007354 : n ≤ 707326324
  · exact covered_707007354 (by omega) h707007354
  by_cases h707326325 : n ≤ 707645366
  · exact covered_707326325 (by omega) h707326325
  by_cases h707645367 : n ≤ 707964358
  · exact covered_707645367 (by omega) h707645367
  by_cases h707964359 : n ≤ 708283532
  · exact covered_707964359 (by omega) h707964359
  exact covered_708283533 (by omega) hhi
