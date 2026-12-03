import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-!
# Prime windows from 153,793,722 through 158,794,590
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_153793722 {n : ℕ} (hlo : 153793722 ≤ n) (hhi : n ≤ 153942372) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 153942372 [12, 4, 2, 2, 14, 10, 14, 18, 28, 2, 40, 56, 10, 16, 46, 28, 30, 2, 48, 0, 6, 32, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_153942373 {n : ℕ} (hlo : 153942373 ≤ n) (hhi : n ≤ 154091151) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 154091151 [26, 4, 4, 30, 2, 8, 20, 10, 0, 8, 22, 6, 10, 2, 42, 8, 22, 48, 0, 6, 12, 4, 14, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_154091152 {n : ℕ} (hlo : 154091152 ≤ n) (hhi : n ≤ 154240008) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 154240008 [12, 2, 8, 6, 38, 14, 8, 14, 16, 14, 28, 8, 0, 26, 4, 24, 2, 18, 4, 0, 20, 30, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_154240009 {n : ℕ} (hlo : 154240009 ≤ n) (hhi : n ≤ 154388874) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 154388874 [18, 6, 8, 58, 26, 0, 8, 38, 22, 50, 16, 14, 40, 22, 0, 4, 14, 30, 6, 0, 4, 26, 16, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_154388875 {n : ℕ} (hlo : 154388875 ≤ n) (hhi : n ≤ 154537854) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 154537854 [2, 46, 14, 16, 0, 16, 14, 26, 6, 16, 4, 26, 4, 36, 2, 0, 44, 6, 12, 22, 0, 6, 12, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_154537855 {n : ℕ} (hlo : 154537855 ≤ n) (hhi : n ≤ 154686927) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 154686927 [32, 52, 8, 16, 6, 16, 8, 20, 0, 8, 10, 22, 12, 20, 10, 0, 8, 6, 4, 8, 10, 6, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_154686928 {n : ℕ} (hlo : 154686928 ≤ n) (hhi : n ≤ 154836083) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 154836083 [6, 8, 8, 2, 0, 2, 14, 4, 6, 16, 2, 0, 14, 10, 18, 8, 16, 24, 52, 54, 24, 0, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_154836084 {n : ℕ} (hlo : 154836084 ≤ n) (hhi : n ≤ 154985310) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 154985310 [30, 22, 8, 2, 4, 6, 22, 12, 28, 14, 2, 4, 6, 4, 14, 16, 24, 2, 6, 8, 0, 0, 18, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_154985311 {n : ℕ} (hlo : 154985311 ≤ n) (hhi : n ≤ 155134541) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 155134541 [54, 38, 2, 2, 0, 14, 14, 26, 2, 52, 8, 6, 20, 6, 14, 0, 74, 18, 6, 28, 24, 6, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_155134542 {n : ℕ} (hlo : 155134542 ≤ n) (hhi : n ≤ 155283872) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 155283872 [10, 0, 4, 2, 90, 14, 2, 8, 2, 32, 28, 12, 2, 4, 64, 22, 36, 2, 2, 22, 12, 0, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_155283873 {n : ℕ} (hlo : 155283873 ≤ n) (hhi : n ≤ 155433255) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 155433255 [18, 12, 38, 44, 0, 14, 10, 8, 14, 12, 12, 46, 50, 18, 10, 16, 16, 28, 22, 6, 6, 2, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_155433256 {n : ℕ} (hlo : 155433256 ≤ n) (hhi : n ≤ 155582760) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 155582760 [2, 18, 0, 8, 4, 50, 14, 2, 0, 14, 10, 30, 10, 16, 10, 16, 2, 0, 34, 0, 0, 0, 42, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_155582761 {n : ℕ} (hlo : 155582761 ≤ n) (hhi : n ≤ 155732250) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 155732250 [12, 0, 10, 38, 0, 46, 8, 6, 10, 24, 6, 2, 28, 18, 4, 8, 46, 28, 36, 90, 0, 36, 0, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_155732251 {n : ℕ} (hlo : 155732251 ≤ n) (hhi : n ≤ 155881901) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 155881901 [8, 0, 6, 8, 8, 8, 2, 16, 26, 8, 32, 0, 14, 16, 16, 10, 48, 16, 0, 6, 18, 30, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_155881902 {n : ℕ} (hlo : 155881902 ≤ n) (hhi : n ≤ 156031640) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 156031640 [16, 2, 26, 2, 50, 18, 2, 4, 6, 28, 16, 2, 4, 4, 0, 10, 4, 16, 6, 18, 12, 12, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_156031641 {n : ℕ} (hlo : 156031641 ≤ n) (hhi : n ≤ 156181400) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 156181400 [48, 6, 32, 32, 26, 14, 8, 14, 14, 20, 28, 32, 6, 16, 8, 10, 4, 4, 2, 16, 6, 2, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_156181401 {n : ℕ} (hlo : 156181401 ≤ n) (hhi : n ≤ 156331208) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 156331208 [4, 18, 28, 2, 6, 8, 44, 10, 68, 8, 2, 4, 6, 22, 10, 10, 20, 36, 24, 52, 36, 2, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_156331209 {n : ℕ} (hlo : 156331209 ≤ n) (hhi : n ≤ 156481116) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 156481116 [10, 2, 0, 2, 6, 10, 12, 26, 10, 2, 32, 2, 6, 10, 28, 2, 24, 14, 40, 42, 78, 0, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_156481117 {n : ℕ} (hlo : 156481117 ≤ n) (hhi : n ≤ 156631041) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 156631041 [6, 14, 4, 52, 20, 42, 4, 68, 38, 6, 8, 0, 2, 6, 2, 10, 12, 16, 34, 52, 20, 12, 34, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_156631042 {n : ℕ} (hlo : 156631042 ≤ n) (hhi : n ≤ 156781142) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 156781142 [0, 18, 0, 4, 6, 2, 4, 0, 26, 10, 0, 22, 34, 0, 14, 18, 10, 8, 10, 32, 12, 18, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_156781143 {n : ℕ} (hlo : 156781143 ≤ n) (hhi : n ≤ 156931185) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 156931185 [6, 24, 100, 14, 10, 8, 84, 22, 8, 14, 8, 8, 10, 10, 0, 16, 22, 16, 10, 36, 30, 30, 16, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_156931186 {n : ℕ} (hlo : 156931186 ≤ n) (hhi : n ≤ 157081380) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 157081380 [8, 10, 6, 10, 2, 0, 2, 2, 4, 32, 14, 32, 6, 44, 36, 10, 8, 18, 2, 2, 24, 4, 54, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_157081381 {n : ℕ} (hlo : 157081381 ≤ n) (hhi : n ≤ 157231619) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 157231619 [32, 30, 28, 28, 6, 46, 2, 0, 16, 0, 22, 14, 0, 38, 6, 2, 6, 10, 58, 28, 26, 6, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_157231620 {n : ℕ} (hlo : 157231620 ≤ n) (hhi : n ≤ 157381982) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 157381982 [0, 6, 10, 2, 16, 12, 58, 2, 2, 6, 28, 46, 34, 4, 16, 10, 20, 0, 8, 0, 6, 8, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_157381983 {n : ℕ} (hlo : 157381983 ≤ n) (hhi : n ≤ 157532324) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 157532324 [34, 20, 0, 0, 10, 18, 40, 84, 8, 50, 4, 22, 20, 24, 26, 10, 70, 4, 0, 22, 2, 6, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_157532325 {n : ℕ} (hlo : 157532325 ≤ n) (hhi : n ≤ 157682750) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 157682750 [12, 10, 2, 26, 2, 2, 54, 34, 2, 26, 66, 52, 22, 34, 12, 8, 6, 14, 18, 30, 46, 0, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_157682751 {n : ℕ} (hlo : 157682751 ≤ n) (hhi : n ≤ 157833252) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 157833252 [4, 2, 0, 0, 2, 58, 18, 16, 54, 34, 2, 20, 4, 0, 40, 22, 10, 2, 88, 30, 24, 8, 10, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_157833253 {n : ℕ} (hlo : 157833253 ≤ n) (hhi : n ≤ 157983875) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 157983875 [12, 0, 2, 8, 26, 0, 2, 10, 2, 42, 26, 10, 0, 28, 34, 2, 18, 28, 26, 8, 4, 0, 50, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_157983876 {n : ℕ} (hlo : 157983876 ≤ n) (hhi : n ≤ 158134574) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 158134574 [24, 4, 12, 70, 8, 0, 8, 14, 20, 8, 20, 4, 30, 34, 26, 4, 34, 16, 0, 12, 0, 10, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_158134575 {n : ℕ} (hlo : 158134575 ≤ n) (hhi : n ≤ 158285322) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 158285322 [16, 12, 14, 8, 24, 14, 22, 24, 4, 2, 6, 90, 50, 0, 2, 30, 4, 10, 4, 24, 10, 2, 24, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_158285323 {n : ℕ} (hlo : 158285323 ≤ n) (hhi : n ≤ 158436137) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 158436137 [26, 30, 0, 26, 42, 20, 32, 52, 12, 34, 0, 6, 32, 10, 16, 12, 20, 0, 28, 12, 4, 2, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_158436138 {n : ℕ} (hlo : 158436138 ≤ n) (hhi : n ≤ 158586951) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 158586951 [46, 0, 8, 24, 4, 6, 10, 26, 14, 0, 20, 4, 12, 20, 88, 12, 82, 76, 28, 12, 12, 6, 10, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_158586952 {n : ℕ} (hlo : 158586952 ≤ n) (hhi : n ≤ 158737961) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 158737961 [26, 10, 14, 20, 6, 40, 8, 0, 34, 24, 4, 14, 6, 4, 2, 0, 4, 40, 26, 2, 18, 4, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_158737962 {n : ℕ} (hlo : 158737962 ≤ n) (hhi : n ≤ 158794590) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 158794590 [36, 10, 8, 12, 4, 2, 2, 18, 64] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h153793722 : n ≤ 153942372
  · exact covered_153793722 (by omega) h153793722
  by_cases h153942373 : n ≤ 154091151
  · exact covered_153942373 (by omega) h153942373
  by_cases h154091152 : n ≤ 154240008
  · exact covered_154091152 (by omega) h154091152
  by_cases h154240009 : n ≤ 154388874
  · exact covered_154240009 (by omega) h154240009
  by_cases h154388875 : n ≤ 154537854
  · exact covered_154388875 (by omega) h154388875
  by_cases h154537855 : n ≤ 154686927
  · exact covered_154537855 (by omega) h154537855
  by_cases h154686928 : n ≤ 154836083
  · exact covered_154686928 (by omega) h154686928
  by_cases h154836084 : n ≤ 154985310
  · exact covered_154836084 (by omega) h154836084
  by_cases h154985311 : n ≤ 155134541
  · exact covered_154985311 (by omega) h154985311
  by_cases h155134542 : n ≤ 155283872
  · exact covered_155134542 (by omega) h155134542
  by_cases h155283873 : n ≤ 155433255
  · exact covered_155283873 (by omega) h155283873
  by_cases h155433256 : n ≤ 155582760
  · exact covered_155433256 (by omega) h155433256
  by_cases h155582761 : n ≤ 155732250
  · exact covered_155582761 (by omega) h155582761
  by_cases h155732251 : n ≤ 155881901
  · exact covered_155732251 (by omega) h155732251
  by_cases h155881902 : n ≤ 156031640
  · exact covered_155881902 (by omega) h155881902
  by_cases h156031641 : n ≤ 156181400
  · exact covered_156031641 (by omega) h156031641
  by_cases h156181401 : n ≤ 156331208
  · exact covered_156181401 (by omega) h156181401
  by_cases h156331209 : n ≤ 156481116
  · exact covered_156331209 (by omega) h156331209
  by_cases h156481117 : n ≤ 156631041
  · exact covered_156481117 (by omega) h156481117
  by_cases h156631042 : n ≤ 156781142
  · exact covered_156631042 (by omega) h156631042
  by_cases h156781143 : n ≤ 156931185
  · exact covered_156781143 (by omega) h156781143
  by_cases h156931186 : n ≤ 157081380
  · exact covered_156931186 (by omega) h156931186
  by_cases h157081381 : n ≤ 157231619
  · exact covered_157081381 (by omega) h157081381
  by_cases h157231620 : n ≤ 157381982
  · exact covered_157231620 (by omega) h157231620
  by_cases h157381983 : n ≤ 157532324
  · exact covered_157381983 (by omega) h157381983
  by_cases h157532325 : n ≤ 157682750
  · exact covered_157532325 (by omega) h157532325
  by_cases h157682751 : n ≤ 157833252
  · exact covered_157682751 (by omega) h157682751
  by_cases h157833253 : n ≤ 157983875
  · exact covered_157833253 (by omega) h157833253
  by_cases h157983876 : n ≤ 158134574
  · exact covered_157983876 (by omega) h157983876
  by_cases h158134575 : n ≤ 158285322
  · exact covered_158134575 (by omega) h158134575
  by_cases h158285323 : n ≤ 158436137
  · exact covered_158285323 (by omega) h158285323
  by_cases h158436138 : n ≤ 158586951
  · exact covered_158436138 (by omega) h158436138
  by_cases h158586952 : n ≤ 158737961
  · exact covered_158586952 (by omega) h158586952
  exact covered_158737962 (by omega) hhi
