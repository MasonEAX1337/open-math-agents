import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
# Prime windows from 302,951,664 through 309,956,244
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_302951664 {n : ℕ} (hlo : 302951664 ≤ n) (hhi : n ≤ 303160359) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 303160359 [4, 2, 4, 0, 16, 30, 38, 2, 64, 4, 16, 2, 58, 12, 98, 12, 2, 2, 0, 10, 26, 16, 18, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_303160360 {n : ℕ} (hlo : 303160360 ≤ n) (hhi : n ≤ 303369213) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 303369213 [8, 2, 36, 4, 12, 20, 10, 36, 2, 8, 12, 14, 0, 2, 0, 34, 4, 2, 2, 0, 0, 48, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_303369214 {n : ℕ} (hlo : 303369214 ≤ n) (hhi : n ≤ 303578076) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 303578076 [18, 86, 2, 6, 4, 18, 10, 20, 18, 10, 16, 2, 0, 16, 20, 4, 28, 6, 4, 2, 36, 42, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_303578077 {n : ℕ} (hlo : 303578077 ≤ n) (hhi : n ≤ 303786905) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 303786905 [50, 18, 6, 14, 28, 24, 20, 2, 26, 34, 58, 8, 10, 6, 22, 8, 0, 46, 28, 90, 20, 28, 44, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_303786906 {n : ℕ} (hlo : 303786906 ≤ n) (hhi : n ≤ 303995829) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 303995829 [10, 14, 36, 38, 16, 26, 24, 46, 36, 32, 10, 24, 10, 4, 10, 8, 60, 14, 18, 12, 68, 6, 6, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_303995830 {n : ℕ} (hlo : 303995830 ≤ n) (hhi : n ≤ 304204865) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 304204865 [42, 42, 28, 6, 20, 8, 20, 28, 6, 10, 8, 12, 22, 4, 26, 24, 2, 0, 4, 134, 6, 16, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_304204866 {n : ℕ} (hlo : 304204866 ≤ n) (hhi : n ≤ 304414025) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 304414025 [4, 36, 58, 6, 4, 2, 2, 6, 16, 2, 8, 6, 10, 56, 0, 2, 40, 72, 4, 12, 0, 8, 18, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_304414026 {n : ℕ} (hlo : 304414026 ≤ n) (hhi : n ≤ 304623326) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 304623326 [10, 6, 2, 8, 20, 10, 14, 12, 14, 2, 6, 2, 0, 8, 46, 22, 10, 6, 24, 0, 4, 8, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_304623327 {n : ℕ} (hlo : 304623327 ≤ n) (hhi : n ≤ 304832688) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 304832688 [0, 0, 6, 20, 2, 4, 26, 24, 14, 2, 12, 20, 6, 10, 2, 24, 22, 22, 4, 6, 24, 0, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_304832689 {n : ℕ} (hlo : 304832689 ≤ n) (hhi : n ≤ 305042064) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 305042064 [14, 0, 14, 6, 20, 8, 14, 20, 8, 2, 60, 2, 0, 14, 10, 18, 22, 14, 2, 12, 46, 2, 66, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_305042065 {n : ℕ} (hlo : 305042065 ≤ n) (hhi : n ≤ 305251520) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 305251520 [2, 4, 4, 2, 38, 0, 2, 80, 2, 26, 6, 2, 48, 2, 22, 10, 18, 40, 12, 0, 18, 22, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_305251521 {n : ℕ} (hlo : 305251521 ≤ n) (hhi : n ≤ 305461052) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 305461052 [4, 8, 48, 20, 16, 0, 8, 16, 32, 2, 16, 20, 10, 0, 2, 30, 56, 18, 16, 0, 8, 4, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_305461053 {n : ℕ} (hlo : 305461053 ≤ n) (hhi : n ≤ 305670638) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 305670638 [4, 2, 0, 10, 48, 8, 20, 22, 18, 10, 22, 4, 20, 22, 10, 48, 20, 0, 6, 40, 8, 12, 18, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_305670639 {n : ℕ} (hlo : 305670639 ≤ n) (hhi : n ≤ 305880224) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 305880224 [16, 42, 2, 10, 0, 14, 4, 6, 26, 28, 2, 82, 0, 10, 10, 26, 4, 64, 54, 2, 0, 48, 66, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_305880225 {n : ℕ} (hlo : 305880225 ≤ n) (hhi : n ≤ 306089943) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 306089943 [16, 6, 20, 2, 2, 8, 22, 6, 14, 16, 8, 4, 16, 0, 46, 56, 24, 20, 20, 0, 12, 24, 48, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_306089944 {n : ℕ} (hlo : 306089944 ≤ n) (hhi : n ≤ 306299775) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 306299775 [6, 20, 8, 2, 24, 8, 64, 2, 8, 8, 4, 16, 8, 18, 20, 0, 4, 14, 44, 16, 0, 0, 32, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_306299776 {n : ℕ} (hlo : 306299776 ≤ n) (hhi : n ≤ 306509687) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 306509687 [24, 8, 2, 6, 4, 12, 4, 0, 8, 14, 0, 8, 6, 20, 10, 72, 10, 16, 34, 8, 34, 2, 0, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_306509688 {n : ℕ} (hlo : 306509688 ≤ n) (hhi : n ≤ 306719685) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 306719685 [6, 10, 4, 2, 0, 10, 2, 18, 20, 4, 32, 18, 2, 0, 22, 4, 2, 6, 10, 42, 14, 0, 18, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_306719686 {n : ℕ} (hlo : 306719686 ≤ n) (hhi : n ≤ 306929711) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 306929711 [2, 16, 20, 8, 26, 4, 20, 26, 12, 100, 4, 4, 4, 8, 0, 4, 10, 2, 30, 36, 8, 10, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_306929712 {n : ℕ} (hlo : 306929712 ≤ n) (hhi : n ≤ 307139816) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 307139816 [6, 0, 8, 14, 2, 14, 12, 38, 2, 50, 4, 0, 28, 28, 34, 44, 6, 8, 12, 36, 0, 0, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_307139817 {n : ℕ} (hlo : 307139817 ≤ n) (hhi : n ≤ 307349991) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 307349991 [10, 42, 16, 24, 4, 12, 22, 20, 6, 4, 14, 16, 60, 4, 20, 16, 12, 4, 16, 6, 14, 18, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_307349992 {n : ℕ} (hlo : 307349992 ≤ n) (hhi : n ≤ 307560237) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 307560237 [6, 18, 26, 4, 0, 14, 40, 2, 12, 28, 32, 18, 2, 58, 0, 2, 6, 14, 30, 2, 28, 8, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_307560238 {n : ℕ} (hlo : 307560238 ≤ n) (hhi : n ≤ 307770513) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 307770513 [38, 16, 20, 8, 2, 8, 4, 6, 4, 24, 24, 2, 30, 2, 46, 52, 4, 46, 20, 40, 8, 34, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_307770514 {n : ℕ} (hlo : 307770514 ≤ n) (hhi : n ≤ 307980845) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 307980845 [0, 20, 54, 40, 14, 0, 20, 26, 2, 14, 6, 2, 16, 28, 40, 46, 18, 46, 4, 18, 12, 18, 18, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_307980846 {n : ℕ} (hlo : 307980846 ≤ n) (hhi : n ≤ 308191223) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 308191223 [0, 4, 20, 2, 2, 28, 66, 100, 2, 26, 4, 2, 46, 0, 32, 0, 74, 12, 6, 4, 24, 20, 24, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_308191224 {n : ℕ} (hlo : 308191224 ≤ n) (hhi : n ≤ 308401719) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 308401719 [28, 32, 2, 20, 26, 30, 74, 10, 8, 20, 14, 6, 8, 10, 48, 4, 8, 16, 12, 26, 0, 4, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_308401720 {n : ℕ} (hlo : 308401720 ≤ n) (hhi : n ≤ 308612195) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 308612195 [6, 18, 8, 8, 40, 8, 6, 32, 140, 8, 42, 98, 28, 12, 22, 20, 0, 56, 6, 6, 18, 30, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_308612196 {n : ℕ} (hlo : 308612196 ≤ n) (hhi : n ≤ 308822810) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 308822810 [54, 22, 32, 8, 10, 24, 10, 0, 10, 0, 4, 16, 28, 58, 0, 88, 20, 42, 10, 8, 10, 36, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_308822811 {n : ℕ} (hlo : 308822811 ≤ n) (hhi : n ≤ 309033528) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 309033528 [4, 18, 8, 8, 2, 8, 64, 2, 6, 20, 0, 22, 8, 28, 36, 8, 10, 36, 22, 26, 40, 32, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_309033529 {n : ℕ} (hlo : 309033529 ≤ n) (hhi : n ≤ 309244253) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 309244253 [38, 12, 18, 4, 18, 4, 26, 0, 52, 0, 6, 40, 8, 30, 16, 34, 22, 14, 30, 42, 38, 54, 6, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_309244254 {n : ℕ} (hlo : 309244254 ≤ n) (hhi : n ≤ 309455109) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 309455109 [16, 78, 14, 10, 0, 16, 6, 10, 0, 28, 8, 82, 16, 0, 26, 6, 10, 14, 6, 36, 20, 22, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_309455110 {n : ℕ} (hlo : 309455110 ≤ n) (hhi : n ≤ 309666030) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 309666030 [6, 26, 30, 4, 8, 42, 32, 58, 20, 0, 0, 8, 24, 2, 36, 62, 30, 4, 0, 22, 18, 0, 12, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_309666031 {n : ℕ} (hlo : 309666031 ≤ n) (hhi : n ≤ 309877050) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 309877050 [20, 0, 72, 4, 24, 22, 8, 6, 2, 64, 50, 0, 2, 4, 10, 6, 2, 10, 2, 46, 12, 14, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_309877051 {n : ℕ} (hlo : 309877051 ≤ n) (hhi : n ≤ 309956244) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 309956244 [12, 6, 14, 14, 4, 2, 6, 2, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h302951664 : n ≤ 303160359
  · exact covered_302951664 (by omega) h302951664
  by_cases h303160360 : n ≤ 303369213
  · exact covered_303160360 (by omega) h303160360
  by_cases h303369214 : n ≤ 303578076
  · exact covered_303369214 (by omega) h303369214
  by_cases h303578077 : n ≤ 303786905
  · exact covered_303578077 (by omega) h303578077
  by_cases h303786906 : n ≤ 303995829
  · exact covered_303786906 (by omega) h303786906
  by_cases h303995830 : n ≤ 304204865
  · exact covered_303995830 (by omega) h303995830
  by_cases h304204866 : n ≤ 304414025
  · exact covered_304204866 (by omega) h304204866
  by_cases h304414026 : n ≤ 304623326
  · exact covered_304414026 (by omega) h304414026
  by_cases h304623327 : n ≤ 304832688
  · exact covered_304623327 (by omega) h304623327
  by_cases h304832689 : n ≤ 305042064
  · exact covered_304832689 (by omega) h304832689
  by_cases h305042065 : n ≤ 305251520
  · exact covered_305042065 (by omega) h305042065
  by_cases h305251521 : n ≤ 305461052
  · exact covered_305251521 (by omega) h305251521
  by_cases h305461053 : n ≤ 305670638
  · exact covered_305461053 (by omega) h305461053
  by_cases h305670639 : n ≤ 305880224
  · exact covered_305670639 (by omega) h305670639
  by_cases h305880225 : n ≤ 306089943
  · exact covered_305880225 (by omega) h305880225
  by_cases h306089944 : n ≤ 306299775
  · exact covered_306089944 (by omega) h306089944
  by_cases h306299776 : n ≤ 306509687
  · exact covered_306299776 (by omega) h306299776
  by_cases h306509688 : n ≤ 306719685
  · exact covered_306509688 (by omega) h306509688
  by_cases h306719686 : n ≤ 306929711
  · exact covered_306719686 (by omega) h306719686
  by_cases h306929712 : n ≤ 307139816
  · exact covered_306929712 (by omega) h306929712
  by_cases h307139817 : n ≤ 307349991
  · exact covered_307139817 (by omega) h307139817
  by_cases h307349992 : n ≤ 307560237
  · exact covered_307349992 (by omega) h307349992
  by_cases h307560238 : n ≤ 307770513
  · exact covered_307560238 (by omega) h307560238
  by_cases h307770514 : n ≤ 307980845
  · exact covered_307770514 (by omega) h307770514
  by_cases h307980846 : n ≤ 308191223
  · exact covered_307980846 (by omega) h307980846
  by_cases h308191224 : n ≤ 308401719
  · exact covered_308191224 (by omega) h308191224
  by_cases h308401720 : n ≤ 308612195
  · exact covered_308401720 (by omega) h308401720
  by_cases h308612196 : n ≤ 308822810
  · exact covered_308612196 (by omega) h308612196
  by_cases h308822811 : n ≤ 309033528
  · exact covered_308822811 (by omega) h308822811
  by_cases h309033529 : n ≤ 309244253
  · exact covered_309033529 (by omega) h309033529
  by_cases h309244254 : n ≤ 309455109
  · exact covered_309244254 (by omega) h309244254
  by_cases h309455110 : n ≤ 309666030
  · exact covered_309455110 (by omega) h309455110
  by_cases h309666031 : n ≤ 309877050
  · exact covered_309666031 (by omega) h309666031
  exact covered_309877051 (by omega) hhi
