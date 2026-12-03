import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1

/-!
# Prime windows from 282,401,155 through 289,173,721
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_282401155 {n : ℕ} (hlo : 282401155 ≤ n) (hhi : n ≤ 282602681) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 282602681 [0, 8, 6, 0, 0, 76, 42, 34, 14, 12, 10, 2, 4, 34, 2, 0, 14, 22, 22, 0, 0, 22, 24, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_282602682 {n : ℕ} (hlo : 282602682 ≤ n) (hhi : n ≤ 282804222) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 282804222 [46, 8, 4, 0, 38, 4, 44, 38, 18, 2, 16, 20, 20, 4, 16, 18, 16, 58, 14, 72, 0, 6, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_282804223 {n : ℕ} (hlo : 282804223 ≤ n) (hhi : n ≤ 283005867) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 283005867 [8, 16, 0, 6, 8, 2, 38, 14, 56, 10, 0, 14, 16, 34, 6, 22, 32, 42, 22, 20, 0, 36, 18, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_283005868 {n : ℕ} (hlo : 283005868 ≤ n) (hhi : n ≤ 283207553) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 283207553 [38, 0, 6, 10, 2, 10, 78, 68, 46, 18, 4, 54, 36, 2, 10, 28, 16, 0, 22, 4, 4, 24, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_283207554 {n : ℕ} (hlo : 283207554 ≤ n) (hhi : n ≤ 283409384) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 283409384 [10, 30, 14, 16, 10, 0, 2, 22, 0, 28, 18, 32, 4, 4, 6, 22, 44, 12, 4, 8, 6, 36, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_283409385 {n : ℕ} (hlo : 283409385 ≤ n) (hhi : n ≤ 283611255) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 283611255 [18, 36, 16, 0, 2, 68, 8, 4, 18, 34, 0, 34, 4, 2, 58, 0, 2, 6, 58, 4, 12, 12, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_283611256 {n : ℕ} (hlo : 283611256 ≤ n) (hhi : n ≤ 283813190) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 283813190 [14, 10, 2, 40, 34, 24, 2, 14, 34, 0, 20, 8, 10, 0, 52, 10, 4, 4, 32, 22, 30, 36, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_283813191 {n : ℕ} (hlo : 283813191 ≤ n) (hhi : n ≤ 284015205) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 284015205 [12, 0, 6, 10, 20, 50, 20, 14, 4, 36, 4, 2, 38, 4, 12, 8, 12, 34, 94, 10, 4, 6, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_284015206 {n : ℕ} (hlo : 284015206 ≤ n) (hhi : n ≤ 284217326) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 284217326 [30, 12, 24, 6, 12, 16, 0, 14, 26, 8, 4, 24, 26, 24, 2, 18, 34, 8, 18, 4, 2, 0, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_284217327 {n : ℕ} (hlo : 284217327 ≤ n) (hhi : n ≤ 284419476) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 284419476 [12, 0, 70, 12, 8, 50, 2, 18, 10, 18, 14, 10, 68, 4, 8, 34, 28, 6, 10, 2, 4, 2, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_284419477 {n : ℕ} (hlo : 284419477 ≤ n) (hhi : n ≤ 284621774) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 284621774 [0, 2, 24, 16, 8, 8, 6, 4, 2, 8, 0, 2, 10, 4, 10, 4, 20, 6, 28, 8, 28, 18, 18, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_284621775 {n : ℕ} (hlo : 284621775 ≤ n) (hhi : n ≤ 284824164) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 284824164 [16, 6, 0, 14, 4, 10, 18, 14, 8, 4, 18, 2, 8, 0, 2, 6, 14, 6, 2, 10, 4, 30, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_284824165 {n : ℕ} (hlo : 284824165 ≤ n) (hhi : n ≤ 285026471) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 285026471 [6, 30, 8, 16, 32, 0, 22, 8, 6, 26, 14, 56, 14, 22, 24, 4, 28, 56, 52, 10, 12, 24, 22, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_285026472 {n : ℕ} (hlo : 285026472 ≤ n) (hhi : n ≤ 285228954) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 285228954 [4, 12, 44, 6, 4, 8, 2, 70, 0, 22, 2, 8, 2, 4, 14, 16, 28, 0, 8, 6, 4, 28, 2, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_285228955 {n : ℕ} (hlo : 285228955 ≤ n) (hhi : n ≤ 285431369) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 285431369 [2, 36, 12, 82, 48, 2, 8, 32, 46, 0, 62, 4, 0, 4, 16, 36, 8, 0, 62, 82, 24, 16, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_285431370 {n : ℕ} (hlo : 285431370 ≤ n) (hhi : n ≤ 285633945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 285633945 [0, 28, 6, 14, 22, 44, 4, 0, 26, 46, 0, 16, 20, 22, 2, 46, 0, 8, 16, 18, 2, 2, 6, 76] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_285633946 {n : ℕ} (hlo : 285633946 ≤ n) (hhi : n ≤ 285836565) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 285836565 [0, 12, 26, 22, 20, 0, 14, 40, 24, 2, 20, 8, 26, 16, 22, 6, 10, 32, 28, 4, 24, 78, 0, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_285836566 {n : ℕ} (hlo : 285836566 ≤ n) (hhi : n ≤ 286039301) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 286039301 [2, 76, 18, 20, 6, 20, 2, 6, 34, 2, 20, 20, 8, 68, 4, 36, 2, 6, 14, 16, 6, 0, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_286039302 {n : ℕ} (hlo : 286039302 ≤ n) (hhi : n ≤ 286242165) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 286242165 [6, 4, 0, 2, 0, 24, 8, 4, 36, 14, 4, 38, 18, 30, 4, 2, 6, 4, 8, 0, 32, 8, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_286242166 {n : ℕ} (hlo : 286242166 ≤ n) (hhi : n ≤ 286445013) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 286445013 [30, 0, 24, 24, 14, 2, 8, 44, 32, 44, 18, 26, 38, 4, 10, 22, 12, 28, 14, 12, 10, 10, 6, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_286445014 {n : ℕ} (hlo : 286445014 ≤ n) (hhi : n ≤ 286647950) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 286647950 [0, 32, 0, 22, 0, 62, 4, 6, 14, 4, 8, 98, 12, 10, 22, 12, 22, 10, 10, 10, 16, 6, 36, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_286647951 {n : ℕ} (hlo : 286647951 ≤ n) (hhi : n ≤ 286851038) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 286851038 [0, 0, 16, 8, 4, 22, 30, 2, 20, 4, 6, 2, 20, 22, 16, 16, 10, 10, 0, 8, 10, 18, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_286851039 {n : ℕ} (hlo : 286851039 ≤ n) (hhi : n ≤ 287054070) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 287054070 [16, 50, 6, 12, 46, 22, 0, 10, 0, 10, 8, 20, 42, 6, 28, 8, 4, 28, 6, 44, 18, 64, 8, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_287054071 {n : ℕ} (hlo : 287054071 ≤ n) (hhi : n ≤ 287257221) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 287257221 [32, 4, 36, 2, 6, 0, 8, 8, 38, 16, 6, 34, 2, 10, 10, 26, 28, 0, 8, 48, 8, 60, 26, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_287257222 {n : ℕ} (hlo : 287257222 ≤ n) (hhi : n ≤ 287460392) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 287460392 [36, 14, 30, 0, 10, 8, 2, 32, 10, 12, 22, 14, 60, 16, 4, 18, 26, 4, 96, 2, 12, 30, 34, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_287460393 {n : ℕ} (hlo : 287460393 ≤ n) (hhi : n ≤ 287663714) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 287663714 [28, 32, 6, 4, 2, 26, 8, 20, 44, 2, 8, 6, 4, 2, 4, 10, 6, 70, 38, 6, 16, 12, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_287663715 {n : ℕ} (hlo : 287663715 ≤ n) (hhi : n ≤ 287866980) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 287866980 [22, 38, 54, 0, 10, 34, 0, 2, 26, 2, 32, 28, 54, 64, 24, 20, 12, 74, 10, 58, 12, 10, 18, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_287866981 {n : ℕ} (hlo : 287866981 ≤ n) (hhi : n ≤ 288070445) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 288070445 [20, 0, 0, 22, 0, 32, 2, 10, 0, 58, 30, 10, 18, 4, 4, 0, 20, 6, 28, 50, 4, 24, 6, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_288070446 {n : ℕ} (hlo : 288070446 ≤ n) (hhi : n ≤ 288273966) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 288273966 [12, 22, 2, 4, 0, 2, 14, 2, 14, 32, 20, 28, 14, 10, 16, 16, 20, 0, 58, 14, 16, 42, 30, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_288273967 {n : ℕ} (hlo : 288273967 ≤ n) (hhi : n ≤ 288477518) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 288477518 [74, 10, 36, 30, 0, 4, 42, 22, 12, 14, 2, 14, 2, 0, 32, 40, 52, 34, 22, 6, 10, 16, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_288477519 {n : ℕ} (hlo : 288477519 ≤ n) (hhi : n ≤ 288681252) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 288681252 [24, 0, 22, 32, 0, 2, 18, 10, 8, 6, 10, 12, 4, 20, 34, 12, 8, 6, 8, 6, 4, 4, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_288681253 {n : ℕ} (hlo : 288681253 ≤ n) (hhi : n ≤ 288885003) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 288885003 [8, 28, 6, 12, 68, 26, 26, 8, 6, 28, 8, 6, 2, 28, 0, 56, 16, 0, 2, 16, 0, 10, 6, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_288885004 {n : ℕ} (hlo : 288885004 ≤ n) (hhi : n ≤ 289088796) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 289088796 [18, 18, 18, 6, 18, 34, 20, 8, 0, 26, 14, 2, 16, 14, 48, 2, 48, 2, 10, 4, 42, 64, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_289088797 {n : ℕ} (hlo : 289088797 ≤ n) (hhi : n ≤ 289173721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 289173721 [30, 8, 0, 10, 18, 10, 26, 32, 32, 36] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro n hlo hhi
  by_cases h282401155 : n ≤ 282602681
  · exact covered_282401155 (by omega) h282401155
  by_cases h282602682 : n ≤ 282804222
  · exact covered_282602682 (by omega) h282602682
  by_cases h282804223 : n ≤ 283005867
  · exact covered_282804223 (by omega) h282804223
  by_cases h283005868 : n ≤ 283207553
  · exact covered_283005868 (by omega) h283005868
  by_cases h283207554 : n ≤ 283409384
  · exact covered_283207554 (by omega) h283207554
  by_cases h283409385 : n ≤ 283611255
  · exact covered_283409385 (by omega) h283409385
  by_cases h283611256 : n ≤ 283813190
  · exact covered_283611256 (by omega) h283611256
  by_cases h283813191 : n ≤ 284015205
  · exact covered_283813191 (by omega) h283813191
  by_cases h284015206 : n ≤ 284217326
  · exact covered_284015206 (by omega) h284015206
  by_cases h284217327 : n ≤ 284419476
  · exact covered_284217327 (by omega) h284217327
  by_cases h284419477 : n ≤ 284621774
  · exact covered_284419477 (by omega) h284419477
  by_cases h284621775 : n ≤ 284824164
  · exact covered_284621775 (by omega) h284621775
  by_cases h284824165 : n ≤ 285026471
  · exact covered_284824165 (by omega) h284824165
  by_cases h285026472 : n ≤ 285228954
  · exact covered_285026472 (by omega) h285026472
  by_cases h285228955 : n ≤ 285431369
  · exact covered_285228955 (by omega) h285228955
  by_cases h285431370 : n ≤ 285633945
  · exact covered_285431370 (by omega) h285431370
  by_cases h285633946 : n ≤ 285836565
  · exact covered_285633946 (by omega) h285633946
  by_cases h285836566 : n ≤ 286039301
  · exact covered_285836566 (by omega) h285836566
  by_cases h286039302 : n ≤ 286242165
  · exact covered_286039302 (by omega) h286039302
  by_cases h286242166 : n ≤ 286445013
  · exact covered_286242166 (by omega) h286242166
  by_cases h286445014 : n ≤ 286647950
  · exact covered_286445014 (by omega) h286445014
  by_cases h286647951 : n ≤ 286851038
  · exact covered_286647951 (by omega) h286647951
  by_cases h286851039 : n ≤ 287054070
  · exact covered_286851039 (by omega) h286851039
  by_cases h287054071 : n ≤ 287257221
  · exact covered_287054071 (by omega) h287054071
  by_cases h287257222 : n ≤ 287460392
  · exact covered_287257222 (by omega) h287257222
  by_cases h287460393 : n ≤ 287663714
  · exact covered_287460393 (by omega) h287460393
  by_cases h287663715 : n ≤ 287866980
  · exact covered_287663715 (by omega) h287663715
  by_cases h287866981 : n ≤ 288070445
  · exact covered_287866981 (by omega) h287866981
  by_cases h288070446 : n ≤ 288273966
  · exact covered_288070446 (by omega) h288070446
  by_cases h288273967 : n ≤ 288477518
  · exact covered_288273967 (by omega) h288273967
  by_cases h288477519 : n ≤ 288681252
  · exact covered_288477519 (by omega) h288477519
  by_cases h288681253 : n ≤ 288885003
  · exact covered_288681253 (by omega) h288681253
  by_cases h288885004 : n ≤ 289088796
  · exact covered_288885004 (by omega) h288885004
  exact covered_289088797 (by omega) hhi
