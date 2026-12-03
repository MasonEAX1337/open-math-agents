import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
# Prime windows from 169,043,502 through 174,284,517
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_169043502 {n : ℕ} (hlo : 169043502 ≤ n) (hhi : n ≤ 169199429) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 169199429 [0, 18, 2, 22, 14, 8, 2, 12, 10, 34, 26, 4, 4, 28, 4, 12, 2, 20, 10, 2, 0, 30, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_169199430 {n : ℕ} (hlo : 169199430 ≤ n) (hhi : n ≤ 169355402) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 169355402 [10, 40, 42, 4, 6, 4, 0, 2, 8, 4, 12, 26, 0, 2, 40, 0, 38, 0, 2, 0, 0, 46, 44, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_169355403 {n : ℕ} (hlo : 169355403 ≤ n) (hhi : n ≤ 169511435) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 169511435 [12, 2, 6, 10, 32, 24, 26, 22, 0, 30, 8, 28, 12, 8, 12, 46, 8, 18, 2, 10, 18, 12, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_169511436 {n : ℕ} (hlo : 169511436 ≤ n) (hhi : n ≤ 169667531) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 169667531 [4, 8, 10, 2, 2, 42, 32, 4, 6, 84, 14, 48, 10, 14, 0, 38, 24, 12, 0, 0, 22, 6, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_169667532 {n : ℕ} (hlo : 169667532 ≤ n) (hhi : n ≤ 169823690) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 169823690 [0, 0, 38, 20, 38, 8, 10, 42, 4, 26, 4, 18, 22, 4, 14, 12, 20, 38, 52, 2, 0, 22, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_169823691 {n : ℕ} (hlo : 169823691 ≤ n) (hhi : n ≤ 169979925) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 169979925 [30, 14, 14, 42, 10, 0, 44, 8, 10, 10, 4, 16, 4, 8, 24, 14, 0, 36, 30, 4, 44, 4, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_169979926 {n : ℕ} (hlo : 169979926 ≤ n) (hhi : n ≤ 170136152) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 170136152 [18, 4, 0, 50, 10, 6, 2, 38, 14, 24, 28, 52, 10, 16, 22, 10, 2, 2, 0, 120, 64, 2, 54, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_170136153 {n : ℕ} (hlo : 170136153 ≤ n) (hhi : n ≤ 170292515) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 170292515 [28, 10, 36, 26, 8, 8, 16, 2, 0, 16, 12, 2, 22, 4, 12, 14, 82, 0, 6, 72, 2, 36, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_170292516 {n : ℕ} (hlo : 170292516 ≤ n) (hhi : n ≤ 170448912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 170448912 [22, 28, 2, 6, 22, 8, 18, 26, 2, 4, 36, 28, 28, 26, 12, 4, 40, 12, 10, 114, 14, 28, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_170448913 {n : ℕ} (hlo : 170448913 ≤ n) (hhi : n ≤ 170605427) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 170605427 [18, 4, 12, 8, 22, 8, 38, 12, 20, 24, 70, 10, 16, 4, 22, 10, 14, 2, 0, 0, 30, 6, 40, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_170605428 {n : ℕ} (hlo : 170605428 ≤ n) (hhi : n ≤ 170761952) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 170761952 [28, 28, 0, 22, 116, 0, 14, 28, 0, 36, 56, 40, 0, 2, 4, 4, 58, 24, 20, 6, 0, 16, 32, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_170761953 {n : ℕ} (hlo : 170761953 ≤ n) (hhi : n ≤ 170918625) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 170918625 [4, 2, 10, 8, 0, 34, 18, 20, 52, 46, 8, 12, 8, 10, 22, 4, 12, 6, 46, 32, 16, 12, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_170918626 {n : ℕ} (hlo : 170918626 ≤ n) (hhi : n ≤ 171075305) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 171075305 [18, 62, 2, 10, 74, 18, 44, 2, 2, 12, 50, 60, 10, 8, 6, 8, 6, 10, 18, 6, 6, 12, 8, 60] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_171075306 {n : ℕ} (hlo : 171075306 ≤ n) (hhi : n ≤ 171232074) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 171232074 [24, 26, 18, 16, 14, 32, 12, 20, 22, 4, 38, 10, 16, 34, 28, 18, 10, 12, 24, 30, 16, 24, 6, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_171232075 {n : ℕ} (hlo : 171232075 ≤ n) (hhi : n ≤ 171389009) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 171389009 [26, 14, 8, 2, 8, 12, 14, 10, 12, 6, 22, 26, 46, 4, 12, 10, 14, 0, 12, 8, 4, 2, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_171389010 {n : ℕ} (hlo : 171389010 ≤ n) (hhi : n ≤ 171545939) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 171545939 [6, 18, 4, 30, 8, 2, 58, 8, 8, 26, 4, 10, 16, 16, 72, 26, 28, 20, 24, 16, 12, 20, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_171545940 {n : ℕ} (hlo : 171545940 ≤ n) (hhi : n ≤ 171702971) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 171702971 [22, 4, 6, 14, 2, 28, 24, 20, 16, 4, 4, 8, 6, 4, 86, 16, 10, 6, 0, 38, 10, 0, 54, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_171702972 {n : ℕ} (hlo : 171702972 ≤ n) (hhi : n ≤ 171860153) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 171860153 [16, 16, 2, 0, 14, 2, 16, 0, 14, 6, 8, 0, 20, 18, 16, 2, 6, 6, 4, 8, 24, 4, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_171860154 {n : ℕ} (hlo : 171860154 ≤ n) (hhi : n ≤ 172017251) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 172017251 [24, 36, 4, 26, 18, 32, 8, 10, 48, 10, 138, 10, 26, 0, 10, 8, 6, 34, 8, 6, 4, 12, 26, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_172017252 {n : ℕ} (hlo : 172017252 ≤ n) (hhi : n ≤ 172174451) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 172174451 [4, 8, 8, 20, 2, 4, 24, 10, 6, 0, 22, 50, 0, 62, 4, 60, 10, 12, 22, 62, 4, 12, 32, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_172174452 {n : ℕ} (hlo : 172174452 ≤ n) (hhi : n ≤ 172331724) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 172331724 [12, 14, 48, 2, 22, 2, 18, 2, 32, 16, 0, 16, 56, 24, 14, 0, 14, 20, 34, 74, 24, 16, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_172331725 {n : ℕ} (hlo : 172331725 ≤ n) (hhi : n ≤ 172489002) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 172489002 [6, 56, 20, 20, 38, 2, 28, 8, 12, 10, 6, 46, 52, 2, 42, 58, 22, 0, 132, 0, 12, 6, 22, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_172489003 {n : ℕ} (hlo : 172489003 ≤ n) (hhi : n ≤ 172646468) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 172646468 [6, 4, 0, 2, 14, 40, 6, 8, 46, 22, 10, 8, 16, 4, 12, 28, 22, 28, 8, 34, 32, 0, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_172646469 {n : ℕ} (hlo : 172646469 ≤ n) (hhi : n ≤ 172804037) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 172804037 [6, 20, 2, 14, 14, 0, 26, 2, 32, 28, 28, 20, 4, 6, 20, 4, 6, 4, 0, 22, 0, 26, 6, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_172804038 {n : ℕ} (hlo : 172804038 ≤ n) (hhi : n ≤ 172961646) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 172961646 [12, 30, 6, 8, 40, 0, 28, 2, 0, 22, 64, 10, 22, 40, 2, 6, 4, 38, 6, 0, 8, 6, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_172961647 {n : ℕ} (hlo : 172961647 ≤ n) (hhi : n ≤ 173119272) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 173119272 [6, 6, 14, 10, 0, 22, 14, 18, 20, 16, 44, 12, 22, 58, 74, 24, 8, 18, 34, 12, 14, 4, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_173119273 {n : ℕ} (hlo : 173119273 ≤ n) (hhi : n ≤ 173277020) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 173277020 [12, 20, 30, 34, 6, 20, 22, 12, 16, 0, 10, 24, 22, 20, 16, 24, 26, 12, 6, 6, 0, 18, 0, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_173277021 {n : ℕ} (hlo : 173277021 ≤ n) (hhi : n ≤ 173434844) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 173434844 [4, 14, 36, 10, 6, 2, 4, 8, 6, 2, 30, 20, 18, 28, 16, 50, 42, 22, 36, 22, 0, 0, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_173434845 {n : ℕ} (hlo : 173434845 ≤ n) (hhi : n ≤ 173592771) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 173592771 [0, 0, 12, 4, 2, 2, 2, 18, 2, 14, 4, 66, 58, 8, 0, 28, 2, 12, 6, 6, 12, 34, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_173592772 {n : ℕ} (hlo : 173592772 ≤ n) (hhi : n ≤ 173750721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 173750721 [30, 18, 2, 16, 6, 10, 0, 4, 50, 0, 10, 16, 10, 18, 20, 0, 50, 10, 12, 36, 18, 66, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_173750722 {n : ℕ} (hlo : 173750722 ≤ n) (hhi : n ≤ 173908788) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 173908788 [24, 8, 0, 4, 30, 22, 8, 60, 16, 14, 8, 22, 0, 8, 0, 52, 4, 2, 8, 0, 18, 0, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_173908789 {n : ℕ} (hlo : 173908789 ≤ n) (hhi : n ≤ 174066912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 174066912 [20, 12, 2, 48, 20, 14, 16, 0, 26, 20, 30, 10, 16, 16, 2, 4, 6, 38, 24, 2, 0, 22, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_174066913 {n : ℕ} (hlo : 174066913 ≤ n) (hhi : n ≤ 174225174) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 174225174 [8, 12, 2, 2, 0, 2, 32, 16, 0, 22, 8, 10, 0, 2, 24, 4, 10, 4, 6, 6, 4, 48, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_174225175 {n : ℕ} (hlo : 174225175 ≤ n) (hhi : n ≤ 174284517) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 174284517 [36, 0, 38, 22, 0, 10, 2, 20, 2] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h169043502 : n ≤ 169199429
  · exact covered_169043502 (by omega) h169043502
  by_cases h169199430 : n ≤ 169355402
  · exact covered_169199430 (by omega) h169199430
  by_cases h169355403 : n ≤ 169511435
  · exact covered_169355403 (by omega) h169355403
  by_cases h169511436 : n ≤ 169667531
  · exact covered_169511436 (by omega) h169511436
  by_cases h169667532 : n ≤ 169823690
  · exact covered_169667532 (by omega) h169667532
  by_cases h169823691 : n ≤ 169979925
  · exact covered_169823691 (by omega) h169823691
  by_cases h169979926 : n ≤ 170136152
  · exact covered_169979926 (by omega) h169979926
  by_cases h170136153 : n ≤ 170292515
  · exact covered_170136153 (by omega) h170136153
  by_cases h170292516 : n ≤ 170448912
  · exact covered_170292516 (by omega) h170292516
  by_cases h170448913 : n ≤ 170605427
  · exact covered_170448913 (by omega) h170448913
  by_cases h170605428 : n ≤ 170761952
  · exact covered_170605428 (by omega) h170605428
  by_cases h170761953 : n ≤ 170918625
  · exact covered_170761953 (by omega) h170761953
  by_cases h170918626 : n ≤ 171075305
  · exact covered_170918626 (by omega) h170918626
  by_cases h171075306 : n ≤ 171232074
  · exact covered_171075306 (by omega) h171075306
  by_cases h171232075 : n ≤ 171389009
  · exact covered_171232075 (by omega) h171232075
  by_cases h171389010 : n ≤ 171545939
  · exact covered_171389010 (by omega) h171389010
  by_cases h171545940 : n ≤ 171702971
  · exact covered_171545940 (by omega) h171545940
  by_cases h171702972 : n ≤ 171860153
  · exact covered_171702972 (by omega) h171702972
  by_cases h171860154 : n ≤ 172017251
  · exact covered_171860154 (by omega) h171860154
  by_cases h172017252 : n ≤ 172174451
  · exact covered_172017252 (by omega) h172017252
  by_cases h172174452 : n ≤ 172331724
  · exact covered_172174452 (by omega) h172174452
  by_cases h172331725 : n ≤ 172489002
  · exact covered_172331725 (by omega) h172331725
  by_cases h172489003 : n ≤ 172646468
  · exact covered_172489003 (by omega) h172489003
  by_cases h172646469 : n ≤ 172804037
  · exact covered_172646469 (by omega) h172646469
  by_cases h172804038 : n ≤ 172961646
  · exact covered_172804038 (by omega) h172804038
  by_cases h172961647 : n ≤ 173119272
  · exact covered_172961647 (by omega) h172961647
  by_cases h173119273 : n ≤ 173277020
  · exact covered_173119273 (by omega) h173119273
  by_cases h173277021 : n ≤ 173434844
  · exact covered_173277021 (by omega) h173277021
  by_cases h173434845 : n ≤ 173592771
  · exact covered_173434845 (by omega) h173434845
  by_cases h173592772 : n ≤ 173750721
  · exact covered_173592772 (by omega) h173592772
  by_cases h173750722 : n ≤ 173908788
  · exact covered_173750722 (by omega) h173750722
  by_cases h173908789 : n ≤ 174066912
  · exact covered_173908789 (by omega) h173908789
  by_cases h174066913 : n ≤ 174225174
  · exact covered_174066913 (by omega) h174066913
  exact covered_174225175 (by omega) hhi
