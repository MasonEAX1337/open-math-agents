import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

/-!
# Prime windows from 219,135,566 through 225,098,017
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_219135566 {n : ℕ} (hlo : 219135566 ≤ n) (hhi : n ≤ 219313051) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 219313051 [14, 2, 10, 2, 22, 6, 64, 2, 10, 6, 8, 66, 2, 24, 4, 24, 2, 24, 28, 10, 2, 0, 26, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_219313052 {n : ℕ} (hlo : 219313052 ≤ n) (hhi : n ≤ 219490573) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 219490573 [22, 14, 6, 0, 28, 38, 12, 56, 0, 10, 32, 12, 20, 4, 54, 8, 30, 18, 48, 24, 14, 20, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_219490574 {n : ℕ} (hlo : 219490574 ≤ n) (hhi : n ≤ 219668155) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 219668155 [140, 26, 40, 44, 24, 8, 10, 0, 4, 20, 6, 30, 48, 4, 0, 36, 0, 6, 8, 2, 14, 6, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_219668156 {n : ℕ} (hlo : 219668156 ≤ n) (hhi : n ≤ 219845842) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 219845842 [20, 10, 2, 10, 4, 28, 8, 10, 58, 16, 22, 14, 16, 24, 18, 30, 12, 14, 6, 38, 14, 54, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_219845843 {n : ℕ} (hlo : 219845843 ≤ n) (hhi : n ≤ 220023612) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 220023612 [8, 2, 4, 20, 0, 10, 4, 2, 18, 44, 6, 18, 10, 2, 22, 12, 0, 66, 20, 6, 20, 52, 54, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_220023613 {n : ℕ} (hlo : 220023613 ≤ n) (hhi : n ≤ 220201429) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 220201429 [8, 24, 32, 54, 10, 14, 4, 4, 48, 64, 2, 12, 24, 18, 26, 28, 18, 14, 10, 2, 26, 10, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_220201430 {n : ℕ} (hlo : 220201430 ≤ n) (hhi : n ≤ 220379392) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 220379392 [2, 8, 10, 10, 4, 14, 40, 24, 10, 4, 28, 18, 4, 24, 12, 12, 2, 24, 0, 6, 4, 6, 26, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_220379393 {n : ℕ} (hlo : 220379393 ≤ n) (hhi : n ≤ 220557330) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 220557330 [2, 38, 16, 2, 64, 16, 10, 10, 0, 4, 58, 22, 12, 6, 0, 8, 36, 4, 2, 72, 16, 36, 58, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_220557331 {n : ℕ} (hlo : 220557331 ≤ n) (hhi : n ≤ 220735407) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 220735407 [24, 22, 12, 12, 2, 6, 2, 6, 10, 14, 28, 66, 6, 14, 4, 0, 6, 2, 12, 32, 2, 54, 28, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_220735408 {n : ℕ} (hlo : 220735408 ≤ n) (hhi : n ≤ 220913521) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 220913521 [12, 28, 20, 8, 22, 0, 10, 22, 20, 0, 16, 16, 32, 28, 2, 78, 22, 18, 0, 4, 14, 6, 28, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_220913522 {n : ℕ} (hlo : 220913522 ≤ n) (hhi : n ≤ 221091711) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 221091711 [4, 24, 4, 2, 18, 16, 34, 8, 46, 40, 16, 18, 2, 4, 8, 16, 56, 58, 18, 8, 10, 24, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_221091712 {n : ℕ} (hlo : 221091712 ≤ n) (hhi : n ≤ 221269983) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 221269983 [56, 24, 2, 10, 6, 14, 10, 30, 22, 2, 16, 8, 0, 40, 32, 46, 6, 0, 24, 16, 36, 10, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_221269984 {n : ℕ} (hlo : 221269984 ≤ n) (hhi : n ≤ 221448282) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 221448282 [0, 34, 2, 2, 10, 4, 22, 46, 88, 16, 18, 30, 0, 4, 20, 4, 2, 18, 4, 2, 62, 62, 28, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_221448283 {n : ℕ} (hlo : 221448283 ≤ n) (hhi : n ≤ 221626648) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 221626648 [24, 22, 14, 20, 58, 4, 0, 44, 16, 16, 36, 36, 0, 40, 32, 46, 6, 8, 0, 26, 18, 10, 12, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_221626649 {n : ℕ} (hlo : 221626649 ≤ n) (hhi : n ≤ 221805178) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 221805178 [26, 16, 0, 28, 0, 14, 10, 0, 10, 20, 52, 30, 0, 12, 12, 20, 12, 6, 24, 0, 2, 4, 18, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_221805179 {n : ℕ} (hlo : 221805179 ≤ n) (hhi : n ≤ 221983741) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 221983741 [28, 24, 2, 0, 4, 4, 64, 10, 32, 6, 56, 32, 30, 6, 6, 28, 2, 16, 8, 26, 2, 0, 20, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_221983742 {n : ℕ} (hlo : 221983742 ≤ n) (hhi : n ≤ 222162426) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 222162426 [2, 2, 10, 2, 0, 10, 26, 4, 12, 16, 26, 14, 4, 0, 14, 6, 4, 14, 52, 56, 20, 2, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_222162427 {n : ℕ} (hlo : 222162427 ≤ n) (hhi : n ≤ 222341220) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 222341220 [2, 6, 8, 0, 2, 22, 6, 10, 58, 14, 10, 0, 8, 0, 0, 0, 6, 4, 6, 2, 16, 32, 26, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_222341221 {n : ℕ} (hlo : 222341221 ≤ n) (hhi : n ≤ 222520047) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 222520047 [20, 6, 2, 18, 16, 2, 16, 12, 4, 4, 14, 30, 6, 8, 4, 8, 36, 42, 10, 4, 18, 2, 8, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_222520048 {n : ℕ} (hlo : 222520048 ≤ n) (hhi : n ≤ 222698943) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 222698943 [14, 0, 4, 20, 6, 8, 16, 0, 2, 34, 0, 16, 2, 12, 12, 12, 24, 12, 6, 38, 14, 18, 34, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_222698944 {n : ℕ} (hlo : 222698944 ≤ n) (hhi : n ≤ 222877831) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 222877831 [6, 44, 34, 10, 76, 32, 4, 42, 2, 0, 2, 6, 32, 58, 36, 0, 8, 36, 0, 0, 2, 20, 20, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_222877832 {n : ℕ} (hlo : 222877832 ≤ n) (hhi : n ≤ 223056867) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 223056867 [16, 20, 8, 22, 22, 4, 16, 8, 0, 10, 26, 32, 12, 12, 18, 24, 0, 16, 6, 22, 0, 8, 22, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_223056868 {n : ℕ} (hlo : 223056868 ≤ n) (hhi : n ≤ 223235940) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 223235940 [6, 44, 10, 2, 10, 28, 10, 24, 58, 2, 24, 10, 6, 6, 42, 2, 6, 24, 0, 8, 42, 10, 2, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_223235941 {n : ℕ} (hlo : 223235941 ≤ n) (hhi : n ≤ 223415134) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 223415134 [8, 48, 22, 4, 14, 0, 14, 12, 28, 2, 22, 0, 2, 0, 6, 12, 0, 12, 12, 38, 18, 2, 2, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_223415135 {n : ℕ} (hlo : 223415135 ≤ n) (hhi : n ≤ 223594387) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 223594387 [22, 2, 12, 10, 10, 36, 20, 4, 10, 36, 2, 6, 12, 0, 14, 6, 6, 40, 20, 0, 8, 44, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_223594388 {n : ℕ} (hlo : 223594388 ≤ n) (hhi : n ≤ 223773658) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 223773658 [2, 4, 36, 4, 12, 22, 4, 10, 4, 68, 4, 8, 6, 28, 2, 148, 14, 4, 12, 16, 0, 28, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_223773659 {n : ℕ} (hlo : 223773659 ≤ n) (hhi : n ≤ 223953007) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 223953007 [26, 8, 14, 40, 10, 12, 28, 20, 52, 0, 22, 28, 20, 24, 4, 14, 46, 6, 2, 8, 0, 2, 14, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_223953008 {n : ℕ} (hlo : 223953008 ≤ n) (hhi : n ≤ 224132391) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 224132391 [8, 14, 2, 0, 52, 14, 22, 12, 2, 0, 8, 56, 0, 112, 6, 6, 30, 6, 2, 12, 2, 94, 6, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_224132392 {n : ℕ} (hlo : 224132392 ≤ n) (hhi : n ≤ 224311854) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 224311854 [12, 22, 26, 8, 0, 28, 58, 10, 10, 40, 4, 4, 26, 0, 88, 12, 18, 32, 10, 14, 2, 20, 2, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_224311855 {n : ℕ} (hlo : 224311855 ≤ n) (hhi : n ≤ 224491452) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 224491452 [20, 18, 28, 10, 22, 8, 22, 16, 4, 6, 2, 8, 64, 2, 24, 18, 6, 40, 0, 10, 0, 8, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_224491453 {n : ℕ} (hlo : 224491453 ≤ n) (hhi : n ≤ 224671125) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 224671125 [6, 16, 8, 32, 30, 8, 10, 0, 22, 56, 30, 10, 0, 14, 4, 14, 0, 10, 6, 16, 24, 22, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_224671126 {n : ℕ} (hlo : 224671126 ≤ n) (hhi : n ≤ 224850829) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 224850829 [0, 10, 14, 22, 22, 46, 34, 4, 22, 82, 20, 6, 14, 30, 6, 24, 4, 8, 12, 6, 34, 14, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_224850830 {n : ℕ} (hlo : 224850830 ≤ n) (hhi : n ≤ 225030600) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 225030600 [2, 4, 2, 10, 22, 46, 4, 2, 18, 26, 10, 26, 0, 10, 72, 42, 6, 6, 6, 34, 30, 14, 38, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_225030601 {n : ℕ} (hlo : 225030601 ≤ n) (hhi : n ≤ 225098017) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 225098017 [20, 20, 8, 40, 26, 0, 4, 16, 64] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h219135566 : n ≤ 219313051
  · exact covered_219135566 (by omega) h219135566
  by_cases h219313052 : n ≤ 219490573
  · exact covered_219313052 (by omega) h219313052
  by_cases h219490574 : n ≤ 219668155
  · exact covered_219490574 (by omega) h219490574
  by_cases h219668156 : n ≤ 219845842
  · exact covered_219668156 (by omega) h219668156
  by_cases h219845843 : n ≤ 220023612
  · exact covered_219845843 (by omega) h219845843
  by_cases h220023613 : n ≤ 220201429
  · exact covered_220023613 (by omega) h220023613
  by_cases h220201430 : n ≤ 220379392
  · exact covered_220201430 (by omega) h220201430
  by_cases h220379393 : n ≤ 220557330
  · exact covered_220379393 (by omega) h220379393
  by_cases h220557331 : n ≤ 220735407
  · exact covered_220557331 (by omega) h220557331
  by_cases h220735408 : n ≤ 220913521
  · exact covered_220735408 (by omega) h220735408
  by_cases h220913522 : n ≤ 221091711
  · exact covered_220913522 (by omega) h220913522
  by_cases h221091712 : n ≤ 221269983
  · exact covered_221091712 (by omega) h221091712
  by_cases h221269984 : n ≤ 221448282
  · exact covered_221269984 (by omega) h221269984
  by_cases h221448283 : n ≤ 221626648
  · exact covered_221448283 (by omega) h221448283
  by_cases h221626649 : n ≤ 221805178
  · exact covered_221626649 (by omega) h221626649
  by_cases h221805179 : n ≤ 221983741
  · exact covered_221805179 (by omega) h221805179
  by_cases h221983742 : n ≤ 222162426
  · exact covered_221983742 (by omega) h221983742
  by_cases h222162427 : n ≤ 222341220
  · exact covered_222162427 (by omega) h222162427
  by_cases h222341221 : n ≤ 222520047
  · exact covered_222341221 (by omega) h222341221
  by_cases h222520048 : n ≤ 222698943
  · exact covered_222520048 (by omega) h222520048
  by_cases h222698944 : n ≤ 222877831
  · exact covered_222698944 (by omega) h222698944
  by_cases h222877832 : n ≤ 223056867
  · exact covered_222877832 (by omega) h222877832
  by_cases h223056868 : n ≤ 223235940
  · exact covered_223056868 (by omega) h223056868
  by_cases h223235941 : n ≤ 223415134
  · exact covered_223235941 (by omega) h223235941
  by_cases h223415135 : n ≤ 223594387
  · exact covered_223415135 (by omega) h223415135
  by_cases h223594388 : n ≤ 223773658
  · exact covered_223594388 (by omega) h223594388
  by_cases h223773659 : n ≤ 223953007
  · exact covered_223773659 (by omega) h223773659
  by_cases h223953008 : n ≤ 224132391
  · exact covered_223953008 (by omega) h223953008
  by_cases h224132392 : n ≤ 224311854
  · exact covered_224132392 (by omega) h224132392
  by_cases h224311855 : n ≤ 224491452
  · exact covered_224311855 (by omega) h224311855
  by_cases h224491453 : n ≤ 224671125
  · exact covered_224491453 (by omega) h224491453
  by_cases h224671126 : n ≤ 224850829
  · exact covered_224671126 (by omega) h224671126
  by_cases h224850830 : n ≤ 225030600
  · exact covered_224850830 (by omega) h224850830
  exact covered_225030601 (by omega) hhi
