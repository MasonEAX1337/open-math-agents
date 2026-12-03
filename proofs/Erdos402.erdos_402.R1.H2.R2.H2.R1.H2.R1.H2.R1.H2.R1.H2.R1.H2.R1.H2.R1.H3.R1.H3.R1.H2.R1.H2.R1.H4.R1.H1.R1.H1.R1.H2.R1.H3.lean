import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-!
# Prime windows from 121,008,413 through 125,453,691
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_121008413 {n : ℕ} (hlo : 121008413 ≤ n) (hhi : n ≤ 121140337) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 121140337 [2, 12, 2, 4, 0, 22, 4, 14, 0, 4, 2, 22, 32, 70, 2, 4, 26, 2, 2, 0, 4, 12, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_121140338 {n : ℕ} (hlo : 121140338 ≤ n) (hhi : n ≤ 121272352) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 121272352 [8, 4, 12, 8, 4, 0, 28, 14, 4, 12, 2, 6, 4, 12, 40, 0, 14, 8, 4, 12, 14, 10, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_121272353 {n : ℕ} (hlo : 121272353 ≤ n) (hhi : n ≤ 121404359) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 121404359 [8, 10, 12, 10, 2, 4, 24, 0, 14, 22, 2, 12, 6, 16, 2, 26, 70, 32, 30, 10, 24, 14, 34, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_121404360 {n : ℕ} (hlo : 121404360 ≤ n) (hhi : n ≤ 121536418) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 121536418 [0, 16, 10, 4, 2, 4, 18, 20, 18, 6, 42, 28, 6, 62, 20, 36, 2, 8, 4, 42, 2, 44, 30, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_121536419 {n : ℕ} (hlo : 121536419 ≤ n) (hhi : n ≤ 121668626) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 121668626 [10, 16, 2, 6, 28, 2, 8, 4, 26, 0, 12, 10, 8, 22, 4, 12, 10, 12, 20, 2, 14, 4, 4, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_121668627 {n : ℕ} (hlo : 121668627 ≤ n) (hhi : n ≤ 121800815) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 121800815 [4, 12, 40, 4, 58, 4, 84, 24, 16, 14, 6, 30, 6, 24, 8, 30, 2, 20, 10, 14, 0, 32, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_121800816 {n : ℕ} (hlo : 121800816 ≤ n) (hhi : n ≤ 121933166) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 121933166 [18, 4, 2, 24, 16, 20, 8, 12, 10, 26, 4, 6, 8, 30, 8, 6, 22, 2, 18, 2, 22, 0, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_121933167 {n : ℕ} (hlo : 121933167 ≤ n) (hhi : n ≤ 122065549) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 122065549 [12, 8, 4, 4, 28, 16, 38, 6, 6, 4, 14, 48, 34, 18, 10, 20, 6, 4, 14, 2, 12, 8, 10, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_122065550 {n : ℕ} (hlo : 122065550 ≤ n) (hhi : n ≤ 122197987) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 122197987 [20, 78, 8, 4, 22, 46, 0, 44, 4, 0, 2, 10, 6, 2, 6, 22, 0, 8, 2, 8, 50, 34, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_122197988 {n : ℕ} (hlo : 122197988 ≤ n) (hhi : n ≤ 122330384) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 122330384 [38, 34, 64, 36, 4, 10, 6, 120, 18, 70, 6, 18, 0, 8, 0, 4, 12, 2, 68, 22, 8, 12, 4, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_122330385 {n : ℕ} (hlo : 122330385 ≤ n) (hhi : n ≤ 122462932) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 122462932 [0, 2, 10, 12, 4, 2, 12, 6, 42, 12, 0, 30, 18, 20, 6, 40, 74, 48, 2, 38, 46, 2, 20, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_122462933 {n : ℕ} (hlo : 122462933 ≤ n) (hhi : n ≤ 122595527) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 122595527 [4, 2, 16, 6, 38, 28, 24, 24, 24, 20, 10, 30, 36, 24, 8, 16, 98, 8, 0, 50, 14, 8, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_122595528 {n : ℕ} (hlo : 122595528 ≤ n) (hhi : n ≤ 122728235) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 122728235 [12, 10, 14, 22, 52, 4, 26, 10, 2, 10, 30, 18, 0, 60, 8, 22, 18, 4, 24, 2, 52, 6, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_122728236 {n : ℕ} (hlo : 122728236 ≤ n) (hhi : n ≤ 122861059) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 122861059 [4, 4, 6, 10, 4, 14, 0, 50, 16, 54, 12, 6, 56, 4, 2, 4, 0, 44, 4, 6, 8, 2, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_122861060 {n : ℕ} (hlo : 122861060 ≤ n) (hhi : n ≤ 122993921) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 122993921 [8, 40, 22, 24, 8, 0, 4, 18, 0, 48, 30, 8, 12, 18, 12, 40, 0, 10, 8, 24, 8, 2, 42, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_122993922 {n : ℕ} (hlo : 122993922 ≤ n) (hhi : n ≤ 123126899) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 123126899 [0, 4, 16, 26, 24, 14, 6, 38, 6, 36, 12, 12, 16, 2, 2, 30, 2, 2, 14, 28, 0, 2, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_123126900 {n : ℕ} (hlo : 123126900 ≤ n) (hhi : n ≤ 123259921) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 123259921 [6, 10, 28, 2, 6, 4, 34, 26, 24, 10, 2, 0, 0, 0, 0, 8, 14, 26, 26, 32, 14, 40, 14, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_123259922 {n : ℕ} (hlo : 123259922 ≤ n) (hhi : n ≤ 123392980) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 123392980 [14, 6, 4, 2, 0, 20, 54, 16, 62, 34, 6, 12, 20, 60, 6, 36, 2, 2, 8, 2, 20, 22, 18, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_123392981 {n : ℕ} (hlo : 123392981 ≤ n) (hhi : n ≤ 123526207) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 123526207 [10, 8, 10, 0, 4, 2, 10, 32, 10, 0, 24, 0, 12, 14, 12, 6, 20, 2, 8, 2, 14, 16, 26, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_123526208 {n : ℕ} (hlo : 123526208 ≤ n) (hhi : n ≤ 123659425) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 123659425 [26, 16, 4, 28, 6, 8, 6, 6, 18, 34, 14, 12, 4, 66, 6, 38, 4, 2, 0, 28, 36, 2, 20, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_123659426 {n : ℕ} (hlo : 123659426 ≤ n) (hhi : n ≤ 123792607) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 123792607 [20, 22, 4, 34, 70, 12, 34, 42, 60, 4, 24, 6, 2, 4, 8, 56, 24, 44, 32, 52, 6, 46, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_123792608 {n : ℕ} (hlo : 123792608 ≤ n) (hhi : n ≤ 123925966) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 123925966 [2, 22, 30, 2, 18, 28, 14, 6, 48, 36, 14, 6, 6, 28, 14, 2, 14, 6, 2, 58, 2, 2, 0, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_123925967 {n : ℕ} (hlo : 123925967 ≤ n) (hhi : n ≤ 124059385) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 124059385 [26, 18, 10, 32, 22, 12, 4, 10, 12, 0, 48, 44, 12, 70, 24, 20, 28, 0, 2, 4, 12, 10, 18, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_124059386 {n : ℕ} (hlo : 124059386 ≤ n) (hhi : n ≤ 124192874) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 124192874 [22, 26, 16, 4, 52, 0, 20, 6, 32, 36, 6, 18, 42, 6, 0, 38, 2, 0, 20, 10, 14, 32, 36, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_124192875 {n : ℕ} (hlo : 124192875 ≤ n) (hhi : n ≤ 124326500) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 124326500 [12, 16, 2, 4, 22, 4, 6, 34, 24, 14, 18, 0, 4, 12, 30, 8, 2, 38, 22, 24, 2, 2, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_124326501 {n : ℕ} (hlo : 124326501 ≤ n) (hhi : n ≤ 124460144) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 124460144 [22, 28, 22, 18, 16, 2, 6, 22, 14, 24, 36, 0, 28, 32, 12, 20, 8, 14, 2, 2, 24, 22, 30, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_124460145 {n : ℕ} (hlo : 124460145 ≤ n) (hhi : n ≤ 124593890) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 124593890 [18, 2, 4, 0, 4, 10, 2, 30, 8, 6, 16, 20, 0, 0, 0, 26, 2, 14, 0, 26, 20, 82, 6, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_124593891 {n : ℕ} (hlo : 124593891 ≤ n) (hhi : n ≤ 124727705) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 124727705 [0, 14, 48, 2, 24, 16, 8, 18, 6, 6, 8, 12, 28, 6, 30, 32, 52, 0, 28, 6, 4, 2, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_124727706 {n : ℕ} (hlo : 124727706 ≤ n) (hhi : n ≤ 124861571) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 124861571 [4, 0, 20, 4, 0, 2, 42, 10, 0, 32, 66, 4, 0, 98, 4, 2, 8, 52, 2, 24, 10, 0, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_124861572 {n : ℕ} (hlo : 124861572 ≤ n) (hhi : n ≤ 124995556) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 124995556 [4, 18, 14, 34, 4, 12, 22, 28, 2, 12, 4, 32, 0, 10, 30, 10, 0, 20, 8, 8, 2, 10, 26, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_124995557 {n : ℕ} (hlo : 124995557 ≤ n) (hhi : n ≤ 125129627) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 125129627 [2, 6, 10, 2, 30, 4, 10, 4, 6, 14, 10, 0, 2, 22, 24, 10, 14, 6, 14, 8, 2, 2, 62, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_125129628 {n : ℕ} (hlo : 125129628 ≤ n) (hhi : n ≤ 125263718) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 125263718 [16, 16, 12, 14, 36, 28, 8, 14, 18, 18, 4, 2, 6, 30, 4, 32, 8, 26, 20, 20, 16, 30, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_125263719 {n : ℕ} (hlo : 125263719 ≤ n) (hhi : n ≤ 125397766) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 125397766 [36, 38, 30, 28, 44, 4, 24, 60, 30, 18, 24, 4, 14, 0, 12, 0, 32, 58, 12, 8, 20, 46, 60, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_125397767 {n : ℕ} (hlo : 125397767 ≤ n) (hhi : n ≤ 125453691) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 125453691 [4, 16, 20, 0, 20, 16, 0, 30, 30, 22] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases h121008413 : n ≤ 121140337
  · exact covered_121008413 (by omega) h121008413
  by_cases h121140338 : n ≤ 121272352
  · exact covered_121140338 (by omega) h121140338
  by_cases h121272353 : n ≤ 121404359
  · exact covered_121272353 (by omega) h121272353
  by_cases h121404360 : n ≤ 121536418
  · exact covered_121404360 (by omega) h121404360
  by_cases h121536419 : n ≤ 121668626
  · exact covered_121536419 (by omega) h121536419
  by_cases h121668627 : n ≤ 121800815
  · exact covered_121668627 (by omega) h121668627
  by_cases h121800816 : n ≤ 121933166
  · exact covered_121800816 (by omega) h121800816
  by_cases h121933167 : n ≤ 122065549
  · exact covered_121933167 (by omega) h121933167
  by_cases h122065550 : n ≤ 122197987
  · exact covered_122065550 (by omega) h122065550
  by_cases h122197988 : n ≤ 122330384
  · exact covered_122197988 (by omega) h122197988
  by_cases h122330385 : n ≤ 122462932
  · exact covered_122330385 (by omega) h122330385
  by_cases h122462933 : n ≤ 122595527
  · exact covered_122462933 (by omega) h122462933
  by_cases h122595528 : n ≤ 122728235
  · exact covered_122595528 (by omega) h122595528
  by_cases h122728236 : n ≤ 122861059
  · exact covered_122728236 (by omega) h122728236
  by_cases h122861060 : n ≤ 122993921
  · exact covered_122861060 (by omega) h122861060
  by_cases h122993922 : n ≤ 123126899
  · exact covered_122993922 (by omega) h122993922
  by_cases h123126900 : n ≤ 123259921
  · exact covered_123126900 (by omega) h123126900
  by_cases h123259922 : n ≤ 123392980
  · exact covered_123259922 (by omega) h123259922
  by_cases h123392981 : n ≤ 123526207
  · exact covered_123392981 (by omega) h123392981
  by_cases h123526208 : n ≤ 123659425
  · exact covered_123526208 (by omega) h123526208
  by_cases h123659426 : n ≤ 123792607
  · exact covered_123659426 (by omega) h123659426
  by_cases h123792608 : n ≤ 123925966
  · exact covered_123792608 (by omega) h123792608
  by_cases h123925967 : n ≤ 124059385
  · exact covered_123925967 (by omega) h123925967
  by_cases h124059386 : n ≤ 124192874
  · exact covered_124059386 (by omega) h124059386
  by_cases h124192875 : n ≤ 124326500
  · exact covered_124192875 (by omega) h124192875
  by_cases h124326501 : n ≤ 124460144
  · exact covered_124326501 (by omega) h124326501
  by_cases h124460145 : n ≤ 124593890
  · exact covered_124460145 (by omega) h124460145
  by_cases h124593891 : n ≤ 124727705
  · exact covered_124593891 (by omega) h124593891
  by_cases h124727706 : n ≤ 124861571
  · exact covered_124727706 (by omega) h124727706
  by_cases h124861572 : n ≤ 124995556
  · exact covered_124861572 (by omega) h124861572
  by_cases h124995557 : n ≤ 125129627
  · exact covered_124995557 (by omega) h124995557
  by_cases h125129628 : n ≤ 125263718
  · exact covered_125129628 (by omega) h125129628
  by_cases h125263719 : n ≤ 125397766
  · exact covered_125263719 (by omega) h125263719
  exact covered_125397767 (by omega) hhi
