import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-!
# Prime windows from 243,474,623 through 249,765,646
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_243474623 {n : ℕ} (hlo : 243474623 ≤ n) (hhi : n ≤ 243661739) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 243661739 [22, 12, 0, 22, 12, 8, 34, 6, 6, 38, 56, 8, 10, 2, 8, 44, 8, 8, 6, 8, 16, 6, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_243661740 {n : ℕ} (hlo : 243661740 ≤ n) (hhi : n ≤ 243848837) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 243848837 [10, 74, 12, 36, 24, 4, 18, 18, 12, 8, 46, 32, 48, 4, 14, 6, 34, 14, 22, 18, 8, 4, 48, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_243848838 {n : ℕ} (hlo : 243848838 ≤ n) (hhi : n ≤ 244036127) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 244036127 [4, 6, 12, 0, 24, 8, 6, 12, 10, 10, 6, 2, 22, 14, 0, 10, 0, 18, 8, 12, 14, 0, 46, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_244036128 {n : ℕ} (hlo : 244036128 ≤ n) (hhi : n ≤ 244223438) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 244223438 [4, 6, 12, 48, 2, 6, 28, 6, 54, 28, 24, 26, 4, 2, 0, 46, 32, 8, 12, 2, 30, 8, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_244223439 {n : ℕ} (hlo : 244223439 ≤ n) (hhi : n ≤ 244410745) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 244410745 [10, 14, 34, 12, 14, 24, 12, 48, 10, 14, 32, 20, 32, 98, 16, 14, 26, 4, 10, 2, 60, 46, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_244410746 {n : ℕ} (hlo : 244410746 ≤ n) (hhi : n ≤ 244598170) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 244598170 [20, 8, 12, 58, 0, 0, 36, 12, 26, 2, 44, 48, 34, 8, 8, 0, 40, 14, 10, 24, 8, 24, 16, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_244598171 {n : ℕ} (hlo : 244598171 ≤ n) (hhi : n ≤ 244785704) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 244785704 [8, 2, 4, 20, 22, 14, 4, 8, 28, 34, 12, 20, 14, 20, 14, 4, 12, 22, 36, 10, 22, 22, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_244785705 {n : ℕ} (hlo : 244785705 ≤ n) (hhi : n ≤ 244973279) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 244973279 [22, 26, 0, 18, 6, 28, 30, 12, 0, 68, 10, 0, 10, 0, 2, 40, 32, 50, 0, 22, 16, 8, 4, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_244973280 {n : ℕ} (hlo : 244973280 ≤ n) (hhi : n ≤ 245160949) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 245160949 [42, 12, 30, 4, 0, 20, 12, 4, 6, 4, 42, 4, 36, 44, 34, 30, 14, 6, 4, 14, 0, 20, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_245160950 {n : ℕ} (hlo : 245160950 ≤ n) (hhi : n ≤ 245348771) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 245348771 [16, 0, 16, 8, 12, 10, 8, 0, 0, 0, 14, 8, 22, 8, 2, 6, 26, 12, 8, 0, 22, 20, 22, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_245348772 {n : ℕ} (hlo : 245348772 ≤ n) (hhi : n ≤ 245536564) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 245536564 [60, 12, 10, 0, 12, 2, 102, 6, 0, 12, 32, 26, 8, 10, 26, 30, 26, 22, 16, 0, 4, 8, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_245536565 {n : ℕ} (hlo : 245536565 ≤ n) (hhi : n ≤ 245724392) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 245724392 [20, 0, 2, 12, 0, 22, 6, 18, 104, 14, 8, 2, 66, 14, 32, 74, 2, 6, 10, 34, 28, 10, 22, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_245724393 {n : ℕ} (hlo : 245724393 ≤ n) (hhi : n ≤ 245912371) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 245912371 [12, 12, 0, 22, 12, 90, 12, 0, 0, 2, 16, 0, 14, 16, 20, 18, 10, 2, 18, 26, 4, 0, 26, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_245912372 {n : ℕ} (hlo : 245912372 ≤ n) (hhi : n ≤ 246100475) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 246100475 [10, 60, 10, 14, 16, 0, 6, 18, 2, 2, 0, 2, 2, 4, 12, 26, 16, 2, 16, 10, 10, 6, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_246100476 {n : ℕ} (hlo : 246100476 ≤ n) (hhi : n ≤ 246288616) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 246288616 [12, 10, 48, 2, 16, 24, 32, 6, 22, 4, 18, 16, 8, 12, 4, 0, 4, 10, 10, 4, 22, 26, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_246288617 {n : ℕ} (hlo : 246288617 ≤ n) (hhi : n ≤ 246476773) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 246476773 [2, 6, 0, 14, 18, 30, 10, 74, 6, 56, 2, 44, 18, 28, 2, 30, 16, 8, 18, 4, 26, 12, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_246476774 {n : ℕ} (hlo : 246476774 ≤ n) (hhi : n ≤ 246665002) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 246665002 [14, 2, 4, 42, 2, 4, 0, 12, 6, 28, 6, 52, 0, 4, 18, 46, 6, 12, 26, 42, 20, 10, 42, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_246665003 {n : ℕ} (hlo : 246665003 ≤ n) (hhi : n ≤ 246853342) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 246853342 [22, 0, 10, 74, 12, 0, 24, 30, 34, 4, 0, 2, 16, 0, 28, 0, 2, 22, 6, 26, 16, 18, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_246853343 {n : ℕ} (hlo : 246853343 ≤ n) (hhi : n ≤ 247041664) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 247041664 [16, 4, 0, 24, 14, 40, 0, 26, 6, 36, 2, 38, 8, 26, 14, 38, 10, 32, 70, 72, 34, 2, 10, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_247041665 {n : ℕ} (hlo : 247041665 ≤ n) (hhi : n ≤ 247230187) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 247230187 [8, 24, 0, 14, 24, 12, 6, 4, 0, 62, 2, 2, 10, 0, 20, 14, 34, 4, 10, 8, 10, 0, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_247230188 {n : ℕ} (hlo : 247230188 ≤ n) (hhi : n ≤ 247418656) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 247418656 [14, 36, 50, 30, 18, 18, 6, 18, 4, 10, 12, 2, 76, 6, 4, 44, 6, 34, 60, 32, 28, 6, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_247418657 {n : ℕ} (hlo : 247418657 ≤ n) (hhi : n ≤ 247607254) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 247607254 [10, 16, 8, 4, 20, 22, 18, 0, 0, 64, 6, 14, 26, 22, 2, 26, 12, 36, 4, 16, 26, 40, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_247607255 {n : ℕ} (hlo : 247607255 ≤ n) (hhi : n ≤ 247795991) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 247795991 [8, 6, 54, 8, 6, 6, 6, 22, 6, 8, 4, 0, 8, 2, 2, 14, 2, 0, 62, 12, 8, 6, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_247795992 {n : ℕ} (hlo : 247795992 ≤ n) (hhi : n ≤ 247984748) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 247984748 [4, 24, 6, 80, 22, 6, 14, 16, 0, 2, 2, 4, 0, 46, 2, 0, 56, 0, 16, 8, 10, 4, 28, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_247984749 {n : ℕ} (hlo : 247984749 ≤ n) (hhi : n ≤ 248173523) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 248173523 [18, 0, 10, 6, 32, 4, 38, 78, 4, 82, 18, 2, 2, 52, 0, 38, 2, 34, 22, 10, 10, 12, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_248173524 {n : ℕ} (hlo : 248173524 ≤ n) (hhi : n ≤ 248362438) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 248362438 [4, 26, 12, 6, 16, 0, 8, 10, 0, 32, 10, 6, 4, 42, 10, 14, 26, 52, 2, 36, 20, 16, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_248362439 {n : ℕ} (hlo : 248362439 ≤ n) (hhi : n ≤ 248551423) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 248551423 [10, 10, 8, 4, 6, 2, 0, 24, 6, 20, 0, 8, 14, 4, 24, 32, 64, 62, 36, 10, 4, 10, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_248551424 {n : ℕ} (hlo : 248551424 ≤ n) (hhi : n ≤ 248740414) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 248740414 [34, 0, 6, 22, 0, 36, 24, 38, 4, 16, 24, 8, 2, 46, 12, 10, 2, 70, 8, 16, 34, 48, 16, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_248740415 {n : ℕ} (hlo : 248740415 ≤ n) (hhi : n ≤ 248929478) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 248929478 [2, 2, 16, 8, 10, 8, 70, 12, 6, 56, 26, 50, 20, 16, 12, 2, 32, 6, 14, 18, 28, 68, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_248929479 {n : ℕ} (hlo : 248929479 ≤ n) (hhi : n ≤ 249118727) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 249118727 [4, 0, 10, 8, 10, 24, 8, 34, 14, 4, 4, 0, 10, 60, 2, 2, 8, 2, 18, 10, 8, 18, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_249118728 {n : ℕ} (hlo : 249118728 ≤ n) (hhi : n ≤ 249308009) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 249308009 [28, 10, 30, 6, 24, 32, 0, 6, 22, 18, 10, 0, 58, 2, 0, 10, 8, 8, 2, 18, 32, 6, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_249308010 {n : ℕ} (hlo : 249308010 ≤ n) (hhi : n ≤ 249497354) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 249497354 [12, 10, 18, 0, 36, 10, 66, 0, 0, 2, 8, 78, 14, 16, 2, 0, 10, 2, 16, 16, 8, 0, 20, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_249497355 {n : ℕ} (hlo : 249497355 ≤ n) (hhi : n ≤ 249686702) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 249686702 [6, 2, 48, 2, 52, 66, 6, 18, 2, 54, 2, 8, 20, 12, 8, 22, 8, 6, 0, 10, 16, 2, 46, 82] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_249686703 {n : ℕ} (hlo : 249686703 ≤ n) (hhi : n ≤ 249765646) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 249765646 [22, 4, 6, 6, 12, 12, 8, 70, 8, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro n hlo hhi
  by_cases h243474623 : n ≤ 243661739
  · exact covered_243474623 (by omega) h243474623
  by_cases h243661740 : n ≤ 243848837
  · exact covered_243661740 (by omega) h243661740
  by_cases h243848838 : n ≤ 244036127
  · exact covered_243848838 (by omega) h243848838
  by_cases h244036128 : n ≤ 244223438
  · exact covered_244036128 (by omega) h244036128
  by_cases h244223439 : n ≤ 244410745
  · exact covered_244223439 (by omega) h244223439
  by_cases h244410746 : n ≤ 244598170
  · exact covered_244410746 (by omega) h244410746
  by_cases h244598171 : n ≤ 244785704
  · exact covered_244598171 (by omega) h244598171
  by_cases h244785705 : n ≤ 244973279
  · exact covered_244785705 (by omega) h244785705
  by_cases h244973280 : n ≤ 245160949
  · exact covered_244973280 (by omega) h244973280
  by_cases h245160950 : n ≤ 245348771
  · exact covered_245160950 (by omega) h245160950
  by_cases h245348772 : n ≤ 245536564
  · exact covered_245348772 (by omega) h245348772
  by_cases h245536565 : n ≤ 245724392
  · exact covered_245536565 (by omega) h245536565
  by_cases h245724393 : n ≤ 245912371
  · exact covered_245724393 (by omega) h245724393
  by_cases h245912372 : n ≤ 246100475
  · exact covered_245912372 (by omega) h245912372
  by_cases h246100476 : n ≤ 246288616
  · exact covered_246100476 (by omega) h246100476
  by_cases h246288617 : n ≤ 246476773
  · exact covered_246288617 (by omega) h246288617
  by_cases h246476774 : n ≤ 246665002
  · exact covered_246476774 (by omega) h246476774
  by_cases h246665003 : n ≤ 246853342
  · exact covered_246665003 (by omega) h246665003
  by_cases h246853343 : n ≤ 247041664
  · exact covered_246853343 (by omega) h246853343
  by_cases h247041665 : n ≤ 247230187
  · exact covered_247041665 (by omega) h247041665
  by_cases h247230188 : n ≤ 247418656
  · exact covered_247230188 (by omega) h247230188
  by_cases h247418657 : n ≤ 247607254
  · exact covered_247418657 (by omega) h247418657
  by_cases h247607255 : n ≤ 247795991
  · exact covered_247607255 (by omega) h247607255
  by_cases h247795992 : n ≤ 247984748
  · exact covered_247795992 (by omega) h247795992
  by_cases h247984749 : n ≤ 248173523
  · exact covered_247984749 (by omega) h247984749
  by_cases h248173524 : n ≤ 248362438
  · exact covered_248173524 (by omega) h248173524
  by_cases h248362439 : n ≤ 248551423
  · exact covered_248362439 (by omega) h248362439
  by_cases h248551424 : n ≤ 248740414
  · exact covered_248551424 (by omega) h248551424
  by_cases h248740415 : n ≤ 248929478
  · exact covered_248740415 (by omega) h248740415
  by_cases h248929479 : n ≤ 249118727
  · exact covered_248929479 (by omega) h248929479
  by_cases h249118728 : n ≤ 249308009
  · exact covered_249118728 (by omega) h249118728
  by_cases h249308010 : n ≤ 249497354
  · exact covered_249308010 (by omega) h249308010
  by_cases h249497355 : n ≤ 249686702
  · exact covered_249497355 (by omega) h249497355
  exact covered_249686703 (by omega) hhi
