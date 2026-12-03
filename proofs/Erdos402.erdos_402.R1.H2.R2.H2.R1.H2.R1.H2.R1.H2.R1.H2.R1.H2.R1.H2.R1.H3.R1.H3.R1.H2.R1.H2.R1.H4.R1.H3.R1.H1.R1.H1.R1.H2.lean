import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-!
# Prime windows from 605,829,269 through 615,721,342
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_605829269 {n : ℕ} (hlo : 605829269 ≤ n) (hhi : n ≤ 606124570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 606124570 [28, 8, 0, 28, 4, 8, 0, 14, 4, 0, 6, 8, 0, 10, 14, 0, 4, 10, 42, 4, 14, 0, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_606124571 {n : ℕ} (hlo : 606124571 ≤ n) (hhi : n ≤ 606419871) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 606419871 [2, 12, 40, 34, 14, 12, 8, 24, 8, 18, 32, 6, 12, 6, 0, 24, 28, 8, 20, 8, 4, 6, 46, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_606419872 {n : ℕ} (hlo : 606419872 ≤ n) (hhi : n ≤ 606715201) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 606715201 [0, 18, 8, 10, 16, 4, 48, 22, 10, 12, 0, 66, 6, 4, 14, 42, 46, 14, 14, 8, 26, 52, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_606715202 {n : ℕ} (hlo : 606715202 ≤ n) (hhi : n ≤ 607010632) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 607010632 [22, 22, 4, 46, 64, 2, 4, 24, 16, 40, 12, 24, 8, 6, 16, 0, 20, 0, 20, 14, 4, 18, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_607010633 {n : ℕ} (hlo : 607010633 ≤ n) (hhi : n ≤ 607306162) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 607306162 [8, 24, 2, 0, 2, 16, 4, 36, 26, 6, 6, 30, 2, 24, 18, 16, 12, 26, 8, 4, 36, 34, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_607306163 {n : ℕ} (hlo : 607306163 ≤ n) (hhi : n ≤ 607601736) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 607601736 [16, 16, 28, 20, 0, 26, 12, 10, 2, 0, 6, 12, 6, 8, 30, 0, 24, 48, 16, 20, 14, 0, 40, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_607601737 {n : ℕ} (hlo : 607601737 ≤ n) (hhi : n ≤ 607897396) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 607897396 [26, 2, 10, 4, 30, 4, 10, 4, 38, 6, 2, 4, 14, 36, 22, 2, 6, 30, 10, 72, 10, 6, 8, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_607897397 {n : ℕ} (hlo : 607897397 ≤ n) (hhi : n ≤ 608193094) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 608193094 [2, 28, 40, 40, 12, 4, 46, 44, 40, 8, 4, 42, 38, 12, 4, 2, 0, 20, 6, 32, 4, 6, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_608193095 {n : ℕ} (hlo : 608193095 ≤ n) (hhi : n ≤ 608488909) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 608488909 [16, 20, 0, 28, 68, 10, 18, 10, 4, 10, 20, 36, 6, 18, 0, 0, 4, 8, 20, 4, 0, 22, 24, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_608488910 {n : ℕ} (hlo : 608488910 ≤ n) (hhi : n ≤ 608784760) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 608784760 [10, 26, 16, 16, 42, 22, 26, 0, 50, 26, 0, 4, 18, 0, 36, 0, 6, 34, 0, 52, 14, 0, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_608784761 {n : ℕ} (hlo : 608784761 ≤ n) (hhi : n ≤ 609080610) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 609080610 [4, 26, 10, 42, 2, 24, 22, 14, 6, 30, 6, 40, 12, 50, 36, 0, 12, 74, 20, 96, 10, 0, 8, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_609080611 {n : ℕ} (hlo : 609080611 ≤ n) (hhi : n ≤ 609376614) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 609376614 [0, 6, 16, 8, 0, 20, 70, 34, 0, 10, 38, 16, 2, 34, 8, 0, 6, 0, 46, 36, 32, 4, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_609376615 {n : ℕ} (hlo : 609376615 ≤ n) (hhi : n ≤ 609672706) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 609672706 [20, 10, 26, 10, 46, 4, 42, 26, 6, 6, 4, 2, 10, 8, 16, 0, 0, 38, 4, 2, 12, 28, 8, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_609672707 {n : ℕ} (hlo : 609672707 ≤ n) (hhi : n ≤ 609968880) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 609968880 [2, 36, 10, 10, 34, 4, 20, 6, 32, 0, 2, 34, 42, 0, 0, 12, 0, 50, 2, 14, 16, 14, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_609968881 {n : ℕ} (hlo : 609968881 ≤ n) (hhi : n ≤ 610265182) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 610265182 [2, 8, 24, 14, 0, 2, 4, 18, 26, 12, 6, 8, 6, 4, 0, 18, 24, 32, 4, 6, 14, 8, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_610265183 {n : ℕ} (hlo : 610265183 ≤ n) (hhi : n ≤ 610561473) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 610561473 [16, 46, 2, 22, 6, 2, 24, 32, 16, 6, 48, 18, 8, 24, 0, 0, 6, 2, 6, 22, 12, 40, 2, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_610561474 {n : ℕ} (hlo : 610561474 ≤ n) (hhi : n ≤ 610857922) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 610857922 [20, 2, 0, 8, 4, 4, 12, 28, 2, 18, 6, 8, 0, 18, 6, 48, 12, 12, 2, 2, 4, 2, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_610857923 {n : ℕ} (hlo : 610857923 ≤ n) (hhi : n ≤ 611154394) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 611154394 [4, 8, 6, 40, 62, 6, 4, 4, 34, 0, 18, 22, 0, 2, 10, 8, 4, 10, 0, 2, 10, 24, 26, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_611154395 {n : ℕ} (hlo : 611154395 ≤ n) (hhi : n ≤ 611450857) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 611450857 [40, 16, 28, 10, 4, 14, 0, 22, 4, 40, 2, 16, 12, 20, 18, 30, 76, 26, 44, 2, 20, 22, 0, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_611450858 {n : ℕ} (hlo : 611450858 ≤ n) (hhi : n ≤ 611747461) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 611747461 [16, 2, 28, 30, 16, 14, 6, 22, 10, 4, 24, 48, 20, 4, 12, 0, 6, 16, 2, 24, 20, 4, 18, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_611747462 {n : ℕ} (hlo : 611747462 ≤ n) (hhi : n ≤ 612044170) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 612044170 [4, 38, 0, 52, 2, 0, 2, 30, 2, 26, 0, 18, 0, 10, 12, 14, 4, 2, 22, 8, 18, 2, 22, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_612044171 {n : ℕ} (hlo : 612044171 ≤ n) (hhi : n ≤ 612340944) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 612340944 [20, 24, 4, 10, 58, 26, 10, 0, 4, 6, 4, 0, 8, 6, 4, 8, 66, 0, 16, 2, 14, 0, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_612340945 {n : ℕ} (hlo : 612340945 ≤ n) (hhi : n ≤ 612637737) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 612637737 [0, 4, 12, 10, 22, 4, 38, 16, 36, 18, 0, 10, 2, 18, 12, 24, 4, 4, 66, 16, 24, 20, 22, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_612637738 {n : ℕ} (hlo : 612637738 ≤ n) (hhi : n ≤ 612934665) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 612934665 [2, 20, 4, 0, 2, 4, 10, 28, 36, 24, 0, 6, 4, 24, 2, 6, 0, 24, 14, 16, 8, 32, 14, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_612934666 {n : ℕ} (hlo : 612934666 ≤ n) (hhi : n ≤ 613231671) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 613231671 [32, 2, 16, 0, 22, 8, 0, 2, 12, 10, 0, 42, 12, 2, 6, 0, 12, 12, 26, 16, 12, 2, 4, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_613231672 {n : ℕ} (hlo : 613231672 ≤ n) (hhi : n ≤ 613528644) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 613528644 [36, 22, 84, 16, 46, 22, 10, 26, 52, 6, 0, 6, 0, 42, 32, 4, 12, 16, 20, 2, 0, 8, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_613528645 {n : ℕ} (hlo : 613528645 ≤ n) (hhi : n ≤ 613825767) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 613825767 [20, 50, 16, 6, 22, 16, 8, 4, 4, 14, 6, 4, 0, 6, 26, 0, 22, 32, 2, 4, 0, 52, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_613825768 {n : ℕ} (hlo : 613825768 ≤ n) (hhi : n ≤ 614122911) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 614122911 [14, 2, 4, 30, 16, 2, 28, 18, 16, 10, 18, 12, 6, 14, 22, 6, 0, 40, 38, 36, 32, 4, 44, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_614122912 {n : ℕ} (hlo : 614122912 ≤ n) (hhi : n ≤ 614420157) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 614420157 [20, 20, 4, 4, 28, 6, 16, 20, 18, 4, 26, 0, 34, 8, 6, 10, 18, 8, 16, 12, 10, 26, 30, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_614420158 {n : ℕ} (hlo : 614420158 ≤ n) (hhi : n ≤ 614717476) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 614717476 [8, 34, 20, 4, 18, 20, 54, 10, 10, 28, 10, 2, 40, 48, 0, 0, 20, 16, 4, 0, 10, 2, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_614717477 {n : ℕ} (hlo : 614717477 ≤ n) (hhi : n ≤ 615014803) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 615014803 [74, 10, 20, 16, 42, 16, 16, 10, 2, 22, 38, 42, 0, 10, 18, 14, 52, 6, 10, 20, 8, 24, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_615014804 {n : ℕ} (hlo : 615014804 ≤ n) (hhi : n ≤ 615312292) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 615312292 [8, 16, 28, 16, 16, 4, 8, 12, 32, 6, 22, 2, 12, 16, 2, 4, 0, 2, 6, 22, 8, 8, 48, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_615312293 {n : ℕ} (hlo : 615312293 ≤ n) (hhi : n ≤ 615609777) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 615609777 [56, 2, 28, 30, 20, 4, 40, 16, 30, 8, 0, 30, 2, 10, 2, 4, 6, 116, 20, 18, 2, 2, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_615609778 {n : ℕ} (hlo : 615609778 ≤ n) (hhi : n ≤ 615721342) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 615721342 [32, 14, 2, 34, 24, 28, 56, 0, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h605829269 : n ≤ 606124570
  · exact covered_605829269 (by omega) h605829269
  by_cases h606124571 : n ≤ 606419871
  · exact covered_606124571 (by omega) h606124571
  by_cases h606419872 : n ≤ 606715201
  · exact covered_606419872 (by omega) h606419872
  by_cases h606715202 : n ≤ 607010632
  · exact covered_606715202 (by omega) h606715202
  by_cases h607010633 : n ≤ 607306162
  · exact covered_607010633 (by omega) h607010633
  by_cases h607306163 : n ≤ 607601736
  · exact covered_607306163 (by omega) h607306163
  by_cases h607601737 : n ≤ 607897396
  · exact covered_607601737 (by omega) h607601737
  by_cases h607897397 : n ≤ 608193094
  · exact covered_607897397 (by omega) h607897397
  by_cases h608193095 : n ≤ 608488909
  · exact covered_608193095 (by omega) h608193095
  by_cases h608488910 : n ≤ 608784760
  · exact covered_608488910 (by omega) h608488910
  by_cases h608784761 : n ≤ 609080610
  · exact covered_608784761 (by omega) h608784761
  by_cases h609080611 : n ≤ 609376614
  · exact covered_609080611 (by omega) h609080611
  by_cases h609376615 : n ≤ 609672706
  · exact covered_609376615 (by omega) h609376615
  by_cases h609672707 : n ≤ 609968880
  · exact covered_609672707 (by omega) h609672707
  by_cases h609968881 : n ≤ 610265182
  · exact covered_609968881 (by omega) h609968881
  by_cases h610265183 : n ≤ 610561473
  · exact covered_610265183 (by omega) h610265183
  by_cases h610561474 : n ≤ 610857922
  · exact covered_610561474 (by omega) h610561474
  by_cases h610857923 : n ≤ 611154394
  · exact covered_610857923 (by omega) h610857923
  by_cases h611154395 : n ≤ 611450857
  · exact covered_611154395 (by omega) h611154395
  by_cases h611450858 : n ≤ 611747461
  · exact covered_611450858 (by omega) h611450858
  by_cases h611747462 : n ≤ 612044170
  · exact covered_611747462 (by omega) h611747462
  by_cases h612044171 : n ≤ 612340944
  · exact covered_612044171 (by omega) h612044171
  by_cases h612340945 : n ≤ 612637737
  · exact covered_612340945 (by omega) h612340945
  by_cases h612637738 : n ≤ 612934665
  · exact covered_612637738 (by omega) h612637738
  by_cases h612934666 : n ≤ 613231671
  · exact covered_612934666 (by omega) h612934666
  by_cases h613231672 : n ≤ 613528644
  · exact covered_613231672 (by omega) h613231672
  by_cases h613528645 : n ≤ 613825767
  · exact covered_613528645 (by omega) h613528645
  by_cases h613825768 : n ≤ 614122911
  · exact covered_613825768 (by omega) h613825768
  by_cases h614122912 : n ≤ 614420157
  · exact covered_614122912 (by omega) h614122912
  by_cases h614420158 : n ≤ 614717476
  · exact covered_614420158 (by omega) h614420158
  by_cases h614717477 : n ≤ 615014803
  · exact covered_614717477 (by omega) h614717477
  by_cases h615014804 : n ≤ 615312292
  · exact covered_615014804 (by omega) h615014804
  by_cases h615312293 : n ≤ 615609777
  · exact covered_615312293 (by omega) h615312293
  exact covered_615609778 (by omega) hhi
