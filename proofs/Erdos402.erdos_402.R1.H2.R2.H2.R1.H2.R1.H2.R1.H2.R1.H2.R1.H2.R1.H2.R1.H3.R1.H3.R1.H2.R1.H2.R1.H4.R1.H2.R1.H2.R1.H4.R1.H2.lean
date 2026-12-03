import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1

/-!
# Prime windows from 466,987,437 through 475,687,122
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_466987437 {n : ℕ} (hlo : 466987437 ≤ n) (hhi : n ≤ 467246570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 467246570 [36, 30, 22, 38, 36, 4, 2, 18, 12, 8, 22, 32, 6, 26, 2, 68, 36, 2, 16, 0, 2, 36, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_467246571 {n : ℕ} (hlo : 467246571 ≤ n) (hhi : n ≤ 467505858) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 467505858 [4, 32, 28, 24, 2, 4, 8, 24, 14, 6, 8, 14, 40, 2, 0, 10, 16, 8, 6, 44, 4, 0, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_467505859 {n : ℕ} (hlo : 467505859 ≤ n) (hhi : n ≤ 467765153) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 467765153 [14, 6, 12, 70, 8, 18, 24, 4, 38, 10, 38, 0, 16, 2, 18, 32, 34, 4, 12, 22, 10, 10, 16, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_467765154 {n : ℕ} (hlo : 467765154 ≤ n) (hhi : n ≤ 468024506) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 468024506 [6, 0, 64, 18, 0, 0, 0, 0, 2, 8, 8, 16, 8, 0, 182, 8, 0, 82, 22, 2, 10, 0, 22, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_468024507 {n : ℕ} (hlo : 468024507 ≤ n) (hhi : n ≤ 468283934) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 468283934 [0, 58, 6, 18, 24, 20, 24, 18, 24, 22, 14, 2, 2, 42, 8, 4, 10, 26, 30, 10, 28, 22, 28, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_468283935 {n : ℕ} (hlo : 468283935 ≤ n) (hhi : n ≤ 468543485) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 468543485 [12, 0, 10, 0, 6, 20, 6, 18, 6, 46, 12, 22, 36, 20, 14, 8, 58, 6, 16, 16, 16, 4, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_468543486 {n : ℕ} (hlo : 468543486 ≤ n) (hhi : n ≤ 468803096) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 468803096 [4, 24, 50, 4, 12, 6, 12, 6, 32, 16, 18, 14, 22, 24, 16, 6, 22, 52, 10, 4, 0, 8, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_468803097 {n : ℕ} (hlo : 468803097 ≤ n) (hhi : n ≤ 469062765) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 469062765 [0, 10, 0, 6, 12, 18, 60, 18, 2, 8, 2, 10, 12, 20, 8, 20, 52, 4, 58, 22, 0, 28, 34, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_469062766 {n : ℕ} (hlo : 469062766 ≤ n) (hhi : n ≤ 469322481) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 469322481 [8, 16, 26, 4, 8, 30, 22, 8, 14, 2, 2, 6, 44, 34, 32, 32, 34, 22, 64, 14, 6, 16, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_469322482 {n : ℕ} (hlo : 469322482 ≤ n) (hhi : n ≤ 469582292) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 469582292 [6, 32, 4, 2, 22, 44, 28, 74, 2, 30, 32, 4, 8, 54, 20, 8, 0, 10, 2, 0, 10, 8, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_469582293 {n : ℕ} (hlo : 469582293 ≤ n) (hhi : n ≤ 469842170) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 469842170 [22, 6, 18, 8, 30, 28, 14, 10, 14, 4, 14, 18, 34, 0, 44, 14, 6, 10, 28, 64, 34, 4, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_469842171 {n : ℕ} (hlo : 469842171 ≤ n) (hhi : n ≤ 470102147) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 470102147 [4, 36, 38, 10, 6, 6, 8, 0, 8, 0, 32, 10, 0, 2, 38, 16, 56, 42, 2, 24, 2, 12, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_470102148 {n : ℕ} (hlo : 470102148 ≤ n) (hhi : n ≤ 470362154) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 470362154 [6, 0, 40, 0, 44, 24, 6, 0, 26, 0, 22, 32, 32, 54, 8, 8, 0, 16, 44, 18, 8, 30, 16, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_470362155 {n : ℕ} (hlo : 470362155 ≤ n) (hhi : n ≤ 470622249) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 470622249 [16, 26, 30, 54, 12, 18, 10, 6, 28, 24, 8, 14, 44, 4, 18, 4, 2, 16, 0, 4, 26, 22, 4, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_470622250 {n : ℕ} (hlo : 470622250 ≤ n) (hhi : n ≤ 470882432) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 470882432 [2, 4, 24, 14, 12, 34, 6, 2, 2, 24, 20, 2, 28, 14, 18, 26, 0, 2, 12, 20, 30, 32, 60, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_470882433 {n : ℕ} (hlo : 470882433 ≤ n) (hhi : n ≤ 471142709) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 471142709 [18, 12, 0, 18, 6, 52, 0, 0, 4, 18, 4, 0, 10, 48, 14, 26, 0, 10, 22, 22, 16, 14, 30, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_471142710 {n : ℕ} (hlo : 471142710 ≤ n) (hhi : n ≤ 471402932) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 471402932 [0, 24, 0, 30, 10, 12, 14, 22, 4, 6, 22, 42, 26, 20, 20, 40, 56, 52, 52, 30, 2, 54, 50, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_471402933 {n : ℕ} (hlo : 471402933 ≤ n) (hhi : n ≤ 471663371) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 471663371 [16, 14, 12, 34, 12, 0, 0, 14, 36, 34, 8, 6, 20, 14, 2, 20, 0, 4, 8, 16, 0, 10, 26, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_471663372 {n : ℕ} (hlo : 471663372 ≤ n) (hhi : n ≤ 471923898) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 471923898 [0, 12, 28, 20, 10, 6, 20, 6, 26, 6, 2, 32, 4, 6, 8, 10, 10, 2, 24, 4, 16, 4, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_471923899 {n : ℕ} (hlo : 471923899 ≤ n) (hhi : n ≤ 472184442) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 472184442 [6, 18, 14, 4, 2, 4, 2, 16, 4, 26, 0, 26, 20, 52, 24, 4, 2, 10, 46, 6, 4, 32, 42, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_472184443 {n : ℕ} (hlo : 472184443 ≤ n) (hhi : n ≤ 472445130) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 472445130 [24, 2, 24, 10, 2, 16, 8, 6, 14, 8, 6, 2, 16, 12, 10, 0, 0, 26, 30, 10, 4, 14, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_472445131 {n : ℕ} (hlo : 472445131 ≤ n) (hhi : n ≤ 472705812) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 472705812 [20, 6, 0, 0, 30, 4, 8, 18, 20, 14, 6, 2, 50, 46, 2, 60, 30, 28, 8, 4, 0, 26, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_472705813 {n : ℕ} (hlo : 472705813 ≤ n) (hhi : n ≤ 472966569) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 472966569 [8, 10, 8, 18, 40, 2, 4, 6, 32, 26, 8, 16, 24, 14, 38, 50, 12, 4, 4, 26, 18, 2, 18, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_472966570 {n : ℕ} (hlo : 472966570 ≤ n) (hhi : n ≤ 473227367) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 473227367 [20, 10, 0, 18, 18, 26, 28, 2, 48, 4, 44, 12, 10, 18, 14, 20, 30, 4, 2, 6, 4, 8, 94, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_473227368 {n : ℕ} (hlo : 473227368 ≤ n) (hhi : n ≤ 473488254) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 473488254 [36, 42, 16, 0, 2, 12, 10, 0, 16, 2, 14, 20, 8, 30, 44, 52, 34, 22, 10, 22, 20, 6, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_473488255 {n : ℕ} (hlo : 473488255 ≤ n) (hhi : n ≤ 473749277) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 473749277 [2, 10, 20, 4, 0, 44, 0, 6, 24, 34, 8, 56, 6, 2, 2, 8, 16, 16, 4, 18, 4, 8, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_473749278 {n : ℕ} (hlo : 473749278 ≤ n) (hhi : n ≤ 474010322) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 474010322 [4, 8, 72, 6, 36, 16, 0, 2, 24, 14, 16, 6, 4, 6, 28, 42, 0, 2, 30, 14, 18, 34, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_474010323 {n : ℕ} (hlo : 474010323 ≤ n) (hhi : n ≤ 474271433) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 474271433 [6, 22, 8, 18, 36, 6, 6, 12, 8, 32, 0, 20, 2, 16, 12, 16, 10, 8, 4, 58, 30, 8, 42, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_474271434 {n : ℕ} (hlo : 474271434 ≤ n) (hhi : n ≤ 474532568) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 474532568 [16, 32, 18, 10, 0, 2, 0, 22, 26, 56, 92, 14, 10, 0, 20, 46, 2, 24, 14, 18, 4, 8, 48, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_474532569 {n : ℕ} (hlo : 474532569 ≤ n) (hhi : n ≤ 474793805) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 474793805 [10, 0, 12, 6, 2, 16, 24, 56, 2, 14, 18, 52, 18, 50, 4, 2, 40, 14, 0, 22, 2, 12, 10, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_474793806 {n : ℕ} (hlo : 474793806 ≤ n) (hhi : n ≤ 475055195) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 475055195 [10, 0, 14, 24, 4, 12, 0, 18, 4, 8, 0, 50, 2, 14, 10, 14, 46, 2, 0, 10, 14, 4, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_475055196 {n : ℕ} (hlo : 475055196 ≤ n) (hhi : n ≤ 475316636) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 475316636 [30, 12, 12, 48, 10, 42, 12, 12, 2, 8, 10, 0, 2, 4, 0, 44, 22, 10, 4, 10, 12, 16, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_475316637 {n : ℕ} (hlo : 475316637 ≤ n) (hhi : n ≤ 475578116) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 475578116 [34, 6, 12, 2, 18, 4, 0, 36, 2, 8, 14, 2, 22, 24, 50, 4, 10, 44, 12, 28, 34, 4, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_475578117 {n : ℕ} (hlo : 475578117 ≤ n) (hhi : n ≤ 475687122) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 475687122 [10, 12, 14, 0, 0, 0, 4, 42, 4, 8] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro n hlo hhi
  by_cases h466987437 : n ≤ 467246570
  · exact covered_466987437 (by omega) h466987437
  by_cases h467246571 : n ≤ 467505858
  · exact covered_467246571 (by omega) h467246571
  by_cases h467505859 : n ≤ 467765153
  · exact covered_467505859 (by omega) h467505859
  by_cases h467765154 : n ≤ 468024506
  · exact covered_467765154 (by omega) h467765154
  by_cases h468024507 : n ≤ 468283934
  · exact covered_468024507 (by omega) h468024507
  by_cases h468283935 : n ≤ 468543485
  · exact covered_468283935 (by omega) h468283935
  by_cases h468543486 : n ≤ 468803096
  · exact covered_468543486 (by omega) h468543486
  by_cases h468803097 : n ≤ 469062765
  · exact covered_468803097 (by omega) h468803097
  by_cases h469062766 : n ≤ 469322481
  · exact covered_469062766 (by omega) h469062766
  by_cases h469322482 : n ≤ 469582292
  · exact covered_469322482 (by omega) h469322482
  by_cases h469582293 : n ≤ 469842170
  · exact covered_469582293 (by omega) h469582293
  by_cases h469842171 : n ≤ 470102147
  · exact covered_469842171 (by omega) h469842171
  by_cases h470102148 : n ≤ 470362154
  · exact covered_470102148 (by omega) h470102148
  by_cases h470362155 : n ≤ 470622249
  · exact covered_470362155 (by omega) h470362155
  by_cases h470622250 : n ≤ 470882432
  · exact covered_470622250 (by omega) h470622250
  by_cases h470882433 : n ≤ 471142709
  · exact covered_470882433 (by omega) h470882433
  by_cases h471142710 : n ≤ 471402932
  · exact covered_471142710 (by omega) h471142710
  by_cases h471402933 : n ≤ 471663371
  · exact covered_471402933 (by omega) h471402933
  by_cases h471663372 : n ≤ 471923898
  · exact covered_471663372 (by omega) h471663372
  by_cases h471923899 : n ≤ 472184442
  · exact covered_471923899 (by omega) h471923899
  by_cases h472184443 : n ≤ 472445130
  · exact covered_472184443 (by omega) h472184443
  by_cases h472445131 : n ≤ 472705812
  · exact covered_472445131 (by omega) h472445131
  by_cases h472705813 : n ≤ 472966569
  · exact covered_472705813 (by omega) h472705813
  by_cases h472966570 : n ≤ 473227367
  · exact covered_472966570 (by omega) h472966570
  by_cases h473227368 : n ≤ 473488254
  · exact covered_473227368 (by omega) h473227368
  by_cases h473488255 : n ≤ 473749277
  · exact covered_473488255 (by omega) h473488255
  by_cases h473749278 : n ≤ 474010322
  · exact covered_473749278 (by omega) h473749278
  by_cases h474010323 : n ≤ 474271433
  · exact covered_474010323 (by omega) h474010323
  by_cases h474271434 : n ≤ 474532568
  · exact covered_474271434 (by omega) h474271434
  by_cases h474532569 : n ≤ 474793805
  · exact covered_474532569 (by omega) h474532569
  by_cases h474793806 : n ≤ 475055195
  · exact covered_474793806 (by omega) h474793806
  by_cases h475055196 : n ≤ 475316636
  · exact covered_475055196 (by omega) h475055196
  by_cases h475316637 : n ≤ 475578116
  · exact covered_475316637 (by omega) h475316637
  exact covered_475578117 (by omega) hhi
