import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
# Prime windows from 576,611,809 through 586,274,702
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_576611809 {n : ℕ} (hlo : 576611809 ≤ n) (hhi : n ≤ 576899818) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 576899818 [8, 2, 6, 14, 10, 2, 16, 10, 30, 68, 4, 34, 24, 24, 6, 4, 48, 2, 4, 12, 30, 16, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_576899819 {n : ℕ} (hlo : 576899819 ≤ n) (hhi : n ≤ 577187851) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 577187851 [26, 8, 62, 44, 8, 12, 10, 2, 0, 32, 4, 22, 6, 10, 8, 10, 8, 10, 24, 12, 86, 20, 30, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_577187852 {n : ℕ} (hlo : 577187852 ≤ n) (hhi : n ≤ 577476037) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 577476037 [4, 12, 2, 2, 8, 28, 6, 38, 0, 4, 4, 28, 2, 24, 6, 54, 2, 16, 8, 30, 0, 6, 8, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_577476038 {n : ℕ} (hlo : 577476038 ≤ n) (hhi : n ≤ 577764283) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 577764283 [8, 10, 8, 6, 34, 20, 16, 0, 14, 4, 16, 24, 44, 18, 24, 6, 6, 0, 12, 20, 4, 4, 0, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_577764284 {n : ℕ} (hlo : 577764284 ≤ n) (hhi : n ≤ 578052631) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 578052631 [20, 28, 6, 4, 8, 2, 0, 2, 16, 6, 28, 16, 2, 0, 6, 60, 6, 2, 16, 18, 8, 6, 22, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_578052632 {n : ℕ} (hlo : 578052632 ≤ n) (hhi : n ≤ 578340963) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 578340963 [4, 12, 4, 8, 38, 2, 10, 36, 2, 12, 8, 16, 6, 0, 22, 8, 52, 54, 38, 10, 32, 66, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_578340964 {n : ℕ} (hlo : 578340964 ≤ n) (hhi : n ≤ 578629443) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 578629443 [0, 8, 2, 4, 2, 2, 0, 22, 4, 10, 2, 6, 20, 2, 4, 18, 62, 58, 0, 14, 4, 38, 28, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_578629444 {n : ℕ} (hlo : 578629444 ≤ n) (hhi : n ≤ 578918011) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 578918011 [0, 2, 16, 6, 4, 10, 2, 12, 8, 4, 22, 4, 4, 2, 40, 8, 0, 4, 24, 2, 28, 16, 12, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_578918012 {n : ℕ} (hlo : 578918012 ≤ n) (hhi : n ≤ 579206595) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 579206595 [2, 74, 4, 6, 8, 18, 20, 28, 4, 18, 2, 22, 58, 14, 64, 8, 6, 0, 6, 4, 8, 6, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_579206596 {n : ℕ} (hlo : 579206596 ≤ n) (hhi : n ≤ 579495286) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 579495286 [2, 8, 18, 10, 14, 2, 10, 22, 10, 10, 0, 4, 10, 16, 38, 6, 4, 32, 0, 12, 4, 4, 50, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_579495287 {n : ℕ} (hlo : 579495287 ≤ n) (hhi : n ≤ 579783988) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 579783988 [2, 4, 8, 14, 50, 10, 16, 10, 38, 28, 12, 26, 46, 2, 6, 0, 24, 10, 8, 48, 46, 32, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_579783989 {n : ℕ} (hlo : 579783989 ≤ n) (hhi : n ≤ 580072752) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 580072752 [26, 14, 8, 20, 2, 58, 6, 16, 28, 16, 4, 2, 10, 8, 16, 20, 36, 4, 30, 44, 40, 2, 10, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_580072753 {n : ℕ} (hlo : 580072753 ≤ n) (hhi : n ≤ 580361566) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 580361566 [18, 14, 82, 56, 6, 48, 14, 16, 16, 16, 24, 52, 2, 30, 8, 12, 10, 0, 36, 26, 4, 8, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_580361567 {n : ℕ} (hlo : 580361567 ≤ n) (hhi : n ≤ 580650454) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 580650454 [2, 46, 38, 24, 64, 8, 28, 0, 8, 16, 22, 0, 50, 30, 2, 12, 18, 4, 18, 36, 8, 18, 44, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_580650455 {n : ℕ} (hlo : 580650455 ≤ n) (hhi : n ≤ 580939380) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 580939380 [68, 2, 58, 8, 18, 10, 106, 24, 14, 30, 20, 10, 12, 4, 14, 10, 20, 54, 4, 12, 30, 26, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_580939381 {n : ℕ} (hlo : 580939381 ≤ n) (hhi : n ≤ 581228433) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 581228433 [18, 4, 78, 2, 22, 10, 26, 48, 16, 4, 2, 10, 22, 2, 4, 8, 18, 28, 80, 0, 4, 14, 16, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_581228434 {n : ℕ} (hlo : 581228434 ≤ n) (hhi : n ≤ 581517529) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 581517529 [8, 18, 22, 0, 46, 4, 22, 14, 30, 46, 28, 32, 16, 0, 12, 60, 20, 16, 0, 0, 38, 8, 66, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_581517530 {n : ℕ} (hlo : 581517530 ≤ n) (hhi : n ≤ 581806771) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 581806771 [20, 26, 4, 0, 2, 16, 0, 46, 22, 16, 16, 2, 4, 14, 40, 0, 18, 2, 12, 16, 0, 82, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_581806772 {n : ℕ} (hlo : 581806772 ≤ n) (hhi : n ≤ 582096109) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 582096109 [32, 20, 4, 6, 20, 0, 10, 2, 12, 14, 36, 4, 26, 0, 6, 6, 0, 32, 18, 18, 18, 8, 24, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_582096110 {n : ℕ} (hlo : 582096110 ≤ n) (hhi : n ≤ 582385492) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 582385492 [16, 0, 2, 2, 2, 6, 26, 4, 0, 10, 44, 106, 10, 24, 2, 0, 12, 42, 6, 10, 0, 8, 34, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_582385493 {n : ℕ} (hlo : 582385493 ≤ n) (hhi : n ≤ 582674908) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 582674908 [44, 32, 8, 2, 16, 4, 8, 12, 2, 16, 12, 40, 4, 28, 14, 12, 16, 36, 50, 6, 40, 4, 36, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_582674909 {n : ℕ} (hlo : 582674909 ≤ n) (hhi : n ≤ 582964339) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 582964339 [28, 32, 0, 58, 2, 26, 34, 6, 46, 52, 44, 4, 22, 66, 20, 4, 2, 4, 6, 14, 16, 26, 22, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_582964340 {n : ℕ} (hlo : 582964340 ≤ n) (hhi : n ≤ 583253940) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 583253940 [10, 18, 22, 30, 14, 0, 16, 20, 16, 0, 58, 4, 2, 20, 18, 12, 6, 12, 28, 12, 0, 28, 26, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_583253941 {n : ℕ} (hlo : 583253941 ≤ n) (hhi : n ≤ 583543575) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 583543575 [90, 4, 14, 60, 4, 10, 32, 10, 4, 0, 22, 4, 26, 66, 6, 8, 6, 24, 16, 6, 8, 8, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_583543576 {n : ℕ} (hlo : 583543576 ≤ n) (hhi : n ≤ 583833312) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 583833312 [0, 2, 8, 22, 18, 0, 2, 54, 4, 44, 6, 14, 6, 16, 12, 20, 4, 32, 18, 22, 24, 44, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_583833313 {n : ℕ} (hlo : 583833313 ≤ n) (hhi : n ≤ 584123080) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 584123080 [12, 4, 20, 30, 28, 10, 70, 26, 4, 30, 32, 4, 12, 28, 12, 2, 24, 18, 10, 2, 6, 32, 26, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_584123081 {n : ℕ} (hlo : 584123081 ≤ n) (hhi : n ≤ 584412951) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 584412951 [52, 6, 2, 2, 28, 2, 22, 12, 2, 0, 14, 4, 0, 22, 26, 12, 40, 48, 24, 0, 20, 38, 6, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_584412952 {n : ℕ} (hlo : 584412952 ≤ n) (hhi : n ≤ 584702904) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 584702904 [26, 2, 44, 26, 0, 4, 4, 4, 42, 4, 20, 4, 0, 12, 12, 10, 0, 20, 16, 38, 4, 52, 0, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_584702905 {n : ℕ} (hlo : 584702905 ≤ n) (hhi : n ≤ 584992918) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 584992918 [6, 44, 16, 6, 4, 8, 4, 4, 0, 56, 16, 0, 22, 28, 0, 30, 68, 6, 10, 30, 2, 12, 2, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_584992919 {n : ℕ} (hlo : 584992919 ≤ n) (hhi : n ≤ 585282973) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 585282973 [26, 38, 26, 10, 0, 6, 64, 46, 16, 4, 56, 4, 34, 2, 42, 18, 12, 6, 0, 6, 16, 10, 2, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_585282974 {n : ℕ} (hlo : 585282974 ≤ n) (hhi : n ≤ 585573210) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 585573210 [16, 2, 6, 2, 4, 2, 12, 28, 2, 6, 10, 16, 8, 6, 18, 6, 12, 8, 4, 0, 18, 22, 8, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_585573211 {n : ℕ} (hlo : 585573211 ≤ n) (hhi : n ≤ 585863377) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 585863377 [0, 22, 2, 24, 32, 24, 28, 2, 16, 0, 34, 10, 2, 54, 12, 14, 10, 32, 34, 54, 96, 10, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_585863378 {n : ℕ} (hlo : 585863378 ≤ n) (hhi : n ≤ 586153699) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 586153699 [22, 32, 20, 2, 12, 6, 8, 72, 38, 48, 26, 10, 4, 2, 0, 18, 0, 4, 8, 4, 6, 22, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_586153700 {n : ℕ} (hlo : 586153700 ≤ n) (hhi : n ≤ 586274702) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 586274702 [20, 20, 2, 32, 2, 6, 14, 0, 14, 16] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro n hlo hhi
  by_cases h576611809 : n ≤ 576899818
  · exact covered_576611809 (by omega) h576611809
  by_cases h576899819 : n ≤ 577187851
  · exact covered_576899819 (by omega) h576899819
  by_cases h577187852 : n ≤ 577476037
  · exact covered_577187852 (by omega) h577187852
  by_cases h577476038 : n ≤ 577764283
  · exact covered_577476038 (by omega) h577476038
  by_cases h577764284 : n ≤ 578052631
  · exact covered_577764284 (by omega) h577764284
  by_cases h578052632 : n ≤ 578340963
  · exact covered_578052632 (by omega) h578052632
  by_cases h578340964 : n ≤ 578629443
  · exact covered_578340964 (by omega) h578340964
  by_cases h578629444 : n ≤ 578918011
  · exact covered_578629444 (by omega) h578629444
  by_cases h578918012 : n ≤ 579206595
  · exact covered_578918012 (by omega) h578918012
  by_cases h579206596 : n ≤ 579495286
  · exact covered_579206596 (by omega) h579206596
  by_cases h579495287 : n ≤ 579783988
  · exact covered_579495287 (by omega) h579495287
  by_cases h579783989 : n ≤ 580072752
  · exact covered_579783989 (by omega) h579783989
  by_cases h580072753 : n ≤ 580361566
  · exact covered_580072753 (by omega) h580072753
  by_cases h580361567 : n ≤ 580650454
  · exact covered_580361567 (by omega) h580361567
  by_cases h580650455 : n ≤ 580939380
  · exact covered_580650455 (by omega) h580650455
  by_cases h580939381 : n ≤ 581228433
  · exact covered_580939381 (by omega) h580939381
  by_cases h581228434 : n ≤ 581517529
  · exact covered_581228434 (by omega) h581228434
  by_cases h581517530 : n ≤ 581806771
  · exact covered_581517530 (by omega) h581517530
  by_cases h581806772 : n ≤ 582096109
  · exact covered_581806772 (by omega) h581806772
  by_cases h582096110 : n ≤ 582385492
  · exact covered_582096110 (by omega) h582096110
  by_cases h582385493 : n ≤ 582674908
  · exact covered_582385493 (by omega) h582385493
  by_cases h582674909 : n ≤ 582964339
  · exact covered_582674909 (by omega) h582674909
  by_cases h582964340 : n ≤ 583253940
  · exact covered_582964340 (by omega) h582964340
  by_cases h583253941 : n ≤ 583543575
  · exact covered_583253941 (by omega) h583253941
  by_cases h583543576 : n ≤ 583833312
  · exact covered_583543576 (by omega) h583543576
  by_cases h583833313 : n ≤ 584123080
  · exact covered_583833313 (by omega) h583833313
  by_cases h584123081 : n ≤ 584412951
  · exact covered_584123081 (by omega) h584123081
  by_cases h584412952 : n ≤ 584702904
  · exact covered_584412952 (by omega) h584412952
  by_cases h584702905 : n ≤ 584992918
  · exact covered_584702905 (by omega) h584702905
  by_cases h584992919 : n ≤ 585282973
  · exact covered_584992919 (by omega) h584992919
  by_cases h585282974 : n ≤ 585573210
  · exact covered_585282974 (by omega) h585282974
  by_cases h585573211 : n ≤ 585863377
  · exact covered_585573211 (by omega) h585573211
  by_cases h585863378 : n ≤ 586153699
  · exact covered_585863378 (by omega) h585863378
  exact covered_586153700 (by omega) hhi
