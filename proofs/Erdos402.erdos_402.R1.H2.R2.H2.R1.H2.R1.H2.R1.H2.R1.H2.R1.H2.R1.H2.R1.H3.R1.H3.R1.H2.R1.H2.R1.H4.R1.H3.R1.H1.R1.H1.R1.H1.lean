import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-!
# Prime windows from 596,017,933 through 605,829,268
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_596017933 {n : ℕ} (hlo : 596017933 ≤ n) (hhi : n ≤ 596310738) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 596310738 [8, 18, 18, 4, 2, 6, 2, 10, 32, 18, 18, 10, 14, 0, 46, 2, 22, 54, 0, 0, 16, 80, 18, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_596310739 {n : ℕ} (hlo : 596310739 ≤ n) (hhi : n ≤ 596603502) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 596603502 [50, 46, 104, 34, 8, 6, 26, 14, 32, 20, 84, 4, 46, 32, 10, 18, 14, 6, 30, 4, 6, 24, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_596603503 {n : ℕ} (hlo : 596603503 ≤ n) (hhi : n ≤ 596896475) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 596896475 [54, 18, 34, 12, 26, 10, 26, 12, 2, 2, 0, 20, 36, 16, 14, 4, 46, 0, 24, 4, 0, 2, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_596896476 {n : ℕ} (hlo : 596896476 ≤ n) (hhi : n ≤ 597189504) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 597189504 [24, 40, 10, 8, 12, 14, 2, 14, 28, 20, 52, 20, 16, 0, 4, 8, 4, 46, 6, 0, 0, 30, 14, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_597189505 {n : ℕ} (hlo : 597189505 ≤ n) (hhi : n ≤ 597482657) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 597482657 [8, 18, 8, 2, 12, 2, 8, 20, 28, 12, 10, 0, 2, 6, 4, 52, 2, 6, 0, 40, 48, 0, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_597482658 {n : ℕ} (hlo : 597482658 ≤ n) (hhi : n ≤ 597775728) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 597775728 [4, 2, 20, 36, 2, 16, 6, 26, 56, 2, 94, 22, 4, 10, 48, 16, 8, 60, 28, 92, 0, 0, 10, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_597775729 {n : ℕ} (hlo : 597775729 ≤ n) (hhi : n ≤ 598068962) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 598068962 [18, 6, 16, 14, 0, 2, 2, 28, 14, 12, 18, 2, 22, 34, 22, 18, 2, 136, 18, 0, 2, 12, 18, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_598068963 {n : ℕ} (hlo : 598068963 ≤ n) (hhi : n ≤ 598362272) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 598362272 [6, 4, 8, 8, 16, 20, 60, 16, 0, 16, 20, 0, 38, 22, 4, 40, 0, 28, 0, 64, 18, 12, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_598362273 {n : ℕ} (hlo : 598362273 ≤ n) (hhi : n ≤ 598655684) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 598655684 [4, 36, 4, 54, 32, 2, 32, 14, 14, 8, 24, 10, 20, 6, 10, 4, 10, 34, 4, 0, 2, 12, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_598655685 {n : ℕ} (hlo : 598655685 ≤ n) (hhi : n ≤ 598949142) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 598949142 [22, 14, 14, 18, 16, 14, 0, 32, 10, 6, 6, 22, 52, 26, 22, 28, 0, 22, 6, 10, 14, 22, 18, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_598949143 {n : ℕ} (hlo : 598949143 ≤ n) (hhi : n ≤ 599242599) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 599242599 [2, 6, 14, 20, 68, 84, 28, 2, 38, 24, 40, 34, 12, 28, 16, 26, 30, 20, 8, 18, 10, 12, 0, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_599242600 {n : ℕ} (hlo : 599242600 ≤ n) (hhi : n ≤ 599536247) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 599536247 [36, 24, 10, 20, 36, 4, 12, 8, 10, 12, 10, 0, 2, 30, 2, 22, 4, 12, 0, 12, 0, 22, 26, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_599536248 {n : ℕ} (hlo : 599536248 ≤ n) (hhi : n ≤ 599829911) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 599829911 [6, 4, 20, 8, 26, 16, 0, 92, 26, 4, 4, 8, 18, 16, 4, 26, 28, 36, 12, 28, 2, 6, 4, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_599829912 {n : ℕ} (hlo : 599829912 ≤ n) (hhi : n ≤ 600123699) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 600123699 [22, 0, 16, 8, 32, 26, 2, 0, 28, 50, 26, 6, 2, 6, 26, 6, 2, 0, 4, 2, 22, 30, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_600123700 {n : ℕ} (hlo : 600123700 ≤ n) (hhi : n ≤ 600417476) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 600417476 [2, 34, 34, 18, 22, 0, 80, 10, 20, 0, 6, 38, 36, 14, 4, 10, 22, 4, 2, 28, 72, 0, 8, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_600417477 {n : ℕ} (hlo : 600417477 ≤ n) (hhi : n ≤ 600711363) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 600711363 [22, 24, 4, 30, 26, 4, 20, 14, 8, 6, 16, 6, 26, 10, 58, 28, 16, 48, 12, 4, 18, 6, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_600711364 {n : ℕ} (hlo : 600711364 ≤ n) (hhi : n ≤ 601005347) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 601005347 [0, 0, 46, 8, 12, 38, 14, 8, 16, 30, 4, 42, 28, 2, 4, 6, 14, 0, 6, 42, 4, 12, 8, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_601005348 {n : ℕ} (hlo : 601005348 ≤ n) (hhi : n ≤ 601299387) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 601299387 [16, 2, 2, 18, 16, 36, 38, 4, 12, 8, 12, 14, 16, 12, 40, 16, 2, 24, 6, 54, 22, 2, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_601299388 {n : ℕ} (hlo : 601299388 ≤ n) (hhi : n ≤ 601593494) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 601593494 [2, 12, 6, 4, 6, 22, 32, 44, 0, 8, 0, 14, 0, 74, 24, 8, 54, 26, 0, 0, 24, 12, 32, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_601593495 {n : ℕ} (hlo : 601593495 ≤ n) (hhi : n ≤ 601887666) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 601887666 [6, 24, 6, 34, 18, 20, 38, 14, 8, 8, 34, 22, 4, 22, 22, 6, 4, 16, 28, 6, 12, 30, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_601887667 {n : ℕ} (hlo : 601887667 ≤ n) (hhi : n ≤ 602181908) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 602181908 [14, 16, 2, 26, 56, 8, 16, 2, 2, 6, 4, 22, 34, 42, 34, 2, 16, 6, 0, 22, 20, 36, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_602181909 {n : ℕ} (hlo : 602181909 ≤ n) (hhi : n ≤ 602476286) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 602476286 [40, 8, 24, 32, 2, 2, 10, 0, 2, 56, 22, 12, 4, 16, 2, 4, 16, 0, 0, 22, 6, 2, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_602476287 {n : ℕ} (hlo : 602476287 ≤ n) (hhi : n ≤ 602770637) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 602770637 [10, 12, 32, 22, 14, 8, 0, 20, 50, 4, 2, 10, 42, 34, 82, 32, 16, 24, 0, 0, 6, 24, 18, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_602770638 {n : ℕ} (hlo : 602770638 ≤ n) (hhi : n ≤ 603065135) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 603065135 [18, 10, 26, 8, 8, 4, 12, 2, 4, 20, 40, 10, 16, 8, 0, 22, 14, 64, 18, 8, 10, 0, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_603065136 {n : ℕ} (hlo : 603065136 ≤ n) (hhi : n ≤ 603359657) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 603359657 [4, 38, 14, 32, 12, 32, 34, 2, 8, 12, 52, 6, 16, 34, 26, 6, 2, 4, 2, 4, 20, 24, 34, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_603359658 {n : ℕ} (hlo : 603359658 ≤ n) (hhi : n ≤ 603654308) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 603654308 [6, 4, 14, 20, 4, 12, 26, 2, 2, 34, 28, 28, 10, 22, 14, 12, 4, 8, 24, 0, 8, 36, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_603654309 {n : ℕ} (hlo : 603654309 ≤ n) (hhi : n ≤ 603948972) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 603948972 [24, 24, 30, 34, 2, 2, 18, 34, 6, 50, 30, 14, 70, 0, 16, 2, 4, 18, 0, 18, 34, 2, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_603948973 {n : ℕ} (hlo : 603948973 ≤ n) (hhi : n ≤ 604243736) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 604243736 [18, 6, 2, 2, 14, 34, 18, 2, 4, 2, 2, 34, 16, 52, 10, 60, 38, 10, 32, 10, 6, 0, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_604243737 {n : ℕ} (hlo : 604243737 ≤ n) (hhi : n ≤ 604538538) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 604538538 [12, 16, 8, 44, 10, 12, 44, 2, 34, 8, 16, 16, 4, 16, 4, 4, 26, 16, 30, 30, 18, 36, 26, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_604538539 {n : ℕ} (hlo : 604538539 ≤ n) (hhi : n ≤ 604833402) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 604833402 [60, 6, 2, 4, 80, 72, 8, 4, 8, 8, 8, 6, 2, 42, 8, 0, 22, 4, 48, 0, 28, 18, 12, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_604833403 {n : ℕ} (hlo : 604833403 ≤ n) (hhi : n ≤ 605128404) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 605128404 [14, 18, 30, 2, 4, 38, 6, 4, 2, 36, 4, 12, 2, 0, 28, 4, 22, 2, 0, 0, 12, 42, 26, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_605128405 {n : ℕ} (hlo : 605128405 ≤ n) (hhi : n ≤ 605423472) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 605423472 [2, 30, 20, 2, 20, 2, 26, 12, 2, 10, 22, 4, 14, 16, 30, 16, 16, 14, 2, 28, 50, 0, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_605423473 {n : ℕ} (hlo : 605423473 ≤ n) (hhi : n ≤ 605718575) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 605718575 [2, 12, 6, 40, 14, 0, 4, 12, 8, 34, 20, 0, 16, 8, 52, 4, 36, 8, 12, 0, 14, 18, 42, 66] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_605718576 {n : ℕ} (hlo : 605718576 ≤ n) (hhi : n ≤ 605829268) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 605829268 [30, 4, 20, 34, 0, 22, 12, 8, 8] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h596017933 : n ≤ 596310738
  · exact covered_596017933 (by omega) h596017933
  by_cases h596310739 : n ≤ 596603502
  · exact covered_596310739 (by omega) h596310739
  by_cases h596603503 : n ≤ 596896475
  · exact covered_596603503 (by omega) h596603503
  by_cases h596896476 : n ≤ 597189504
  · exact covered_596896476 (by omega) h596896476
  by_cases h597189505 : n ≤ 597482657
  · exact covered_597189505 (by omega) h597189505
  by_cases h597482658 : n ≤ 597775728
  · exact covered_597482658 (by omega) h597482658
  by_cases h597775729 : n ≤ 598068962
  · exact covered_597775729 (by omega) h597775729
  by_cases h598068963 : n ≤ 598362272
  · exact covered_598068963 (by omega) h598068963
  by_cases h598362273 : n ≤ 598655684
  · exact covered_598362273 (by omega) h598362273
  by_cases h598655685 : n ≤ 598949142
  · exact covered_598655685 (by omega) h598655685
  by_cases h598949143 : n ≤ 599242599
  · exact covered_598949143 (by omega) h598949143
  by_cases h599242600 : n ≤ 599536247
  · exact covered_599242600 (by omega) h599242600
  by_cases h599536248 : n ≤ 599829911
  · exact covered_599536248 (by omega) h599536248
  by_cases h599829912 : n ≤ 600123699
  · exact covered_599829912 (by omega) h599829912
  by_cases h600123700 : n ≤ 600417476
  · exact covered_600123700 (by omega) h600123700
  by_cases h600417477 : n ≤ 600711363
  · exact covered_600417477 (by omega) h600417477
  by_cases h600711364 : n ≤ 601005347
  · exact covered_600711364 (by omega) h600711364
  by_cases h601005348 : n ≤ 601299387
  · exact covered_601005348 (by omega) h601005348
  by_cases h601299388 : n ≤ 601593494
  · exact covered_601299388 (by omega) h601299388
  by_cases h601593495 : n ≤ 601887666
  · exact covered_601593495 (by omega) h601593495
  by_cases h601887667 : n ≤ 602181908
  · exact covered_601887667 (by omega) h601887667
  by_cases h602181909 : n ≤ 602476286
  · exact covered_602181909 (by omega) h602181909
  by_cases h602476287 : n ≤ 602770637
  · exact covered_602476287 (by omega) h602476287
  by_cases h602770638 : n ≤ 603065135
  · exact covered_602770638 (by omega) h602770638
  by_cases h603065136 : n ≤ 603359657
  · exact covered_603065136 (by omega) h603065136
  by_cases h603359658 : n ≤ 603654308
  · exact covered_603359658 (by omega) h603359658
  by_cases h603654309 : n ≤ 603948972
  · exact covered_603654309 (by omega) h603654309
  by_cases h603948973 : n ≤ 604243736
  · exact covered_603948973 (by omega) h603948973
  by_cases h604243737 : n ≤ 604538538
  · exact covered_604243737 (by omega) h604243737
  by_cases h604538539 : n ≤ 604833402
  · exact covered_604538539 (by omega) h604538539
  by_cases h604833403 : n ≤ 605128404
  · exact covered_604833403 (by omega) h604833403
  by_cases h605128405 : n ≤ 605423472
  · exact covered_605128405 (by omega) h605128405
  by_cases h605423473 : n ≤ 605718575
  · exact covered_605423473 (by omega) h605423473
  exact covered_605718576 (by omega) hhi
