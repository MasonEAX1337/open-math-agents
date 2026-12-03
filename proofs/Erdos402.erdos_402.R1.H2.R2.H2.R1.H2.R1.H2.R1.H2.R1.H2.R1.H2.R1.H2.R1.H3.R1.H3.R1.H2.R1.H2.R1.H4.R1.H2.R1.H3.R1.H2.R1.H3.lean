import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
# Prime windows from 529,536,290 through 538,798,148
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_529536290 {n : ℕ} (hlo : 529536290 ≤ n) (hhi : n ≤ 529812289) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 529812289 [2, 0, 8, 40, 18, 2, 10, 0, 20, 14, 12, 0, 6, 78, 4, 2, 64, 10, 8, 8, 14, 32, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_529812290 {n : ℕ} (hlo : 529812290 ≤ n) (hhi : n ≤ 530088288) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 530088288 [40, 20, 36, 10, 22, 14, 30, 26, 48, 16, 14, 30, 10, 0, 36, 12, 48, 20, 44, 20, 4, 12, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_530088289 {n : ℕ} (hlo : 530088289 ≤ n) (hhi : n ≤ 530364393) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 530364393 [30, 42, 28, 2, 0, 8, 84, 22, 22, 12, 54, 18, 22, 2, 16, 12, 2, 0, 4, 26, 0, 2, 22, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_530364394 {n : ℕ} (hlo : 530364394 ≤ n) (hhi : n ≤ 530640663) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 530640663 [18, 0, 4, 28, 4, 22, 32, 4, 30, 6, 0, 6, 12, 4, 6, 2, 4, 20, 26, 2, 8, 16, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_530640664 {n : ℕ} (hlo : 530640664 ≤ n) (hhi : n ≤ 530916897) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 530916897 [14, 32, 58, 0, 38, 24, 10, 8, 4, 56, 36, 22, 2, 16, 20, 30, 22, 14, 2, 8, 2, 56, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_530916898 {n : ℕ} (hlo : 530916898 ≤ n) (hhi : n ≤ 531193258) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 531193258 [6, 0, 4, 14, 24, 10, 8, 10, 24, 6, 12, 34, 2, 22, 0, 24, 68, 2, 2, 0, 58, 6, 38, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_531193259 {n : ℕ} (hlo : 531193259 ≤ n) (hhi : n ≤ 531469672) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 531469672 [20, 36, 2, 60, 10, 2, 10, 0, 28, 30, 36, 12, 6, 6, 34, 6, 14, 12, 44, 4, 24, 8, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_531469673 {n : ℕ} (hlo : 531469673 ≤ n) (hhi : n ≤ 531746110) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 531746110 [2, 36, 10, 76, 16, 4, 10, 4, 4, 16, 18, 92, 28, 18, 8, 10, 26, 50, 2, 8, 12, 34, 6, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_531746111 {n : ℕ} (hlo : 531746111 ≤ n) (hhi : n ≤ 532022686) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 532022686 [2, 12, 38, 22, 4, 4, 10, 30, 4, 28, 8, 28, 2, 22, 6, 6, 42, 4, 6, 10, 8, 2, 84, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_532022687 {n : ℕ} (hlo : 532022687 ≤ n) (hhi : n ≤ 532299346) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 532299346 [4, 4, 2, 4, 0, 26, 22, 36, 50, 8, 28, 14, 10, 6, 6, 26, 4, 28, 0, 26, 8, 28, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_532299347 {n : ℕ} (hlo : 532299347 ≤ n) (hhi : n ≤ 532576033) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 532576033 [34, 20, 34, 10, 28, 6, 8, 10, 72, 10, 2, 0, 42, 0, 16, 2, 22, 28, 24, 16, 24, 26, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_532576034 {n : ℕ} (hlo : 532576034 ≤ n) (hhi : n ≤ 532852846) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 532852846 [4, 16, 56, 12, 22, 8, 30, 2, 4, 6, 0, 14, 10, 12, 24, 2, 0, 8, 0, 4, 6, 64, 32, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_532852847 {n : ℕ} (hlo : 532852847 ≤ n) (hhi : n ≤ 533129691) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 533129691 [4, 8, 4, 6, 34, 16, 26, 0, 32, 0, 0, 14, 18, 36, 10, 50, 18, 38, 18, 16, 54, 2, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_533129692 {n : ℕ} (hlo : 533129692 ≤ n) (hhi : n ≤ 533406643) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 533406643 [12, 30, 2, 24, 14, 22, 22, 10, 4, 24, 0, 24, 6, 8, 12, 24, 16, 20, 10, 18, 2, 8, 34, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_533406644 {n : ℕ} (hlo : 533406644 ≤ n) (hhi : n ≤ 533683620) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 533683620 [38, 48, 14, 18, 14, 52, 28, 12, 26, 0, 0, 2, 18, 0, 18, 24, 0, 8, 42, 8, 10, 12, 20, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_533683621 {n : ℕ} (hlo : 533683621 ≤ n) (hhi : n ≤ 533960745) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 533960745 [0, 16, 4, 12, 2, 0, 4, 2, 12, 18, 64, 0, 36, 6, 2, 0, 0, 24, 4, 8, 56, 8, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_533960746 {n : ℕ} (hlo : 533960746 ≤ n) (hhi : n ≤ 534237921) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 534237921 [2, 2, 10, 18, 2, 10, 18, 2, 40, 26, 24, 12, 10, 32, 22, 2, 22, 14, 16, 8, 8, 8, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_534237922 {n : ℕ} (hlo : 534237922 ≤ n) (hhi : n ≤ 534515121) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 534515121 [2, 10, 10, 2, 4, 12, 2, 60, 28, 16, 20, 36, 0, 12, 4, 0, 74, 24, 20, 16, 2, 0, 68, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_534515122 {n : ℕ} (hlo : 534515122 ≤ n) (hhi : n ≤ 534792349) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 534792349 [30, 4, 22, 12, 20, 22, 18, 2, 6, 54, 66, 12, 36, 18, 10, 32, 18, 44, 14, 2, 42, 10, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_534792350 {n : ℕ} (hlo : 534792350 ≤ n) (hhi : n ≤ 535069791) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 535069791 [26, 4, 4, 0, 4, 14, 6, 4, 28, 10, 12, 2, 36, 6, 10, 8, 6, 6, 2, 4, 6, 22, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_535069792 {n : ℕ} (hlo : 535069792 ≤ n) (hhi : n ≤ 535347235) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 535347235 [0, 60, 14, 0, 34, 2, 4, 16, 12, 36, 12, 0, 48, 4, 6, 0, 12, 62, 4, 2, 30, 4, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_535347236 {n : ℕ} (hlo : 535347236 ≤ n) (hhi : n ≤ 535624810) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 535624810 [4, 44, 0, 10, 16, 8, 40, 6, 26, 8, 10, 2, 4, 20, 12, 4, 0, 14, 4, 8, 6, 2, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_535624811 {n : ℕ} (hlo : 535624811 ≤ n) (hhi : n ≤ 535902411) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 535902411 [20, 0, 14, 12, 22, 20, 30, 14, 4, 2, 36, 12, 28, 48, 2, 10, 0, 10, 8, 0, 4, 36, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_535902412 {n : ℕ} (hlo : 535902412 ≤ n) (hhi : n ≤ 536179951) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 536179951 [6, 6, 152, 16, 10, 42, 14, 24, 10, 142, 18, 14, 10, 18, 0, 6, 0, 2, 14, 44, 16, 14, 0, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_536179952 {n : ℕ} (hlo : 536179952 ≤ n) (hhi : n ≤ 536457735) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 536457735 [2, 10, 36, 2, 4, 16, 12, 10, 16, 10, 12, 8, 0, 18, 0, 4, 38, 0, 20, 2, 4, 2, 30, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_536457736 {n : ℕ} (hlo : 536457736 ≤ n) (hhi : n ≤ 536735553) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 536735553 [0, 24, 8, 10, 4, 18, 20, 28, 0, 4, 6, 0, 14, 16, 24, 30, 2, 48, 4, 42, 4, 14, 8, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_536735554 {n : ℕ} (hlo : 536735554 ≤ n) (hhi : n ≤ 537013455) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 537013455 [18, 0, 16, 2, 12, 50, 6, 14, 22, 20, 18, 16, 14, 10, 30, 0, 18, 2, 2, 28, 8, 0, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_537013456 {n : ℕ} (hlo : 537013456 ≤ n) (hhi : n ≤ 537291388) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 537291388 [14, 2, 6, 8, 16, 24, 16, 16, 14, 14, 16, 20, 22, 42, 6, 18, 26, 6, 14, 10, 20, 0, 40, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_537291389 {n : ℕ} (hlo : 537291389 ≤ n) (hhi : n ≤ 537569439) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 537569439 [14, 16, 18, 2, 6, 38, 12, 16, 8, 8, 4, 2, 4, 38, 22, 14, 0, 20, 12, 20, 2, 2, 4, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_537569440 {n : ℕ} (hlo : 537569440 ≤ n) (hhi : n ≤ 537847539) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 537847539 [0, 24, 4, 2, 18, 14, 12, 10, 2, 44, 0, 22, 2, 10, 30, 0, 2, 8, 44, 68, 6, 2, 32, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_537847540 {n : ℕ} (hlo : 537847540 ≤ n) (hhi : n ≤ 538125600) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 538125600 [0, 30, 10, 4, 22, 10, 8, 16, 4, 36, 14, 4, 0, 36, 0, 56, 48, 62, 6, 56, 100, 18, 20, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_538125601 {n : ℕ} (hlo : 538125601 ≤ n) (hhi : n ≤ 538403841) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 538403841 [0, 30, 4, 10, 46, 10, 20, 12, 20, 0, 6, 48, 6, 0, 8, 16, 0, 16, 30, 4, 24, 28, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_538403842 {n : ℕ} (hlo : 538403842 ≤ n) (hhi : n ≤ 538682143) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 538682143 [20, 40, 2, 6, 8, 54, 20, 36, 22, 12, 6, 12, 24, 16, 18, 8, 12, 30, 10, 0, 2, 8, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_538682144 {n : ℕ} (hlo : 538682144 ≤ n) (hhi : n ≤ 538798148) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 538798148 [16, 2, 0, 38, 12, 10, 8, 6, 8, 14] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases h529536290 : n ≤ 529812289
  · exact covered_529536290 (by omega) h529536290
  by_cases h529812290 : n ≤ 530088288
  · exact covered_529812290 (by omega) h529812290
  by_cases h530088289 : n ≤ 530364393
  · exact covered_530088289 (by omega) h530088289
  by_cases h530364394 : n ≤ 530640663
  · exact covered_530364394 (by omega) h530364394
  by_cases h530640664 : n ≤ 530916897
  · exact covered_530640664 (by omega) h530640664
  by_cases h530916898 : n ≤ 531193258
  · exact covered_530916898 (by omega) h530916898
  by_cases h531193259 : n ≤ 531469672
  · exact covered_531193259 (by omega) h531193259
  by_cases h531469673 : n ≤ 531746110
  · exact covered_531469673 (by omega) h531469673
  by_cases h531746111 : n ≤ 532022686
  · exact covered_531746111 (by omega) h531746111
  by_cases h532022687 : n ≤ 532299346
  · exact covered_532022687 (by omega) h532022687
  by_cases h532299347 : n ≤ 532576033
  · exact covered_532299347 (by omega) h532299347
  by_cases h532576034 : n ≤ 532852846
  · exact covered_532576034 (by omega) h532576034
  by_cases h532852847 : n ≤ 533129691
  · exact covered_532852847 (by omega) h532852847
  by_cases h533129692 : n ≤ 533406643
  · exact covered_533129692 (by omega) h533129692
  by_cases h533406644 : n ≤ 533683620
  · exact covered_533406644 (by omega) h533406644
  by_cases h533683621 : n ≤ 533960745
  · exact covered_533683621 (by omega) h533683621
  by_cases h533960746 : n ≤ 534237921
  · exact covered_533960746 (by omega) h533960746
  by_cases h534237922 : n ≤ 534515121
  · exact covered_534237922 (by omega) h534237922
  by_cases h534515122 : n ≤ 534792349
  · exact covered_534515122 (by omega) h534515122
  by_cases h534792350 : n ≤ 535069791
  · exact covered_534792350 (by omega) h534792350
  by_cases h535069792 : n ≤ 535347235
  · exact covered_535069792 (by omega) h535069792
  by_cases h535347236 : n ≤ 535624810
  · exact covered_535347236 (by omega) h535347236
  by_cases h535624811 : n ≤ 535902411
  · exact covered_535624811 (by omega) h535624811
  by_cases h535902412 : n ≤ 536179951
  · exact covered_535902412 (by omega) h535902412
  by_cases h536179952 : n ≤ 536457735
  · exact covered_536179952 (by omega) h536179952
  by_cases h536457736 : n ≤ 536735553
  · exact covered_536457736 (by omega) h536457736
  by_cases h536735554 : n ≤ 537013455
  · exact covered_536735554 (by omega) h536735554
  by_cases h537013456 : n ≤ 537291388
  · exact covered_537013456 (by omega) h537013456
  by_cases h537291389 : n ≤ 537569439
  · exact covered_537291389 (by omega) h537291389
  by_cases h537569440 : n ≤ 537847539
  · exact covered_537569440 (by omega) h537569440
  by_cases h537847540 : n ≤ 538125600
  · exact covered_537847540 (by omega) h537847540
  by_cases h538125601 : n ≤ 538403841
  · exact covered_538125601 (by omega) h538125601
  by_cases h538403842 : n ≤ 538682143
  · exact covered_538403842 (by omega) h538403842
  exact covered_538682144 (by omega) hhi
