import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-!
# Prime windows from 548,128,444 through 557,538,931
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_548128444 {n : ℕ} (hlo : 548128444 ≤ n) (hhi : n ≤ 548409219) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 548409219 [8, 0, 8, 4, 14, 6, 2, 36, 22, 16, 16, 38, 18, 22, 8, 8, 58, 38, 18, 22, 26, 16, 38, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_548409220 {n : ℕ} (hlo : 548409220 ≤ n) (hhi : n ≤ 548690076) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 548690076 [6, 14, 38, 8, 14, 52, 26, 4, 20, 16, 16, 6, 14, 0, 4, 12, 16, 54, 0, 36, 2, 22, 8, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_548690077 {n : ℕ} (hlo : 548690077 ≤ n) (hhi : n ≤ 548970996) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 548970996 [54, 4, 20, 30, 10, 12, 58, 10, 4, 2, 30, 28, 2, 24, 4, 4, 44, 4, 60, 2, 30, 0, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_548970997 {n : ℕ} (hlo : 548970997 ≤ n) (hhi : n ≤ 549252000) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 549252000 [12, 10, 2, 8, 0, 2, 2, 12, 82, 8, 24, 4, 26, 0, 26, 6, 14, 96, 16, 18, 2, 12, 22, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_549252001 {n : ℕ} (hlo : 549252001 ≤ n) (hhi : n ≤ 549533091) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 549533091 [18, 28, 30, 10, 0, 4, 26, 4, 8, 0, 2, 16, 10, 34, 58, 30, 8, 40, 18, 14, 12, 0, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_549533092 {n : ℕ} (hlo : 549533092 ≤ n) (hhi : n ≤ 549814281) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 549814281 [0, 14, 58, 26, 32, 0, 16, 14, 16, 0, 14, 6, 38, 16, 6, 0, 28, 2, 10, 0, 36, 0, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_549814282 {n : ℕ} (hlo : 549814282 ≤ n) (hhi : n ≤ 550095472) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 550095472 [24, 22, 18, 20, 16, 2, 2, 28, 2, 16, 30, 14, 70, 24, 2, 2, 42, 40, 0, 54, 18, 0, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_550095473 {n : ℕ} (hlo : 550095473 ≤ n) (hhi : n ≤ 550376746) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 550376746 [4, 6, 8, 8, 22, 6, 8, 6, 50, 4, 24, 38, 18, 46, 4, 10, 6, 8, 30, 30, 72, 6, 42, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_550376747 {n : ℕ} (hlo : 550376747 ≤ n) (hhi : n ≤ 550658133) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 550658133 [16, 12, 8, 22, 2, 20, 2, 64, 34, 10, 14, 18, 20, 0, 2, 0, 6, 14, 66, 0, 0, 12, 0, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_550658134 {n : ℕ} (hlo : 550658134 ≤ n) (hhi : n ≤ 550939623) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 550939623 [50, 8, 2, 8, 24, 2, 8, 10, 42, 10, 2, 12, 16, 8, 46, 0, 0, 0, 8, 30, 0, 6, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_550939624 {n : ℕ} (hlo : 550939624 ≤ n) (hhi : n ≤ 551221104) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 551221104 [50, 42, 4, 26, 0, 14, 28, 56, 12, 20, 6, 4, 4, 14, 0, 48, 34, 8, 30, 30, 0, 24, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_551221105 {n : ℕ} (hlo : 551221105 ≤ n) (hhi : n ≤ 551502687) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 551502687 [2, 44, 2, 2, 2, 14, 42, 60, 2, 4, 0, 22, 14, 0, 46, 6, 4, 8, 4, 24, 0, 20, 82, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_551502688 {n : ℕ} (hlo : 551502688 ≤ n) (hhi : n ≤ 551784387) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 551784387 [6, 28, 2, 0, 14, 16, 32, 38, 0, 2, 12, 20, 12, 4, 16, 12, 0, 24, 30, 10, 6, 14, 0, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_551784388 {n : ℕ} (hlo : 551784388 ≤ n) (hhi : n ≤ 552066162) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 552066162 [6, 8, 14, 26, 22, 0, 10, 14, 4, 6, 10, 4, 16, 2, 18, 48, 12, 10, 0, 0, 8, 16, 0, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_552066163 {n : ℕ} (hlo : 552066163 ≤ n) (hhi : n ≤ 552347953) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 552347953 [14, 0, 4, 14, 14, 66, 14, 36, 28, 4, 40, 10, 20, 0, 2, 20, 34, 0, 20, 16, 12, 26, 24, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_552347954 {n : ℕ} (hlo : 552347954 ≤ n) (hhi : n ≤ 552629851) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 552629851 [8, 2, 34, 8, 0, 14, 8, 0, 16, 70, 4, 8, 4, 16, 10, 2, 22, 8, 54, 0, 10, 24, 12, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_552629852 {n : ℕ} (hlo : 552629852 ≤ n) (hhi : n ≤ 552911811) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 552911811 [4, 0, 2, 28, 80, 8, 32, 8, 6, 14, 28, 12, 14, 64, 0, 0, 6, 12, 18, 4, 2, 24, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_552911812 {n : ℕ} (hlo : 552911812 ≤ n) (hhi : n ≤ 553193790) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 553193790 [0, 2, 92, 14, 10, 56, 32, 10, 2, 16, 46, 58, 12, 14, 28, 14, 10, 0, 24, 2, 0, 0, 18, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_553193791 {n : ℕ} (hlo : 553193791 ≤ n) (hhi : n ≤ 553475862) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 553475862 [18, 2, 2, 28, 6, 56, 44, 10, 46, 0, 8, 10, 36, 4, 14, 26, 18, 16, 14, 0, 12, 70, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_553475863 {n : ℕ} (hlo : 553475863 ≤ n) (hhi : n ≤ 553758037) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 553758037 [56, 0, 16, 38, 6, 28, 12, 16, 4, 10, 0, 38, 12, 50, 28, 0, 20, 28, 2, 12, 0, 4, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_553758038 {n : ℕ} (hlo : 553758038 ≤ n) (hhi : n ≤ 554040288) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 554040288 [32, 10, 44, 0, 38, 4, 32, 8, 34, 16, 6, 14, 0, 2, 40, 2, 0, 18, 30, 10, 8, 6, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_554040289 {n : ℕ} (hlo : 554040289 ≤ n) (hhi : n ≤ 554322573) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 554322573 [0, 46, 14, 6, 4, 24, 10, 16, 2, 12, 40, 46, 8, 10, 58, 38, 0, 10, 18, 20, 12, 0, 22, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_554322574 {n : ℕ} (hlo : 554322574 ≤ n) (hhi : n ≤ 554605017) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 554605017 [6, 46, 6, 10, 24, 16, 8, 4, 8, 16, 4, 12, 22, 4, 8, 24, 2, 4, 2, 10, 2, 18, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_554605018 {n : ℕ} (hlo : 554605018 ≤ n) (hhi : n ≤ 554887462) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 554887462 [8, 0, 2, 20, 2, 4, 38, 14, 6, 38, 48, 26, 6, 2, 18, 10, 20, 28, 2, 10, 14, 66, 36, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_554887463 {n : ℕ} (hlo : 554887463 ≤ n) (hhi : n ≤ 555169987) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 555169987 [2, 2, 8, 76, 2, 12, 10, 34, 4, 10, 22, 40, 2, 6, 2, 0, 14, 24, 30, 6, 36, 12, 18, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_555169988 {n : ℕ} (hlo : 555169988 ≤ n) (hhi : n ≤ 555452580) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 555452580 [44, 2, 8, 2, 16, 2, 6, 18, 20, 18, 50, 12, 14, 22, 6, 18, 24, 18, 22, 48, 12, 2, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_555452581 {n : ℕ} (hlo : 555452581 ≤ n) (hhi : n ≤ 555735208) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 555735208 [84, 14, 40, 2, 14, 8, 18, 30, 94, 26, 16, 4, 22, 4, 0, 6, 12, 28, 0, 24, 18, 0, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_555735209 {n : ℕ} (hlo : 555735209 ≤ n) (hhi : n ≤ 556017982) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 556017982 [4, 0, 22, 42, 16, 20, 6, 10, 6, 4, 28, 44, 22, 34, 10, 0, 8, 0, 18, 6, 4, 24, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_556017983 {n : ℕ} (hlo : 556017983 ≤ n) (hhi : n ≤ 556300765) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 556300765 [2, 26, 82, 2, 12, 8, 2, 10, 22, 0, 8, 22, 4, 78, 20, 36, 14, 0, 16, 42, 6, 18, 26, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_556300766 {n : ℕ} (hlo : 556300766 ≤ n) (hhi : n ≤ 556583617) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 556583617 [64, 44, 8, 0, 4, 24, 2, 6, 34, 26, 4, 6, 64, 4, 8, 14, 12, 52, 8, 4, 20, 46, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_556583618 {n : ℕ} (hlo : 556583618 ≤ n) (hhi : n ≤ 556866639) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 556866639 [8, 14, 20, 22, 14, 36, 4, 28, 2, 0, 2, 12, 2, 0, 22, 16, 0, 8, 16, 18, 12, 8, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_556866640 {n : ℕ} (hlo : 556866640 ≤ n) (hhi : n ≤ 557149668) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 557149668 [2, 50, 0, 4, 24, 2, 8, 28, 22, 4, 16, 6, 14, 16, 12, 10, 84, 6, 6, 0, 2, 10, 44, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_557149669 {n : ℕ} (hlo : 557149669 ≤ n) (hhi : n ≤ 557432724) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 557432724 [36, 10, 26, 26, 36, 22, 18, 18, 10, 16, 16, 32, 24, 2, 6, 30, 16, 6, 6, 90, 8, 30, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_557432725 {n : ℕ} (hlo : 557432725 ≤ n) (hhi : n ≤ 557538931) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 557538931 [0, 4, 8, 2, 14, 8, 12, 16, 36] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro n hlo hhi
  by_cases h548128444 : n ≤ 548409219
  · exact covered_548128444 (by omega) h548128444
  by_cases h548409220 : n ≤ 548690076
  · exact covered_548409220 (by omega) h548409220
  by_cases h548690077 : n ≤ 548970996
  · exact covered_548690077 (by omega) h548690077
  by_cases h548970997 : n ≤ 549252000
  · exact covered_548970997 (by omega) h548970997
  by_cases h549252001 : n ≤ 549533091
  · exact covered_549252001 (by omega) h549252001
  by_cases h549533092 : n ≤ 549814281
  · exact covered_549533092 (by omega) h549533092
  by_cases h549814282 : n ≤ 550095472
  · exact covered_549814282 (by omega) h549814282
  by_cases h550095473 : n ≤ 550376746
  · exact covered_550095473 (by omega) h550095473
  by_cases h550376747 : n ≤ 550658133
  · exact covered_550376747 (by omega) h550376747
  by_cases h550658134 : n ≤ 550939623
  · exact covered_550658134 (by omega) h550658134
  by_cases h550939624 : n ≤ 551221104
  · exact covered_550939624 (by omega) h550939624
  by_cases h551221105 : n ≤ 551502687
  · exact covered_551221105 (by omega) h551221105
  by_cases h551502688 : n ≤ 551784387
  · exact covered_551502688 (by omega) h551502688
  by_cases h551784388 : n ≤ 552066162
  · exact covered_551784388 (by omega) h551784388
  by_cases h552066163 : n ≤ 552347953
  · exact covered_552066163 (by omega) h552066163
  by_cases h552347954 : n ≤ 552629851
  · exact covered_552347954 (by omega) h552347954
  by_cases h552629852 : n ≤ 552911811
  · exact covered_552629852 (by omega) h552629852
  by_cases h552911812 : n ≤ 553193790
  · exact covered_552911812 (by omega) h552911812
  by_cases h553193791 : n ≤ 553475862
  · exact covered_553193791 (by omega) h553193791
  by_cases h553475863 : n ≤ 553758037
  · exact covered_553475863 (by omega) h553475863
  by_cases h553758038 : n ≤ 554040288
  · exact covered_553758038 (by omega) h553758038
  by_cases h554040289 : n ≤ 554322573
  · exact covered_554040289 (by omega) h554040289
  by_cases h554322574 : n ≤ 554605017
  · exact covered_554322574 (by omega) h554322574
  by_cases h554605018 : n ≤ 554887462
  · exact covered_554605018 (by omega) h554605018
  by_cases h554887463 : n ≤ 555169987
  · exact covered_554887463 (by omega) h554887463
  by_cases h555169988 : n ≤ 555452580
  · exact covered_555169988 (by omega) h555169988
  by_cases h555452581 : n ≤ 555735208
  · exact covered_555452581 (by omega) h555452581
  by_cases h555735209 : n ≤ 556017982
  · exact covered_555735209 (by omega) h555735209
  by_cases h556017983 : n ≤ 556300765
  · exact covered_556017983 (by omega) h556017983
  by_cases h556300766 : n ≤ 556583617
  · exact covered_556300766 (by omega) h556300766
  by_cases h556583618 : n ≤ 556866639
  · exact covered_556583618 (by omega) h556583618
  by_cases h556866640 : n ≤ 557149668
  · exact covered_556866640 (by omega) h556866640
  by_cases h557149669 : n ≤ 557432724
  · exact covered_557149669 (by omega) h557149669
  exact covered_557432725 (by omega) hhi
