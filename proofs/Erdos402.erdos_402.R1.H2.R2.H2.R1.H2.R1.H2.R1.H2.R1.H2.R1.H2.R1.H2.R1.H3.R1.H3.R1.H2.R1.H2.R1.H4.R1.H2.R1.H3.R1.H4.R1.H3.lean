import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
# Prime windows from 586,274,703 through 596,017,932
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_586274703 {n : ℕ} (hlo : 586274703 ≤ n) (hhi : n ≤ 586565186) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 586565186 [4, 22, 0, 0, 10, 6, 8, 12, 24, 0, 4, 16, 12, 56, 2, 4, 0, 16, 0, 10, 16, 6, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_586565187 {n : ℕ} (hlo : 586565187 ≤ n) (hhi : n ≤ 586855598) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 586855598 [36, 76, 40, 4, 0, 26, 46, 12, 2, 22, 14, 6, 82, 24, 4, 14, 14, 12, 46, 4, 2, 46, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_586855599 {n : ℕ} (hlo : 586855599 ≤ n) (hhi : n ≤ 587146204) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 587146204 [0, 4, 4, 18, 16, 18, 18, 20, 48, 16, 0, 4, 20, 6, 14, 20, 28, 2, 0, 0, 8, 16, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_587146205 {n : ℕ} (hlo : 587146205 ≤ n) (hhi : n ≤ 587436844) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 587436844 [2, 0, 14, 44, 28, 6, 2, 0, 4, 20, 6, 26, 14, 6, 16, 14, 6, 56, 20, 16, 6, 58, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_587436845 {n : ℕ} (hlo : 587436845 ≤ n) (hhi : n ≤ 587727580) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 587727580 [16, 34, 2, 2, 30, 40, 8, 10, 0, 12, 8, 44, 12, 2, 22, 2, 0, 14, 14, 0, 8, 16, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_587727581 {n : ℕ} (hlo : 587727581 ≤ n) (hhi : n ≤ 588018371) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 588018371 [50, 4, 54, 36, 0, 0, 12, 4, 12, 6, 8, 32, 14, 8, 20, 26, 0, 16, 18, 4, 0, 8, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_588018372 {n : ℕ} (hlo : 588018372 ≤ n) (hhi : n ≤ 588309199) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 588309199 [6, 28, 16, 12, 16, 0, 0, 8, 22, 2, 30, 20, 18, 32, 2, 44, 28, 0, 14, 0, 46, 52, 26, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_588309200 {n : ℕ} (hlo : 588309200 ≤ n) (hhi : n ≤ 588600122) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 588600122 [20, 4, 10, 2, 4, 14, 6, 30, 6, 0, 16, 4, 26, 14, 26, 20, 0, 14, 10, 10, 56, 6, 68, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_588600123 {n : ℕ} (hlo : 588600123 ≤ n) (hhi : n ≤ 588891103) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 588891103 [22, 16, 0, 12, 10, 0, 14, 54, 4, 38, 10, 38, 4, 0, 20, 16, 0, 34, 0, 52, 10, 18, 28, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_588891104 {n : ℕ} (hlo : 588891104 ≤ n) (hhi : n ≤ 589182112) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 589182112 [46, 10, 38, 0, 30, 8, 12, 28, 20, 40, 14, 6, 32, 28, 50, 8, 26, 8, 54, 28, 0, 8, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_589182113 {n : ℕ} (hlo : 589182113 ≤ n) (hhi : n ≤ 589473214) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 589473214 [2, 30, 8, 38, 4, 32, 10, 0, 14, 0, 30, 18, 2, 10, 24, 10, 0, 58, 36, 10, 12, 74, 4, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_589473215 {n : ℕ} (hlo : 589473215 ≤ n) (hhi : n ≤ 589764412) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 589764412 [26, 10, 34, 0, 12, 0, 6, 60, 24, 18, 32, 0, 10, 6, 16, 2, 2, 48, 2, 52, 12, 2, 28, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_589764413 {n : ℕ} (hlo : 589764413 ≤ n) (hhi : n ≤ 590055679) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 590055679 [4, 10, 14, 20, 4, 8, 18, 10, 18, 0, 8, 56, 12, 16, 20, 0, 14, 20, 16, 64, 16, 10, 50, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_590055680 {n : ℕ} (hlo : 590055680 ≤ n) (hhi : n ≤ 590346994) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 590346994 [32, 6, 14, 8, 4, 18, 6, 18, 80, 18, 12, 48, 2, 50, 16, 20, 6, 10, 12, 24, 26, 6, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_590346995 {n : ℕ} (hlo : 590346995 ≤ n) (hhi : n ≤ 590638382) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 590638382 [26, 24, 8, 18, 42, 24, 26, 4, 0, 12, 20, 44, 12, 14, 22, 0, 10, 14, 30, 36, 20, 18, 10, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_590638383 {n : ℕ} (hlo : 590638383 ≤ n) (hhi : n ≤ 590929846) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 590929846 [24, 16, 2, 74, 36, 0, 46, 2, 36, 10, 32, 0, 10, 60, 2, 4, 2, 48, 2, 0, 26, 0, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_590929847 {n : ℕ} (hlo : 590929847 ≤ n) (hhi : n ≤ 591221414) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 591221414 [10, 46, 16, 0, 4, 24, 38, 28, 30, 0, 12, 14, 2, 46, 12, 4, 6, 2, 34, 10, 8, 10, 6, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_591221415 {n : ℕ} (hlo : 591221415 ≤ n) (hhi : n ≤ 591513079) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 591513079 [30, 34, 16, 6, 10, 8, 16, 2, 4, 0, 66, 2, 62, 8, 8, 2, 10, 2, 2, 10, 2, 10, 4, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_591513080 {n : ℕ} (hlo : 591513080 ≤ n) (hhi : n ≤ 591804764) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 591804764 [2, 40, 4, 0, 14, 16, 30, 8, 66, 12, 0, 36, 20, 8, 34, 6, 14, 10, 56, 4, 10, 4, 38, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_591804765 {n : ℕ} (hlo : 591804765 ≤ n) (hhi : n ≤ 592096475) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 592096475 [10, 10, 12, 34, 0, 18, 20, 12, 82, 6, 12, 68, 2, 4, 50, 14, 0, 8, 16, 104, 4, 0, 44, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_592096476 {n : ℕ} (hlo : 592096476 ≤ n) (hhi : n ≤ 592388254) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 592388254 [0, 8, 10, 24, 6, 20, 76, 6, 2, 28, 120, 8, 76, 6, 8, 32, 32, 10, 20, 8, 18, 10, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_592388255 {n : ℕ} (hlo : 592388255 ≤ n) (hhi : n ≤ 592680134) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 592680134 [16, 2, 18, 6, 0, 0, 4, 30, 12, 14, 4, 22, 72, 104, 14, 50, 14, 34, 2, 22, 10, 14, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_592680135 {n : ℕ} (hlo : 592680135 ≤ n) (hhi : n ≤ 592972130) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 592972130 [6, 8, 36, 0, 18, 0, 24, 6, 30, 18, 30, 32, 8, 0, 22, 6, 28, 0, 20, 18, 26, 6, 2, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_592972131 {n : ℕ} (hlo : 592972131 ≤ n) (hhi : n ≤ 593264189) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 593264189 [30, 26, 18, 16, 26, 10, 8, 4, 12, 12, 2, 2, 0, 28, 24, 16, 32, 54, 8, 4, 10, 6, 62, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_593264190 {n : ℕ} (hlo : 593264190 ≤ n) (hhi : n ≤ 593556343) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 593556343 [28, 10, 0, 24, 4, 48, 14, 6, 22, 6, 2, 12, 2, 52, 24, 2, 2, 2, 80, 4, 12, 8, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_593556344 {n : ℕ} (hlo : 593556344 ≤ n) (hhi : n ≤ 593848559) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 593848559 [14, 0, 4, 24, 12, 10, 32, 6, 12, 22, 36, 38, 16, 14, 6, 14, 4, 12, 8, 4, 10, 58, 28, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_593848560 {n : ℕ} (hlo : 593848560 ≤ n) (hhi : n ≤ 594140777) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 594140777 [12, 44, 16, 68, 4, 62, 0, 12, 10, 36, 30, 8, 14, 4, 2, 30, 4, 50, 8, 62, 0, 8, 28, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_594140778 {n : ℕ} (hlo : 594140778 ≤ n) (hhi : n ≤ 594433160) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 594433160 [12, 26, 6, 4, 6, 18, 18, 48, 20, 12, 4, 26, 14, 4, 14, 6, 2, 2, 10, 34, 22, 28, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_594433161 {n : ℕ} (hlo : 594433161 ≤ n) (hhi : n ≤ 594725587) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 594725587 [10, 30, 8, 22, 8, 4, 8, 16, 0, 6, 12, 2, 12, 32, 20, 2, 16, 66, 8, 2, 58, 10, 10, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_594725588 {n : ℕ} (hlo : 594725588 ≤ n) (hhi : n ≤ 595018111) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 595018111 [14, 6, 14, 28, 24, 2, 52, 6, 2, 12, 12, 4, 14, 10, 2, 6, 4, 12, 8, 4, 34, 16, 32, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_595018112 {n : ℕ} (hlo : 595018112 ≤ n) (hhi : n ≤ 595310668) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 595310668 [44, 40, 16, 18, 64, 6, 26, 18, 0, 16, 0, 24, 2, 14, 10, 0, 26, 4, 24, 26, 0, 22, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_595310669 {n : ℕ} (hlo : 595310669 ≤ n) (hhi : n ≤ 595603357) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 595603357 [16, 2, 0, 10, 0, 10, 12, 2, 4, 6, 0, 8, 26, 44, 48, 38, 16, 8, 2, 12, 4, 0, 4, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_595603358 {n : ℕ} (hlo : 595603358 ≤ n) (hhi : n ≤ 595895947) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 595895947 [8, 4, 18, 14, 26, 6, 12, 36, 6, 102, 16, 8, 8, 102, 82, 26, 6, 8, 2, 70, 32, 22, 16, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_595895948 {n : ℕ} (hlo : 595895948 ≤ n) (hhi : n ≤ 596017932) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 596017932 [22, 28, 16, 4, 4, 18, 18, 0, 18, 36] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro n hlo hhi
  by_cases h586274703 : n ≤ 586565186
  · exact covered_586274703 (by omega) h586274703
  by_cases h586565187 : n ≤ 586855598
  · exact covered_586565187 (by omega) h586565187
  by_cases h586855599 : n ≤ 587146204
  · exact covered_586855599 (by omega) h586855599
  by_cases h587146205 : n ≤ 587436844
  · exact covered_587146205 (by omega) h587146205
  by_cases h587436845 : n ≤ 587727580
  · exact covered_587436845 (by omega) h587436845
  by_cases h587727581 : n ≤ 588018371
  · exact covered_587727581 (by omega) h587727581
  by_cases h588018372 : n ≤ 588309199
  · exact covered_588018372 (by omega) h588018372
  by_cases h588309200 : n ≤ 588600122
  · exact covered_588309200 (by omega) h588309200
  by_cases h588600123 : n ≤ 588891103
  · exact covered_588600123 (by omega) h588600123
  by_cases h588891104 : n ≤ 589182112
  · exact covered_588891104 (by omega) h588891104
  by_cases h589182113 : n ≤ 589473214
  · exact covered_589182113 (by omega) h589182113
  by_cases h589473215 : n ≤ 589764412
  · exact covered_589473215 (by omega) h589473215
  by_cases h589764413 : n ≤ 590055679
  · exact covered_589764413 (by omega) h589764413
  by_cases h590055680 : n ≤ 590346994
  · exact covered_590055680 (by omega) h590055680
  by_cases h590346995 : n ≤ 590638382
  · exact covered_590346995 (by omega) h590346995
  by_cases h590638383 : n ≤ 590929846
  · exact covered_590638383 (by omega) h590638383
  by_cases h590929847 : n ≤ 591221414
  · exact covered_590929847 (by omega) h590929847
  by_cases h591221415 : n ≤ 591513079
  · exact covered_591221415 (by omega) h591221415
  by_cases h591513080 : n ≤ 591804764
  · exact covered_591513080 (by omega) h591513080
  by_cases h591804765 : n ≤ 592096475
  · exact covered_591804765 (by omega) h591804765
  by_cases h592096476 : n ≤ 592388254
  · exact covered_592096476 (by omega) h592096476
  by_cases h592388255 : n ≤ 592680134
  · exact covered_592388255 (by omega) h592388255
  by_cases h592680135 : n ≤ 592972130
  · exact covered_592680135 (by omega) h592680135
  by_cases h592972131 : n ≤ 593264189
  · exact covered_592972131 (by omega) h592972131
  by_cases h593264190 : n ≤ 593556343
  · exact covered_593264190 (by omega) h593264190
  by_cases h593556344 : n ≤ 593848559
  · exact covered_593556344 (by omega) h593556344
  by_cases h593848560 : n ≤ 594140777
  · exact covered_593848560 (by omega) h593848560
  by_cases h594140778 : n ≤ 594433160
  · exact covered_594140778 (by omega) h594140778
  by_cases h594433161 : n ≤ 594725587
  · exact covered_594433161 (by omega) h594433161
  by_cases h594725588 : n ≤ 595018111
  · exact covered_594725588 (by omega) h594725588
  by_cases h595018112 : n ≤ 595310668
  · exact covered_595018112 (by omega) h595018112
  by_cases h595310669 : n ≤ 595603357
  · exact covered_595310669 (by omega) h595310669
  by_cases h595603358 : n ≤ 595895947
  · exact covered_595603358 (by omega) h595603358
  exact covered_595895948 (by omega) hhi
