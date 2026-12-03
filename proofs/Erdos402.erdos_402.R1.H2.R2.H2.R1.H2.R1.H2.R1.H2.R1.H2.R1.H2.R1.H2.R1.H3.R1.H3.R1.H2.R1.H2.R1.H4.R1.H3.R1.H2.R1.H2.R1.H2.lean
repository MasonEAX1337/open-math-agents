import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
# Prime windows from 762,712,569 through 773,821,089
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_762712569 {n : ℕ} (hlo : 762712569 ≤ n) (hhi : n ≤ 763043811) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 763043811 [30, 24, 12, 28, 12, 22, 18, 8, 88, 0, 16, 2, 16, 76, 12, 2, 12, 14, 10, 2, 12, 4, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_763043812 {n : ℕ} (hlo : 763043812 ≤ n) (hhi : n ≤ 763375146) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 763375146 [2, 12, 10, 4, 12, 28, 0, 10, 42, 2, 10, 8, 58, 12, 4, 28, 8, 16, 0, 18, 18, 40, 12, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_763375147 {n : ℕ} (hlo : 763375147 ≤ n) (hhi : n ≤ 763706558) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 763706558 [0, 12, 12, 88, 26, 62, 20, 6, 8, 14, 4, 4, 38, 0, 4, 4, 2, 24, 14, 12, 8, 4, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_763706559 {n : ℕ} (hlo : 763706559 ≤ n) (hhi : n ≤ 764037974) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 764037974 [30, 24, 12, 18, 8, 34, 8, 18, 2, 44, 4, 50, 0, 50, 102, 26, 12, 4, 8, 24, 0, 24, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_764037975 {n : ℕ} (hlo : 764037975 ≤ n) (hhi : n ≤ 764369444) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 764369444 [0, 22, 14, 2, 72, 2, 14, 58, 32, 6, 106, 16, 20, 36, 16, 8, 30, 20, 16, 20, 6, 30, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_764369445 {n : ℕ} (hlo : 764369445 ≤ n) (hhi : n ≤ 764701017) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 764701017 [12, 4, 8, 18, 32, 44, 14, 14, 32, 10, 44, 34, 16, 2, 10, 48, 26, 48, 34, 12, 4, 0, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_764701018 {n : ℕ} (hlo : 764701018 ≤ n) (hhi : n ≤ 765032754) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 765032754 [2, 40, 2, 2, 0, 26, 4, 8, 8, 24, 2, 4, 42, 10, 16, 10, 32, 22, 0, 12, 22, 8, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_765032755 {n : ℕ} (hlo : 765032755 ≤ n) (hhi : n ≤ 765364572) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 765364572 [6, 12, 8, 2, 6, 10, 20, 8, 2, 48, 32, 12, 8, 0, 10, 4, 2, 0, 28, 6, 28, 20, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_765364573 {n : ℕ} (hlo : 765364573 ≤ n) (hhi : n ≤ 765696437) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 765696437 [6, 2, 0, 6, 32, 4, 0, 4, 42, 38, 14, 22, 28, 36, 28, 2, 4, 4, 10, 12, 8, 6, 4, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_765696438 {n : ℕ} (hlo : 765696438 ≤ n) (hhi : n ≤ 766028360) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 766028360 [4, 14, 18, 48, 10, 24, 8, 14, 2, 4, 2, 20, 24, 74, 6, 16, 2, 16, 6, 16, 18, 6, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_766028361 {n : ℕ} (hlo : 766028361 ≤ n) (hhi : n ≤ 766360367) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 766360367 [28, 0, 18, 8, 16, 0, 50, 26, 10, 14, 18, 22, 10, 0, 16, 8, 16, 12, 4, 4, 44, 4, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_766360368 {n : ℕ} (hlo : 766360368 ≤ n) (hhi : n ≤ 766692419) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 766692419 [16, 2, 12, 12, 80, 20, 26, 2, 8, 10, 20, 34, 44, 10, 0, 2, 22, 28, 0, 0, 30, 16, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_766692420 {n : ℕ} (hlo : 766692420 ≤ n) (hhi : n ≤ 767024562) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 767024562 [6, 4, 12, 50, 32, 14, 8, 14, 20, 2, 52, 32, 10, 30, 14, 18, 2, 6, 2, 2, 0, 4, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_767024563 {n : ℕ} (hlo : 767024563 ≤ n) (hhi : n ≤ 767356775) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 767356775 [18, 54, 14, 60, 4, 0, 16, 2, 0, 4, 2, 28, 20, 0, 10, 28, 10, 28, 2, 0, 6, 2, 12, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_767356776 {n : ℕ} (hlo : 767356776 ≤ n) (hhi : n ≤ 767689110) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 767689110 [4, 12, 8, 48, 4, 12, 14, 22, 2, 0, 2, 4, 10, 0, 8, 6, 4, 20, 12, 0, 18, 48, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_767689111 {n : ℕ} (hlo : 767689111 ≤ n) (hhi : n ≤ 768021456) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 768021456 [8, 24, 12, 0, 10, 12, 4, 6, 58, 12, 10, 2, 24, 8, 36, 8, 4, 16, 58, 8, 4, 20, 18, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_768021457 {n : ℕ} (hlo : 768021457 ≤ n) (hhi : n ≤ 768353901) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 768353901 [30, 0, 12, 16, 2, 38, 50, 20, 6, 8, 10, 4, 2, 6, 14, 54, 8, 16, 6, 18, 6, 4, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_768353902 {n : ℕ} (hlo : 768353902 ≤ n) (hhi : n ≤ 768686411) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 768686411 [0, 14, 10, 22, 2, 38, 2, 2, 6, 8, 16, 2, 18, 10, 4, 64, 4, 8, 70, 36, 0, 6, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_768686412 {n : ℕ} (hlo : 768686412 ≤ n) (hhi : n ≤ 769019000) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 769019000 [4, 6, 18, 14, 10, 18, 14, 14, 8, 2, 4, 34, 50, 4, 16, 12, 22, 16, 4, 4, 26, 16, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_769019001 {n : ℕ} (hlo : 769019001 ≤ n) (hhi : n ≤ 769351592) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 769351592 [30, 24, 40, 2, 20, 14, 4, 8, 6, 14, 44, 0, 40, 2, 6, 10, 16, 98, 30, 4, 18, 0, 24, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_769351593 {n : ℕ} (hlo : 769351593 ≤ n) (hhi : n ≤ 769684176) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 769684176 [24, 36, 4, 56, 28, 12, 4, 48, 2, 50, 34, 112, 4, 20, 4, 24, 22, 2, 28, 14, 40, 24, 18, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_769684177 {n : ℕ} (hlo : 769684177 ≤ n) (hhi : n ≤ 770016926) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 770016926 [32, 6, 30, 6, 2, 10, 38, 0, 10, 20, 6, 34, 42, 14, 10, 12, 104, 0, 16, 0, 24, 10, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_770016927 {n : ℕ} (hlo : 770016927 ≤ n) (hhi : n ≤ 770349732) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 770349732 [16, 6, 8, 44, 6, 32, 10, 0, 44, 38, 44, 4, 16, 6, 22, 50, 6, 8, 18, 18, 54, 0, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_770349733 {n : ℕ} (hlo : 770349733 ≤ n) (hhi : n ≤ 770682639) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 770682639 [14, 0, 4, 38, 38, 4, 12, 8, 10, 6, 4, 10, 20, 30, 2, 18, 4, 16, 10, 54, 4, 54, 42, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_770682640 {n : ℕ} (hlo : 770682640 ≤ n) (hhi : n ≤ 771015578) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 771015578 [8, 10, 6, 4, 6, 22, 44, 12, 2, 20, 10, 14, 22, 4, 34, 70, 4, 124, 10, 38, 18, 4, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_771015579 {n : ℕ} (hlo : 771015579 ≤ n) (hhi : n ≤ 771348681) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 771348681 [6, 18, 16, 16, 6, 2, 2, 4, 2, 20, 2, 2, 0, 50, 24, 34, 34, 20, 0, 12, 4, 14, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_771348682 {n : ℕ} (hlo : 771348682 ≤ n) (hhi : n ≤ 771681750) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 771681750 [24, 24, 32, 0, 10, 6, 56, 26, 2, 22, 30, 4, 40, 16, 82, 12, 52, 28, 4, 0, 12, 0, 34, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_771681751 {n : ℕ} (hlo : 771681751 ≤ n) (hhi : n ≤ 772014863) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 772014863 [48, 12, 24, 20, 44, 8, 50, 32, 28, 48, 10, 44, 4, 18, 2, 12, 10, 8, 30, 34, 48, 6, 2, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_772014864 {n : ℕ} (hlo : 772014864 ≤ n) (hhi : n ≤ 772348170) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 772348170 [0, 4, 8, 14, 2, 54, 8, 8, 16, 14, 38, 4, 44, 6, 20, 22, 28, 0, 16, 6, 16, 2, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_772348171 {n : ℕ} (hlo : 772348171 ≤ n) (hhi : n ≤ 772681538) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 772681538 [0, 0, 44, 14, 6, 2, 22, 30, 4, 20, 36, 6, 14, 10, 0, 20, 22, 22, 10, 2, 6, 18, 46, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_772681539 {n : ℕ} (hlo : 772681539 ≤ n) (hhi : n ≤ 773014976) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 773014976 [4, 0, 0, 2, 16, 14, 0, 4, 6, 8, 8, 16, 52, 30, 38, 16, 10, 64, 4, 2, 40, 14, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_773014977 {n : ℕ} (hlo : 773014977 ≤ n) (hhi : n ≤ 773348448) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 773348448 [36, 18, 16, 26, 4, 12, 2, 8, 2, 26, 2, 16, 48, 10, 2, 54, 26, 18, 38, 0, 8, 4, 36, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_773348449 {n : ℕ} (hlo : 773348449 ≤ n) (hhi : n ≤ 773682092) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 773682092 [6, 0, 8, 8, 6, 4, 6, 10, 12, 2, 14, 18, 8, 4, 16, 0, 22, 28, 10, 6, 0, 18, 24, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_773682093 {n : ℕ} (hlo : 773682093 ≤ n) (hhi : n ≤ 773821089) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 773821089 [18, 12, 36, 12, 14, 8, 20, 46, 0, 16] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro n hlo hhi
  by_cases h762712569 : n ≤ 763043811
  · exact covered_762712569 (by omega) h762712569
  by_cases h763043812 : n ≤ 763375146
  · exact covered_763043812 (by omega) h763043812
  by_cases h763375147 : n ≤ 763706558
  · exact covered_763375147 (by omega) h763375147
  by_cases h763706559 : n ≤ 764037974
  · exact covered_763706559 (by omega) h763706559
  by_cases h764037975 : n ≤ 764369444
  · exact covered_764037975 (by omega) h764037975
  by_cases h764369445 : n ≤ 764701017
  · exact covered_764369445 (by omega) h764369445
  by_cases h764701018 : n ≤ 765032754
  · exact covered_764701018 (by omega) h764701018
  by_cases h765032755 : n ≤ 765364572
  · exact covered_765032755 (by omega) h765032755
  by_cases h765364573 : n ≤ 765696437
  · exact covered_765364573 (by omega) h765364573
  by_cases h765696438 : n ≤ 766028360
  · exact covered_765696438 (by omega) h765696438
  by_cases h766028361 : n ≤ 766360367
  · exact covered_766028361 (by omega) h766028361
  by_cases h766360368 : n ≤ 766692419
  · exact covered_766360368 (by omega) h766360368
  by_cases h766692420 : n ≤ 767024562
  · exact covered_766692420 (by omega) h766692420
  by_cases h767024563 : n ≤ 767356775
  · exact covered_767024563 (by omega) h767024563
  by_cases h767356776 : n ≤ 767689110
  · exact covered_767356776 (by omega) h767356776
  by_cases h767689111 : n ≤ 768021456
  · exact covered_767689111 (by omega) h767689111
  by_cases h768021457 : n ≤ 768353901
  · exact covered_768021457 (by omega) h768021457
  by_cases h768353902 : n ≤ 768686411
  · exact covered_768353902 (by omega) h768353902
  by_cases h768686412 : n ≤ 769019000
  · exact covered_768686412 (by omega) h768686412
  by_cases h769019001 : n ≤ 769351592
  · exact covered_769019001 (by omega) h769019001
  by_cases h769351593 : n ≤ 769684176
  · exact covered_769351593 (by omega) h769351593
  by_cases h769684177 : n ≤ 770016926
  · exact covered_769684177 (by omega) h769684177
  by_cases h770016927 : n ≤ 770349732
  · exact covered_770016927 (by omega) h770016927
  by_cases h770349733 : n ≤ 770682639
  · exact covered_770349733 (by omega) h770349733
  by_cases h770682640 : n ≤ 771015578
  · exact covered_770682640 (by omega) h770682640
  by_cases h771015579 : n ≤ 771348681
  · exact covered_771015579 (by omega) h771015579
  by_cases h771348682 : n ≤ 771681750
  · exact covered_771348682 (by omega) h771348682
  by_cases h771681751 : n ≤ 772014863
  · exact covered_771681751 (by omega) h771681751
  by_cases h772014864 : n ≤ 772348170
  · exact covered_772014864 (by omega) h772014864
  by_cases h772348171 : n ≤ 772681538
  · exact covered_772348171 (by omega) h772348171
  by_cases h772681539 : n ≤ 773014976
  · exact covered_772681539 (by omega) h772681539
  by_cases h773014977 : n ≤ 773348448
  · exact covered_773014977 (by omega) h773014977
  by_cases h773348449 : n ≤ 773682092
  · exact covered_773348449 (by omega) h773348449
  exact covered_773682093 (by omega) hhi
