import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-!
# Prime windows from 324,215,410 through 331,469,914
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_324215410 {n : ℕ} (hlo : 324215410 ≤ n) (hhi : n ≤ 324431313) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 324431313 [2, 36, 10, 6, 50, 52, 0, 10, 28, 10, 10, 2, 16, 6, 26, 40, 20, 16, 0, 30, 12, 14, 12, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_324431314 {n : ℕ} (hlo : 324431314 ≤ n) (hhi : n ≤ 324647316) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 324647316 [18, 4, 0, 4, 24, 20, 38, 10, 2, 0, 16, 2, 10, 6, 20, 10, 14, 22, 66, 2, 24, 6, 0, 66] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_324647317 {n : ℕ} (hlo : 324647317 ≤ n) (hhi : n ≤ 324863379) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 324863379 [6, 14, 14, 40, 6, 10, 6, 20, 12, 10, 74, 6, 28, 2, 16, 18, 12, 6, 12, 30, 24, 6, 6, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_324863380 {n : ℕ} (hlo : 324863380 ≤ n) (hhi : n ≤ 325079554) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 325079554 [18, 8, 4, 8, 36, 8, 16, 0, 10, 10, 4, 10, 0, 26, 28, 22, 0, 6, 8, 52, 24, 0, 18, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_325079555 {n : ℕ} (hlo : 325079555 ≤ n) (hhi : n ≤ 325295787) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 325295787 [16, 12, 16, 8, 12, 14, 14, 10, 56, 4, 84, 20, 16, 16, 10, 6, 0, 4, 6, 6, 6, 14, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_325295788 {n : ℕ} (hlo : 325295788 ≤ n) (hhi : n ≤ 325512121) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 325512121 [12, 2, 28, 0, 8, 4, 2, 2, 32, 22, 16, 0, 10, 10, 14, 10, 20, 4, 38, 12, 6, 22, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_325512122 {n : ℕ} (hlo : 325512122 ≤ n) (hhi : n ≤ 325728459) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 325728459 [10, 48, 4, 14, 0, 26, 34, 8, 2, 28, 6, 56, 12, 2, 12, 8, 26, 36, 42, 18, 16, 0, 26, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_325728460 {n : ℕ} (hlo : 325728460 ≤ n) (hhi : n ≤ 325944889) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 325944889 [0, 10, 8, 0, 40, 8, 14, 0, 12, 58, 104, 0, 4, 4, 10, 14, 20, 36, 22, 0, 2, 24, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_325944890 {n : ℕ} (hlo : 325944890 ≤ n) (hhi : n ≤ 326161395) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 326161395 [22, 6, 26, 2, 16, 0, 10, 6, 54, 22, 44, 4, 0, 4, 32, 0, 10, 20, 4, 0, 56, 4, 14, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_326161396 {n : ℕ} (hlo : 326161396 ≤ n) (hhi : n ≤ 326377944) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 326377944 [18, 28, 0, 28, 8, 2, 18, 56, 0, 64, 16, 50, 10, 4, 10, 34, 20, 10, 12, 24, 24, 0, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_326377945 {n : ℕ} (hlo : 326377945 ≤ n) (hhi : n ≤ 326594545) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 326594545 [12, 14, 16, 0, 38, 22, 6, 44, 10, 10, 4, 42, 28, 8, 60, 40, 10, 2, 12, 22, 24, 12, 36, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_326594546 {n : ℕ} (hlo : 326594546 ≤ n) (hhi : n ≤ 326811300) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 326811300 [34, 0, 14, 8, 4, 30, 28, 12, 12, 10, 8, 0, 8, 4, 18, 4, 28, 2, 4, 0, 0, 8, 4, 80] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_326811301 {n : ℕ} (hlo : 326811301 ≤ n) (hhi : n ≤ 327028087) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 327028087 [0, 20, 70, 12, 2, 10, 14, 24, 4, 46, 12, 14, 4, 34, 12, 16, 16, 2, 24, 0, 22, 14, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_327028088 {n : ℕ} (hlo : 327028088 ≤ n) (hhi : n ≤ 327245016) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 327245016 [2, 8, 20, 10, 62, 20, 0, 2, 24, 14, 0, 8, 0, 2, 4, 22, 26, 4, 0, 6, 0, 6, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_327245017 {n : ℕ} (hlo : 327245017 ≤ n) (hhi : n ≤ 327461913) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 327461913 [20, 2, 42, 16, 30, 4, 8, 6, 4, 54, 2, 34, 6, 16, 10, 8, 30, 0, 18, 36, 12, 66, 30, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_327461914 {n : ℕ} (hlo : 327461914 ≤ n) (hhi : n ≤ 327678918) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 327678918 [44, 2, 38, 8, 0, 2, 14, 4, 14, 6, 38, 4, 16, 4, 10, 0, 12, 30, 66, 0, 42, 24, 6, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_327678919 {n : ℕ} (hlo : 327678919 ≤ n) (hhi : n ≤ 327896011) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 327896011 [38, 20, 56, 6, 4, 26, 2, 6, 4, 34, 0, 16, 16, 4, 4, 46, 36, 18, 4, 12, 8, 0, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_327896012 {n : ℕ} (hlo : 327896012 ≤ n) (hhi : n ≤ 328113109) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 328113109 [4, 38, 38, 2, 0, 14, 26, 22, 2, 58, 4, 4, 10, 0, 16, 14, 54, 32, 4, 32, 48, 30, 34, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_328113110 {n : ℕ} (hlo : 328113110 ≤ n) (hhi : n ≤ 328330321) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 328330321 [8, 14, 10, 2, 8, 0, 14, 34, 20, 36, 16, 8, 24, 4, 28, 56, 36, 38, 16, 2, 12, 6, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_328330322 {n : ℕ} (hlo : 328330322 ≤ n) (hhi : n ≤ 328547593) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 328547593 [46, 2, 2, 2, 6, 14, 4, 8, 8, 0, 8, 22, 6, 26, 12, 10, 22, 12, 48, 8, 64, 18, 90, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_328547594 {n : ℕ} (hlo : 328547594 ≤ n) (hhi : n ≤ 328765011) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 328765011 [20, 74, 2, 14, 2, 8, 14, 2, 6, 8, 6, 8, 6, 10, 10, 10, 4, 6, 2, 16, 12, 48, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_328765012 {n : ℕ} (hlo : 328765012 ≤ n) (hhi : n ≤ 328982425) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 328982425 [12, 4, 8, 0, 34, 2, 26, 12, 6, 8, 54, 10, 26, 18, 2, 6, 0, 36, 12, 22, 14, 84, 0, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_328982426 {n : ℕ} (hlo : 328982426 ≤ n) (hhi : n ≤ 329199921) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 329199921 [14, 4, 36, 38, 8, 28, 2, 0, 0, 14, 0, 16, 8, 22, 78, 38, 2, 16, 14, 42, 6, 6, 4, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_329199922 {n : ℕ} (hlo : 329199922 ≤ n) (hhi : n ≤ 329417559) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 329417559 [20, 18, 10, 12, 4, 0, 16, 38, 4, 10, 40, 2, 0, 10, 10, 26, 8, 0, 10, 2, 10, 32, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_329417560 {n : ℕ} (hlo : 329417560 ≤ n) (hhi : n ≤ 329635180) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 329635180 [2, 6, 16, 14, 2, 18, 4, 14, 22, 2, 4, 42, 26, 22, 16, 34, 54, 2, 4, 14, 18, 64, 54, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_329635181 {n : ℕ} (hlo : 329635181 ≤ n) (hhi : n ≤ 329852895) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 329852895 [4, 12, 50, 20, 4, 24, 4, 90, 6, 4, 10, 20, 12, 14, 4, 6, 34, 12, 2, 22, 6, 18, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_329852896 {n : ℕ} (hlo : 329852896 ≤ n) (hhi : n ≤ 330070644) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 330070644 [44, 8, 30, 38, 8, 4, 14, 20, 28, 4, 10, 8, 0, 50, 12, 26, 0, 18, 2, 12, 48, 60, 0, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_330070645 {n : ℕ} (hlo : 330070645 ≤ n) (hhi : n ≤ 330288546) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 330288546 [6, 22, 24, 14, 2, 8, 10, 2, 44, 0, 22, 14, 18, 2, 22, 4, 14, 46, 0, 18, 2, 4, 8, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_330288547 {n : ℕ} (hlo : 330288547 ≤ n) (hhi : n ≤ 330506539) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 330506539 [6, 26, 2, 20, 14, 4, 0, 2, 6, 22, 4, 20, 12, 22, 14, 4, 0, 14, 4, 26, 34, 24, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_330506540 {n : ℕ} (hlo : 330506540 ≤ n) (hhi : n ≤ 330724527) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 330724527 [28, 26, 36, 32, 14, 2, 20, 4, 44, 22, 46, 48, 32, 22, 4, 24, 4, 26, 0, 6, 4, 0, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_330724528 {n : ℕ} (hlo : 330724528 ≤ n) (hhi : n ≤ 330942658) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 330942658 [2, 2, 14, 2, 18, 4, 14, 6, 0, 22, 50, 0, 10, 10, 16, 44, 18, 6, 6, 12, 6, 30, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_330942659 {n : ℕ} (hlo : 330942659 ≤ n) (hhi : n ≤ 331160751) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 331160751 [10, 8, 36, 58, 24, 28, 0, 22, 16, 4, 4, 8, 4, 12, 4, 4, 46, 12, 26, 22, 14, 52, 2, 108] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_331160752 {n : ℕ} (hlo : 331160752 ≤ n) (hhi : n ≤ 331378957) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 331378957 [50, 12, 4, 14, 6, 34, 2, 24, 10, 0, 20, 6, 10, 10, 86, 10, 32, 10, 32, 6, 0, 22, 38, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_331378958 {n : ℕ} (hlo : 331378958 ≤ n) (hhi : n ≤ 331469914) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 331469914 [4, 0, 46, 0, 2, 22, 6, 56, 10, 6] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hlo hhi
  by_cases h324215410 : n ≤ 324431313
  · exact covered_324215410 (by omega) h324215410
  by_cases h324431314 : n ≤ 324647316
  · exact covered_324431314 (by omega) h324431314
  by_cases h324647317 : n ≤ 324863379
  · exact covered_324647317 (by omega) h324647317
  by_cases h324863380 : n ≤ 325079554
  · exact covered_324863380 (by omega) h324863380
  by_cases h325079555 : n ≤ 325295787
  · exact covered_325079555 (by omega) h325079555
  by_cases h325295788 : n ≤ 325512121
  · exact covered_325295788 (by omega) h325295788
  by_cases h325512122 : n ≤ 325728459
  · exact covered_325512122 (by omega) h325512122
  by_cases h325728460 : n ≤ 325944889
  · exact covered_325728460 (by omega) h325728460
  by_cases h325944890 : n ≤ 326161395
  · exact covered_325944890 (by omega) h325944890
  by_cases h326161396 : n ≤ 326377944
  · exact covered_326161396 (by omega) h326161396
  by_cases h326377945 : n ≤ 326594545
  · exact covered_326377945 (by omega) h326377945
  by_cases h326594546 : n ≤ 326811300
  · exact covered_326594546 (by omega) h326594546
  by_cases h326811301 : n ≤ 327028087
  · exact covered_326811301 (by omega) h326811301
  by_cases h327028088 : n ≤ 327245016
  · exact covered_327028088 (by omega) h327028088
  by_cases h327245017 : n ≤ 327461913
  · exact covered_327245017 (by omega) h327245017
  by_cases h327461914 : n ≤ 327678918
  · exact covered_327461914 (by omega) h327461914
  by_cases h327678919 : n ≤ 327896011
  · exact covered_327678919 (by omega) h327678919
  by_cases h327896012 : n ≤ 328113109
  · exact covered_327896012 (by omega) h327896012
  by_cases h328113110 : n ≤ 328330321
  · exact covered_328113110 (by omega) h328113110
  by_cases h328330322 : n ≤ 328547593
  · exact covered_328330322 (by omega) h328330322
  by_cases h328547594 : n ≤ 328765011
  · exact covered_328547594 (by omega) h328547594
  by_cases h328765012 : n ≤ 328982425
  · exact covered_328765012 (by omega) h328765012
  by_cases h328982426 : n ≤ 329199921
  · exact covered_328982426 (by omega) h328982426
  by_cases h329199922 : n ≤ 329417559
  · exact covered_329199922 (by omega) h329199922
  by_cases h329417560 : n ≤ 329635180
  · exact covered_329417560 (by omega) h329417560
  by_cases h329635181 : n ≤ 329852895
  · exact covered_329635181 (by omega) h329635181
  by_cases h329852896 : n ≤ 330070644
  · exact covered_329852896 (by omega) h329852896
  by_cases h330070645 : n ≤ 330288546
  · exact covered_330070645 (by omega) h330070645
  by_cases h330288547 : n ≤ 330506539
  · exact covered_330288547 (by omega) h330288547
  by_cases h330506540 : n ≤ 330724527
  · exact covered_330506540 (by omega) h330506540
  by_cases h330724528 : n ≤ 330942658
  · exact covered_330724528 (by omega) h330724528
  by_cases h330942659 : n ≤ 331160751
  · exact covered_330942659 (by omega) h330942659
  by_cases h331160752 : n ≤ 331378957
  · exact covered_331160752 (by omega) h331160752
  exact covered_331378958 (by omega) hhi
