import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-!
# Prime windows from 361,271,755 through 368,918,263
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_361271755 {n : ℕ} (hlo : 361271755 ≤ n) (hhi : n ≤ 361499705) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 361499705 [0, 30, 32, 26, 26, 12, 22, 14, 0, 4, 30, 0, 4, 14, 18, 34, 14, 10, 0, 24, 28, 8, 24, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_361499706 {n : ℕ} (hlo : 361499706 ≤ n) (hhi : n ≤ 361727714) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 361727714 [10, 18, 2, 8, 20, 26, 18, 26, 10, 2, 14, 4, 14, 28, 18, 16, 8, 24, 16, 46, 2, 0, 24, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_361727715 {n : ℕ} (hlo : 361727715 ≤ n) (hhi : n ≤ 361955759) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 361955759 [0, 10, 6, 46, 0, 46, 12, 26, 26, 10, 0, 10, 54, 22, 4, 26, 88, 16, 28, 36, 2, 0, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_361955760 {n : ℕ} (hlo : 361955760 ≤ n) (hhi : n ≤ 362183952) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 362183952 [10, 8, 0, 12, 28, 14, 18, 2, 14, 2, 26, 4, 24, 4, 32, 6, 22, 28, 28, 4, 6, 26, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_362183953 {n : ℕ} (hlo : 362183953 ≤ n) (hhi : n ≤ 362412200) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 362412200 [6, 12, 12, 4, 6, 10, 2, 8, 6, 28, 24, 6, 22, 10, 10, 16, 38, 22, 24, 0, 10, 18, 8, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_362412201 {n : ℕ} (hlo : 362412201 ≤ n) (hhi : n ≤ 362640545) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 362640545 [12, 10, 36, 2, 10, 8, 12, 10, 0, 10, 6, 6, 20, 10, 22, 12, 2, 42, 22, 4, 8, 4, 2, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_362640546 {n : ℕ} (hlo : 362640546 ≤ n) (hhi : n ≤ 362868926) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 362868926 [4, 0, 12, 10, 14, 6, 4, 30, 22, 32, 6, 48, 4, 26, 4, 16, 4, 0, 40, 16, 14, 36, 30, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_362868927 {n : ℕ} (hlo : 362868927 ≤ n) (hhi : n ≤ 363097364) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 363097364 [4, 30, 18, 20, 4, 6, 32, 32, 16, 18, 10, 14, 12, 14, 4, 12, 14, 6, 58, 0, 12, 64, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_363097365 {n : ℕ} (hlo : 363097365 ≤ n) (hhi : n ≤ 363325922) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 363325922 [46, 18, 0, 2, 20, 16, 12, 4, 12, 10, 8, 20, 16, 12, 8, 0, 4, 8, 0, 12, 54, 12, 18, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_363325923 {n : ℕ} (hlo : 363325923 ≤ n) (hhi : n ≤ 363554535) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 363554535 [28, 2, 6, 24, 16, 14, 54, 4, 44, 12, 8, 12, 10, 4, 8, 12, 8, 6, 16, 6, 10, 8, 28, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_363554536 {n : ℕ} (hlo : 363554536 ≤ n) (hhi : n ≤ 363783180) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 363783180 [2, 0, 46, 8, 34, 6, 10, 2, 30, 32, 16, 4, 10, 86, 0, 34, 20, 0, 2, 8, 58, 14, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_363783181 {n : ℕ} (hlo : 363783181 ≤ n) (hhi : n ≤ 364011861) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 364011861 [12, 30, 24, 46, 8, 0, 76, 12, 16, 20, 20, 4, 22, 8, 0, 20, 0, 4, 26, 2, 10, 42, 18, 78] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_364011862 {n : ℕ} (hlo : 364011862 ≤ n) (hhi : n ≤ 364240649) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 364240649 [2, 0, 12, 8, 32, 36, 14, 8, 16, 32, 8, 2, 4, 28, 4, 16, 30, 4, 2, 32, 90, 28, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_364240650 {n : ℕ} (hlo : 364240650 ≤ n) (hhi : n ≤ 364469556) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 364469556 [30, 6, 12, 0, 10, 8, 0, 8, 64, 8, 0, 10, 6, 4, 26, 22, 28, 30, 4, 4, 12, 6, 18, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_364469557 {n : ℕ} (hlo : 364469557 ≤ n) (hhi : n ≤ 364698498) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 364698498 [2, 10, 26, 0, 8, 26, 32, 14, 14, 32, 32, 10, 12, 20, 22, 40, 16, 12, 22, 42, 10, 2, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_364698499 {n : ℕ} (hlo : 364698499 ≤ n) (hhi : n ≤ 364927460) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 364927460 [6, 60, 0, 38, 16, 0, 46, 6, 50, 10, 44, 86, 18, 8, 4, 0, 40, 4, 14, 0, 36, 18, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_364927461 {n : ℕ} (hlo : 364927461 ≤ n) (hhi : n ≤ 365156604) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 365156604 [0, 4, 36, 2, 22, 0, 26, 20, 2, 16, 6, 4, 6, 10, 8, 28, 6, 14, 18, 24, 12, 0, 18, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_365156605 {n : ℕ} (hlo : 365156605 ≤ n) (hhi : n ≤ 365385708) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 365385708 [30, 0, 12, 10, 8, 86, 30, 32, 22, 12, 16, 2, 34, 4, 4, 4, 0, 40, 10, 70, 24, 2, 60, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_365385709 {n : ℕ} (hlo : 365385709 ≤ n) (hhi : n ≤ 365614931) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 365614931 [6, 14, 28, 32, 26, 4, 48, 2, 26, 2, 2, 0, 26, 16, 40, 4, 16, 4, 24, 12, 18, 30, 28, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_365614932 {n : ℕ} (hlo : 365614932 ≤ n) (hhi : n ≤ 365844228) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 365844228 [16, 6, 38, 12, 16, 8, 18, 4, 50, 14, 44, 46, 20, 6, 34, 8, 6, 4, 10, 4, 0, 14, 30, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_365844229 {n : ℕ} (hlo : 365844229 ≤ n) (hhi : n ≤ 366073631) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 366073631 [0, 8, 18, 6, 10, 0, 4, 54, 16, 36, 8, 4, 0, 8, 0, 38, 24, 2, 16, 48, 6, 2, 34, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_366073632 {n : ℕ} (hlo : 366073632 ≤ n) (hhi : n ≤ 366303054) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 366303054 [4, 26, 22, 8, 16, 6, 2, 8, 2, 16, 68, 56, 34, 6, 10, 2, 40, 28, 70, 2, 4, 2, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_366303055 {n : ℕ} (hlo : 366303055 ≤ n) (hhi : n ≤ 366532604) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 366532604 [2, 0, 54, 14, 0, 2, 14, 64, 0, 2, 2, 16, 24, 52, 8, 10, 4, 18, 2, 2, 6, 10, 32, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_366532605 {n : ℕ} (hlo : 366532605 ≤ n) (hhi : n ≤ 366762197) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 366762197 [36, 12, 0, 0, 8, 26, 20, 20, 4, 0, 8, 72, 2, 0, 10, 8, 10, 40, 6, 22, 8, 10, 24, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_366762198 {n : ℕ} (hlo : 366762198 ≤ n) (hhi : n ≤ 366991854) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 366991854 [4, 0, 6, 34, 12, 16, 42, 74, 46, 2, 12, 0, 8, 24, 4, 40, 2, 6, 20, 2, 10, 50, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_366991855 {n : ℕ} (hlo : 366991855 ≤ n) (hhi : n ≤ 367221572) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 367221572 [38, 18, 48, 30, 28, 6, 74, 14, 2, 8, 2, 6, 2, 4, 40, 22, 6, 50, 22, 12, 0, 0, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_367221573 {n : ℕ} (hlo : 367221573 ≤ n) (hhi : n ≤ 367451414) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 367451414 [12, 4, 26, 30, 4, 26, 14, 0, 2, 10, 0, 10, 6, 22, 14, 12, 10, 14, 48, 24, 4, 20, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_367451415 {n : ℕ} (hlo : 367451415 ≤ n) (hhi : n ≤ 367681319) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 367681319 [0, 10, 38, 0, 2, 34, 20, 6, 2, 10, 20, 14, 16, 18, 14, 60, 2, 4, 34, 8, 0, 34, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_367681320 {n : ℕ} (hlo : 367681320 ≤ n) (hhi : n ≤ 367911285) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 367911285 [6, 48, 6, 42, 14, 2, 32, 22, 20, 18, 2, 22, 0, 2, 28, 12, 20, 12, 4, 18, 0, 0, 4, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_367911286 {n : ℕ} (hlo : 367911286 ≤ n) (hhi : n ≤ 368141307) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 368141307 [12, 2, 10, 4, 8, 54, 10, 8, 30, 4, 2, 2, 0, 40, 4, 8, 12, 22, 32, 6, 12, 20, 48, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_368141308 {n : ℕ} (hlo : 368141308 ≤ n) (hhi : n ≤ 368371472) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 368371472 [6, 8, 4, 2, 8, 10, 6, 10, 30, 8, 20, 4, 10, 10, 0, 34, 14, 4, 12, 10, 14, 4, 12, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_368371473 {n : ℕ} (hlo : 368371473 ≤ n) (hhi : n ≤ 368601651) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 368601651 [6, 6, 18, 18, 4, 12, 2, 16, 26, 20, 6, 84, 20, 6, 16, 14, 6, 20, 6, 0, 6, 16, 24, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_368601652 {n : ℕ} (hlo : 368601652 ≤ n) (hhi : n ≤ 368831891) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 368831891 [24, 8, 22, 50, 46, 0, 14, 16, 6, 14, 38, 14, 4, 4, 22, 36, 26, 12, 4, 20, 18, 0, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_368831892 {n : ℕ} (hlo : 368831892 ≤ n) (hhi : n ≤ 368918263) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 368918263 [16, 32, 4, 30, 14, 4, 6, 8, 8] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro n hlo hhi
  by_cases h361271755 : n ≤ 361499705
  · exact covered_361271755 (by omega) h361271755
  by_cases h361499706 : n ≤ 361727714
  · exact covered_361499706 (by omega) h361499706
  by_cases h361727715 : n ≤ 361955759
  · exact covered_361727715 (by omega) h361727715
  by_cases h361955760 : n ≤ 362183952
  · exact covered_361955760 (by omega) h361955760
  by_cases h362183953 : n ≤ 362412200
  · exact covered_362183953 (by omega) h362183953
  by_cases h362412201 : n ≤ 362640545
  · exact covered_362412201 (by omega) h362412201
  by_cases h362640546 : n ≤ 362868926
  · exact covered_362640546 (by omega) h362640546
  by_cases h362868927 : n ≤ 363097364
  · exact covered_362868927 (by omega) h362868927
  by_cases h363097365 : n ≤ 363325922
  · exact covered_363097365 (by omega) h363097365
  by_cases h363325923 : n ≤ 363554535
  · exact covered_363325923 (by omega) h363325923
  by_cases h363554536 : n ≤ 363783180
  · exact covered_363554536 (by omega) h363554536
  by_cases h363783181 : n ≤ 364011861
  · exact covered_363783181 (by omega) h363783181
  by_cases h364011862 : n ≤ 364240649
  · exact covered_364011862 (by omega) h364011862
  by_cases h364240650 : n ≤ 364469556
  · exact covered_364240650 (by omega) h364240650
  by_cases h364469557 : n ≤ 364698498
  · exact covered_364469557 (by omega) h364469557
  by_cases h364698499 : n ≤ 364927460
  · exact covered_364698499 (by omega) h364698499
  by_cases h364927461 : n ≤ 365156604
  · exact covered_364927461 (by omega) h364927461
  by_cases h365156605 : n ≤ 365385708
  · exact covered_365156605 (by omega) h365156605
  by_cases h365385709 : n ≤ 365614931
  · exact covered_365385709 (by omega) h365385709
  by_cases h365614932 : n ≤ 365844228
  · exact covered_365614932 (by omega) h365614932
  by_cases h365844229 : n ≤ 366073631
  · exact covered_365844229 (by omega) h365844229
  by_cases h366073632 : n ≤ 366303054
  · exact covered_366073632 (by omega) h366073632
  by_cases h366303055 : n ≤ 366532604
  · exact covered_366303055 (by omega) h366303055
  by_cases h366532605 : n ≤ 366762197
  · exact covered_366532605 (by omega) h366532605
  by_cases h366762198 : n ≤ 366991854
  · exact covered_366762198 (by omega) h366762198
  by_cases h366991855 : n ≤ 367221572
  · exact covered_366991855 (by omega) h366991855
  by_cases h367221573 : n ≤ 367451414
  · exact covered_367221573 (by omega) h367221573
  by_cases h367451415 : n ≤ 367681319
  · exact covered_367451415 (by omega) h367451415
  by_cases h367681320 : n ≤ 367911285
  · exact covered_367681320 (by omega) h367681320
  by_cases h367911286 : n ≤ 368141307
  · exact covered_367911286 (by omega) h367911286
  by_cases h368141308 : n ≤ 368371472
  · exact covered_368141308 (by omega) h368141308
  by_cases h368371473 : n ≤ 368601651
  · exact covered_368371473 (by omega) h368371473
  by_cases h368601652 : n ≤ 368831891
  · exact covered_368601652 (by omega) h368601652
  exact covered_368831892 (by omega) hhi
