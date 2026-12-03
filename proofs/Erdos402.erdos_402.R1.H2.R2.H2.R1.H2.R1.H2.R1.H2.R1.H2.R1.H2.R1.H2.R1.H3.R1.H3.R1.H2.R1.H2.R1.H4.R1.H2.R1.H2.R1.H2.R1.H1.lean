import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Prime windows from 408,381,110 through 416,508,089
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_408381110 {n : ℕ} (hlo : 408381110 ≤ n) (hhi : n ≤ 408623482) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 408623482 [2, 4, 0, 50, 14, 38, 4, 72, 2, 4, 10, 0, 20, 6, 0, 0, 4, 0, 24, 2, 16, 12, 52, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_408623483 {n : ℕ} (hlo : 408623483 ≤ n) (hhi : n ≤ 408865872) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 408865872 [4, 36, 56, 14, 28, 14, 4, 32, 0, 2, 22, 4, 54, 16, 4, 20, 42, 34, 2, 0, 18, 0, 6, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_408865873 {n : ℕ} (hlo : 408865873 ≤ n) (hhi : n ≤ 409108374) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 409108374 [18, 16, 6, 62, 38, 4, 8, 0, 22, 14, 28, 10, 0, 4, 10, 38, 0, 12, 10, 26, 22, 30, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_409108375 {n : ℕ} (hlo : 409108375 ≤ n) (hhi : n ≤ 409350945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 409350945 [2, 12, 28, 14, 12, 14, 24, 44, 12, 28, 2, 0, 10, 14, 12, 14, 40, 18, 0, 18, 2, 18, 38, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_409350946 {n : ℕ} (hlo : 409350946 ≤ n) (hhi : n ≤ 409593571) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 409593571 [24, 38, 8, 4, 14, 0, 16, 58, 0, 4, 4, 10, 10, 40, 36, 12, 6, 4, 14, 64, 20, 18, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_409593572 {n : ℕ} (hlo : 409593572 ≤ n) (hhi : n ≤ 409836321) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 409836321 [14, 20, 2, 14, 14, 16, 46, 10, 16, 8, 16, 18, 2, 22, 8, 4, 0, 18, 14, 0, 28, 12, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_409836322 {n : ℕ} (hlo : 409836322 ≤ n) (hhi : n ≤ 410079084) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 410079084 [2, 14, 0, 58, 2, 14, 2, 6, 32, 22, 28, 30, 32, 22, 6, 6, 18, 20, 6, 0, 70, 44, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_410079085 {n : ℕ} (hlo : 410079085 ≤ n) (hhi : n ≤ 410321982) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 410321982 [2, 2, 6, 2, 2, 2, 10, 22, 46, 0, 4, 46, 4, 14, 6, 6, 6, 74, 30, 0, 10, 8, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_410321983 {n : ℕ} (hlo : 410321983 ≤ n) (hhi : n ≤ 410564901) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 410564901 [18, 2, 8, 10, 0, 14, 22, 0, 2, 22, 6, 50, 24, 74, 2, 18, 6, 4, 24, 32, 12, 64, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_410564902 {n : ℕ} (hlo : 410564902 ≤ n) (hhi : n ≤ 410807946) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 410807946 [6, 40, 14, 6, 10, 24, 0, 58, 4, 8, 10, 16, 0, 74, 0, 6, 2, 4, 8, 0, 0, 6, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_410807947 {n : ℕ} (hlo : 410807947 ≤ n) (hhi : n ≤ 411051039) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 411051039 [24, 22, 18, 8, 2, 46, 22, 22, 2, 24, 2, 30, 16, 22, 0, 30, 4, 2, 6, 30, 18, 0, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_411051040 {n : ℕ} (hlo : 411051040 ≤ n) (hhi : n ≤ 411294190) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 411294190 [12, 4, 66, 28, 0, 70, 14, 12, 14, 24, 28, 4, 16, 4, 16, 30, 20, 0, 4, 0, 6, 2, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_411294191 {n : ℕ} (hlo : 411294191 ≤ n) (hhi : n ≤ 411537337) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 411537337 [8, 86, 40, 50, 14, 2, 28, 4, 20, 4, 4, 16, 16, 12, 18, 36, 42, 28, 36, 2, 0, 6, 48, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_411537338 {n : ℕ} (hlo : 411537338 ≤ n) (hhi : n ≤ 411780637) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 411780637 [58, 8, 8, 2, 8, 0, 4, 0, 4, 16, 14, 22, 18, 34, 12, 22, 0, 54, 2, 18, 18, 40, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_411780638 {n : ℕ} (hlo : 411780638 ≤ n) (hhi : n ≤ 412024030) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 412024030 [2, 14, 10, 12, 4, 26, 2, 0, 10, 20, 6, 8, 42, 8, 14, 0, 40, 0, 6, 0, 24, 2, 80, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_412024031 {n : ℕ} (hlo : 412024031 ≤ n) (hhi : n ≤ 412267483) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 412267483 [2, 76, 50, 0, 4, 6, 4, 0, 32, 4, 10, 4, 30, 16, 4, 0, 36, 18, 0, 32, 6, 16, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_412267484 {n : ℕ} (hlo : 412267484 ≤ n) (hhi : n ≤ 412510911) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 412510911 [10, 2, 6, 10, 6, 34, 50, 4, 12, 28, 4, 2, 16, 16, 8, 90, 42, 12, 36, 0, 112, 48, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_412510912 {n : ℕ} (hlo : 412510912 ≤ n) (hhi : n ≤ 412754472) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 412754472 [0, 88, 6, 14, 4, 8, 40, 2, 10, 6, 16, 20, 54, 14, 20, 36, 28, 0, 20, 16, 12, 0, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_412754473 {n : ℕ} (hlo : 412754473 ≤ n) (hhi : n ≤ 412998130) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 412998130 [24, 26, 10, 0, 20, 2, 10, 16, 10, 10, 4, 4, 22, 58, 0, 6, 0, 18, 44, 0, 22, 12, 34, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_412998131 {n : ℕ} (hlo : 412998131 ≤ n) (hhi : n ≤ 413241814) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 413241814 [32, 2, 16, 20, 24, 14, 36, 8, 6, 10, 14, 18, 20, 36, 10, 20, 4, 38, 4, 48, 18, 38, 8, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_413241815 {n : ℕ} (hlo : 413241815 ≤ n) (hhi : n ≤ 413485651) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 413485651 [2, 8, 8, 4, 0, 34, 8, 0, 4, 38, 22, 34, 18, 4, 6, 6, 30, 18, 4, 12, 36, 2, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_413485652 {n : ℕ} (hlo : 413485652 ≤ n) (hhi : n ≤ 413729430) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 413729430 [40, 26, 2, 0, 8, 20, 6, 8, 0, 82, 10, 10, 4, 4, 30, 4, 14, 28, 38, 22, 38, 60, 12, 106] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_413729431 {n : ℕ} (hlo : 413729431 ≤ n) (hhi : n ≤ 413973318) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 413973318 [38, 12, 22, 2, 6, 34, 38, 78, 34, 20, 0, 14, 18, 8, 8, 22, 18, 24, 26, 0, 22, 24, 14, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_413973319 {n : ℕ} (hlo : 413973319 ≤ n) (hhi : n ≤ 414217222) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 414217222 [48, 10, 26, 6, 8, 10, 50, 30, 10, 10, 8, 10, 34, 34, 38, 52, 66, 2, 138, 0, 4, 12, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_414217223 {n : ℕ} (hlo : 414217223 ≤ n) (hhi : n ≤ 414461334) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 414461334 [2, 26, 34, 6, 46, 20, 4, 8, 6, 10, 22, 10, 16, 20, 30, 2, 12, 4, 12, 0, 12, 6, 20, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_414461335 {n : ℕ} (hlo : 414461335 ≤ n) (hhi : n ≤ 414705433) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 414705433 [48, 8, 10, 20, 2, 12, 40, 0, 62, 12, 4, 2, 10, 12, 36, 12, 10, 24, 62, 24, 0, 58, 26, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_414705434 {n : ℕ} (hlo : 414705434 ≤ n) (hhi : n ≤ 414949591) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 414949591 [44, 8, 4, 12, 64, 6, 4, 54, 4, 2, 16, 16, 12, 14, 0, 2, 0, 16, 32, 40, 38, 102, 42, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_414949592 {n : ℕ} (hlo : 414949592 ≤ n) (hhi : n ≤ 415193892) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 415193892 [40, 14, 20, 8, 2, 2, 14, 0, 34, 2, 6, 22, 44, 18, 16, 12, 0, 18, 6, 72, 0, 6, 22, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_415193893 {n : ℕ} (hlo : 415193893 ≤ n) (hhi : n ≤ 415438230) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 415438230 [2, 62, 20, 12, 32, 14, 40, 6, 14, 22, 0, 20, 0, 32, 8, 4, 6, 30, 8, 48, 10, 12, 52, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_415438231 {n : ℕ} (hlo : 415438231 ≤ n) (hhi : n ≤ 415682599) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 415682599 [32, 44, 54, 10, 0, 8, 16, 12, 10, 10, 4, 50, 40, 16, 48, 0, 18, 32, 36, 6, 10, 44, 6, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_415682600 {n : ℕ} (hlo : 415682600 ≤ n) (hhi : n ≤ 415927153) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 415927153 [20, 52, 0, 46, 0, 2, 10, 10, 16, 10, 0, 2, 4, 10, 24, 30, 38, 6, 24, 12, 0, 0, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_415927154 {n : ℕ} (hlo : 415927154 ≤ n) (hhi : n ≤ 416171730) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 416171730 [10, 2, 20, 20, 6, 32, 6, 14, 0, 22, 14, 6, 44, 12, 90, 12, 22, 2, 18, 6, 12, 42, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_416171731 {n : ℕ} (hlo : 416171731 ≤ n) (hhi : n ≤ 416416339) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 416416339 [20, 20, 6, 8, 8, 10, 14, 24, 4, 16, 10, 88, 10, 4, 16, 54, 8, 10, 12, 0, 6, 42, 106, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_416416340 {n : ℕ} (hlo : 416416340 ≤ n) (hhi : n ≤ 416508089) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 416508089 [2, 14, 56, 10, 6, 10, 32, 12, 38] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h408381110 : n ≤ 408623482
  · exact covered_408381110 (by omega) h408381110
  by_cases h408623483 : n ≤ 408865872
  · exact covered_408623483 (by omega) h408623483
  by_cases h408865873 : n ≤ 409108374
  · exact covered_408865873 (by omega) h408865873
  by_cases h409108375 : n ≤ 409350945
  · exact covered_409108375 (by omega) h409108375
  by_cases h409350946 : n ≤ 409593571
  · exact covered_409350946 (by omega) h409350946
  by_cases h409593572 : n ≤ 409836321
  · exact covered_409593572 (by omega) h409593572
  by_cases h409836322 : n ≤ 410079084
  · exact covered_409836322 (by omega) h409836322
  by_cases h410079085 : n ≤ 410321982
  · exact covered_410079085 (by omega) h410079085
  by_cases h410321983 : n ≤ 410564901
  · exact covered_410321983 (by omega) h410321983
  by_cases h410564902 : n ≤ 410807946
  · exact covered_410564902 (by omega) h410564902
  by_cases h410807947 : n ≤ 411051039
  · exact covered_410807947 (by omega) h410807947
  by_cases h411051040 : n ≤ 411294190
  · exact covered_411051040 (by omega) h411051040
  by_cases h411294191 : n ≤ 411537337
  · exact covered_411294191 (by omega) h411294191
  by_cases h411537338 : n ≤ 411780637
  · exact covered_411537338 (by omega) h411537338
  by_cases h411780638 : n ≤ 412024030
  · exact covered_411780638 (by omega) h411780638
  by_cases h412024031 : n ≤ 412267483
  · exact covered_412024031 (by omega) h412024031
  by_cases h412267484 : n ≤ 412510911
  · exact covered_412267484 (by omega) h412267484
  by_cases h412510912 : n ≤ 412754472
  · exact covered_412510912 (by omega) h412510912
  by_cases h412754473 : n ≤ 412998130
  · exact covered_412754473 (by omega) h412754473
  by_cases h412998131 : n ≤ 413241814
  · exact covered_412998131 (by omega) h412998131
  by_cases h413241815 : n ≤ 413485651
  · exact covered_413241815 (by omega) h413241815
  by_cases h413485652 : n ≤ 413729430
  · exact covered_413485652 (by omega) h413485652
  by_cases h413729431 : n ≤ 413973318
  · exact covered_413729431 (by omega) h413729431
  by_cases h413973319 : n ≤ 414217222
  · exact covered_413973319 (by omega) h413973319
  by_cases h414217223 : n ≤ 414461334
  · exact covered_414217223 (by omega) h414217223
  by_cases h414461335 : n ≤ 414705433
  · exact covered_414461335 (by omega) h414461335
  by_cases h414705434 : n ≤ 414949591
  · exact covered_414705434 (by omega) h414705434
  by_cases h414949592 : n ≤ 415193892
  · exact covered_414949592 (by omega) h414949592
  by_cases h415193893 : n ≤ 415438230
  · exact covered_415193893 (by omega) h415193893
  by_cases h415438231 : n ≤ 415682599
  · exact covered_415438231 (by omega) h415438231
  by_cases h415682600 : n ≤ 415927153
  · exact covered_415682600 (by omega) h415682600
  by_cases h415927154 : n ≤ 416171730
  · exact covered_415927154 (by omega) h415927154
  by_cases h416171731 : n ≤ 416416339
  · exact covered_416171731 (by omega) h416171731
  exact covered_416416340 (by omega) hhi
