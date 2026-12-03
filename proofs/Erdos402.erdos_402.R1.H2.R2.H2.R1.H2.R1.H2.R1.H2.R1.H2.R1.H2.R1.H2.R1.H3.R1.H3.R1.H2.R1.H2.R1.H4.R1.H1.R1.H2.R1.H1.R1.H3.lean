import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-!
# Prime windows from 163,875,422 through 169,043,501
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_163875422 {n : ℕ} (hlo : 163875422 ≤ n) (hhi : n ≤ 164028928) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 164028928 [10, 26, 44, 6, 10, 24, 2, 0, 18, 6, 20, 20, 6, 10, 8, 6, 14, 8, 4, 0, 38, 4, 34, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_164028929 {n : ℕ} (hlo : 164028929 ≤ n) (hhi : n ≤ 164182505) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 164182505 [44, 12, 42, 0, 16, 0, 0, 2, 6, 34, 4, 8, 14, 12, 2, 22, 2, 0, 6, 20, 0, 8, 24, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_164182506 {n : ℕ} (hlo : 164182506 ≤ n) (hhi : n ≤ 164336090) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 164336090 [42, 64, 34, 6, 14, 12, 6, 0, 46, 36, 2, 8, 20, 32, 8, 4, 12, 2, 28, 12, 22, 4, 22, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_164336091 {n : ℕ} (hlo : 164336091 ≤ n) (hhi : n ≤ 164489767) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 164489767 [10, 34, 12, 8, 10, 12, 32, 12, 24, 36, 2, 50, 18, 16, 0, 2, 4, 26, 26, 18, 22, 22, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_164489768 {n : ℕ} (hlo : 164489768 ≤ n) (hhi : n ≤ 164643566) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 164643566 [22, 8, 8, 0, 16, 6, 2, 0, 36, 28, 28, 12, 26, 4, 0, 16, 12, 14, 10, 40, 0, 14, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_164643567 {n : ℕ} (hlo : 164643567 ≤ n) (hhi : n ≤ 164797420) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 164797420 [4, 24, 28, 36, 24, 54, 2, 0, 22, 12, 8, 8, 4, 2, 2, 32, 14, 8, 8, 12, 16, 16, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_164797421 {n : ℕ} (hlo : 164797421 ≤ n) (hhi : n ≤ 164951368) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 164951368 [8, 4, 24, 2, 30, 24, 0, 0, 4, 2, 6, 28, 6, 38, 4, 24, 2, 10, 4, 4, 14, 6, 10, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_164951369 {n : ℕ} (hlo : 164951369 ≤ n) (hhi : n ≤ 165105398) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 165105398 [4, 10, 16, 20, 0, 6, 18, 0, 10, 12, 14, 14, 58, 12, 4, 2, 18, 2, 34, 12, 4, 2, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_165105399 {n : ℕ} (hlo : 165105399 ≤ n) (hhi : n ≤ 165259432) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 165259432 [54, 22, 12, 0, 16, 8, 4, 6, 6, 6, 22, 24, 26, 4, 0, 16, 48, 22, 8, 30, 32, 40, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_165259433 {n : ℕ} (hlo : 165259433 ≤ n) (hhi : n ≤ 165413551) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 165413551 [4, 16, 60, 6, 0, 36, 6, 4, 12, 24, 34, 0, 32, 22, 18, 8, 2, 28, 14, 6, 20, 22, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_165413552 {n : ℕ} (hlo : 165413552 ≤ n) (hhi : n ≤ 165567773) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 165567773 [20, 22, 14, 10, 12, 0, 20, 4, 8, 0, 0, 52, 24, 22, 30, 4, 0, 20, 0, 38, 22, 4, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_165567774 {n : ℕ} (hlo : 165567774 ≤ n) (hhi : n ≤ 165722030) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 165722030 [34, 0, 4, 0, 0, 0, 0, 8, 0, 30, 8, 18, 32, 28, 2, 32, 6, 40, 34, 20, 40, 54, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_165722031 {n : ℕ} (hlo : 165722031 ≤ n) (hhi : n ≤ 165876445) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 165876445 [10, 12, 12, 0, 12, 10, 2, 6, 6, 4, 8, 10, 6, 8, 10, 14, 6, 8, 4, 0, 46, 10, 10, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_165876446 {n : ℕ} (hlo : 165876446 ≤ n) (hhi : n ≤ 166030841) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 166030841 [10, 22, 4, 20, 4, 56, 16, 44, 30, 4, 40, 26, 6, 22, 0, 20, 2, 2, 16, 0, 16, 4, 22, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_166030842 {n : ℕ} (hlo : 166030842 ≤ n) (hhi : n ≤ 166185362) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 166185362 [0, 10, 30, 36, 0, 24, 12, 52, 2, 0, 30, 14, 20, 10, 0, 10, 6, 10, 2, 12, 22, 2, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_166185363 {n : ℕ} (hlo : 166185363 ≤ n) (hhi : n ≤ 166339915) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 166339915 [12, 14, 6, 12, 6, 0, 14, 24, 4, 20, 2, 6, 20, 22, 14, 68, 26, 24, 10, 12, 2, 24, 46, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_166339916 {n : ℕ} (hlo : 166339916 ≤ n) (hhi : n ≤ 166494485) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 166494485 [4, 26, 12, 0, 20, 28, 80, 10, 20, 10, 8, 8, 2, 22, 20, 60, 20, 16, 32, 16, 22, 24, 38, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_166494486 {n : ℕ} (hlo : 166494486 ≤ n) (hhi : n ≤ 166649168) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 166649168 [30, 34, 6, 24, 70, 2, 6, 6, 10, 8, 32, 24, 2, 58, 14, 14, 0, 8, 10, 10, 36, 10, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_166649169 {n : ℕ} (hlo : 166649169 ≤ n) (hhi : n ≤ 166803961) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 166803961 [4, 22, 36, 0, 18, 18, 26, 84, 22, 6, 4, 20, 8, 2, 0, 8, 4, 2, 20, 6, 22, 10, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_166803962 {n : ℕ} (hlo : 166803962 ≤ n) (hhi : n ≤ 166958840) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 166958840 [32, 10, 6, 14, 28, 0, 12, 38, 12, 12, 26, 0, 10, 14, 0, 2, 16, 2, 34, 16, 8, 22, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_166958841 {n : ℕ} (hlo : 166958841 ≤ n) (hhi : n ≤ 167113760) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 167113760 [4, 0, 70, 44, 10, 2, 4, 36, 14, 58, 2, 4, 8, 12, 4, 20, 6, 2, 24, 14, 10, 6, 2, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_167113761 {n : ℕ} (hlo : 167113761 ≤ n) (hhi : n ≤ 167268800) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 167268800 [0, 16, 14, 6, 38, 6, 10, 6, 12, 18, 8, 12, 8, 28, 0, 2, 22, 6, 8, 0, 20, 4, 6, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_167268801 {n : ℕ} (hlo : 167268801 ≤ n) (hhi : n ≤ 167423935) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 167423935 [0, 2, 6, 24, 0, 22, 0, 2, 12, 0, 6, 2, 6, 2, 22, 0, 22, 26, 6, 4, 10, 36, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_167423936 {n : ℕ} (hlo : 167423936 ≤ n) (hhi : n ≤ 167579093) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 167579093 [32, 16, 6, 0, 10, 30, 8, 10, 20, 16, 18, 8, 2, 14, 2, 2, 8, 10, 8, 64, 28, 8, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_167579094 {n : ℕ} (hlo : 167579094 ≤ n) (hhi : n ≤ 167734346) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 167734346 [10, 4, 22, 2, 30, 24, 0, 10, 8, 4, 32, 14, 0, 2, 2, 40, 2, 14, 12, 6, 28, 4, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_167734347 {n : ℕ} (hlo : 167734347 ≤ n) (hhi : n ≤ 167889634) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 167889634 [24, 28, 14, 44, 16, 12, 2, 30, 4, 32, 6, 2, 0, 14, 2, 22, 0, 2, 2, 10, 24, 2, 16, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_167889635 {n : ℕ} (hlo : 167889635 ≤ n) (hhi : n ≤ 168044983) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 168044983 [8, 12, 2, 26, 36, 12, 6, 0, 24, 12, 34, 26, 2, 10, 2, 44, 18, 52, 2, 8, 4, 0, 26, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_168044984 {n : ℕ} (hlo : 168044984 ≤ n) (hhi : n ≤ 168200375) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 168200375 [20, 22, 16, 2, 30, 0, 0, 46, 36, 12, 26, 14, 2, 0, 8, 16, 20, 20, 44, 2, 94, 4, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_168200376 {n : ℕ} (hlo : 168200376 ≤ n) (hhi : n ≤ 168355876) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 168355876 [10, 22, 0, 42, 0, 0, 18, 0, 12, 24, 0, 0, 14, 4, 0, 4, 42, 2, 22, 10, 52, 32, 16, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_168355877 {n : ℕ} (hlo : 168355877 ≤ n) (hhi : n ≤ 168511442) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 168511442 [34, 22, 26, 2, 36, 6, 18, 52, 0, 8, 12, 12, 14, 4, 12, 20, 8, 10, 2, 62, 0, 2, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_168511443 {n : ℕ} (hlo : 168511443 ≤ n) (hhi : n ≤ 168667130) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 168667130 [6, 4, 26, 0, 0, 2, 6, 24, 4, 6, 42, 20, 4, 6, 22, 0, 2, 22, 42, 6, 2, 24, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_168667131 {n : ℕ} (hlo : 168667131 ≤ n) (hhi : n ≤ 168822793) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 168822793 [10, 10, 0, 18, 12, 6, 4, 14, 6, 0, 0, 18, 32, 4, 18, 38, 56, 34, 14, 2, 108, 4, 4, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_168822794 {n : ℕ} (hlo : 168822794 ≤ n) (hhi : n ≤ 168978589) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 168978589 [14, 0, 20, 0, 2, 18, 18, 4, 26, 18, 30, 0, 8, 8, 32, 16, 6, 2, 2, 76, 24, 2, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_168978590 {n : ℕ} (hlo : 168978590 ≤ n) (hhi : n ≤ 169043501) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 169043501 [8, 4, 24, 12, 4, 96, 8, 6, 16, 14] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro n hlo hhi
  by_cases h163875422 : n ≤ 164028928
  · exact covered_163875422 (by omega) h163875422
  by_cases h164028929 : n ≤ 164182505
  · exact covered_164028929 (by omega) h164028929
  by_cases h164182506 : n ≤ 164336090
  · exact covered_164182506 (by omega) h164182506
  by_cases h164336091 : n ≤ 164489767
  · exact covered_164336091 (by omega) h164336091
  by_cases h164489768 : n ≤ 164643566
  · exact covered_164489768 (by omega) h164489768
  by_cases h164643567 : n ≤ 164797420
  · exact covered_164643567 (by omega) h164643567
  by_cases h164797421 : n ≤ 164951368
  · exact covered_164797421 (by omega) h164797421
  by_cases h164951369 : n ≤ 165105398
  · exact covered_164951369 (by omega) h164951369
  by_cases h165105399 : n ≤ 165259432
  · exact covered_165105399 (by omega) h165105399
  by_cases h165259433 : n ≤ 165413551
  · exact covered_165259433 (by omega) h165259433
  by_cases h165413552 : n ≤ 165567773
  · exact covered_165413552 (by omega) h165413552
  by_cases h165567774 : n ≤ 165722030
  · exact covered_165567774 (by omega) h165567774
  by_cases h165722031 : n ≤ 165876445
  · exact covered_165722031 (by omega) h165722031
  by_cases h165876446 : n ≤ 166030841
  · exact covered_165876446 (by omega) h165876446
  by_cases h166030842 : n ≤ 166185362
  · exact covered_166030842 (by omega) h166030842
  by_cases h166185363 : n ≤ 166339915
  · exact covered_166185363 (by omega) h166185363
  by_cases h166339916 : n ≤ 166494485
  · exact covered_166339916 (by omega) h166339916
  by_cases h166494486 : n ≤ 166649168
  · exact covered_166494486 (by omega) h166494486
  by_cases h166649169 : n ≤ 166803961
  · exact covered_166649169 (by omega) h166649169
  by_cases h166803962 : n ≤ 166958840
  · exact covered_166803962 (by omega) h166803962
  by_cases h166958841 : n ≤ 167113760
  · exact covered_166958841 (by omega) h166958841
  by_cases h167113761 : n ≤ 167268800
  · exact covered_167113761 (by omega) h167113761
  by_cases h167268801 : n ≤ 167423935
  · exact covered_167268801 (by omega) h167268801
  by_cases h167423936 : n ≤ 167579093
  · exact covered_167423936 (by omega) h167423936
  by_cases h167579094 : n ≤ 167734346
  · exact covered_167579094 (by omega) h167579094
  by_cases h167734347 : n ≤ 167889634
  · exact covered_167734347 (by omega) h167734347
  by_cases h167889635 : n ≤ 168044983
  · exact covered_167889635 (by omega) h167889635
  by_cases h168044984 : n ≤ 168200375
  · exact covered_168044984 (by omega) h168044984
  by_cases h168200376 : n ≤ 168355876
  · exact covered_168200376 (by omega) h168200376
  by_cases h168355877 : n ≤ 168511442
  · exact covered_168355877 (by omega) h168355877
  by_cases h168511443 : n ≤ 168667130
  · exact covered_168511443 (by omega) h168511443
  by_cases h168667131 : n ≤ 168822793
  · exact covered_168667131 (by omega) h168667131
  by_cases h168822794 : n ≤ 168978589
  · exact covered_168822794 (by omega) h168822794
  exact covered_168978590 (by omega) hhi
