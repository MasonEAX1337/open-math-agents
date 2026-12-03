import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

/-!
# Prime windows from 201,714,028 through 207,436,312
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_201714028 {n : ℕ} (hlo : 201714028 ≤ n) (hhi : n ≤ 201884284) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 201884284 [6, 10, 18, 2, 4, 44, 0, 14, 10, 34, 24, 28, 22, 0, 0, 10, 12, 2, 54, 52, 6, 20, 58, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_201884285 {n : ℕ} (hlo : 201884285 ≤ n) (hhi : n ≤ 202054672) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 202054672 [2, 70, 24, 16, 24, 6, 4, 16, 4, 4, 8, 4, 0, 18, 24, 12, 4, 12, 8, 10, 0, 46, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_202054673 {n : ℕ} (hlo : 202054673 ≤ n) (hhi : n ≤ 202225084) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 202225084 [4, 0, 10, 8, 0, 58, 28, 42, 4, 14, 6, 52, 8, 2, 4, 2, 0, 0, 34, 50, 64, 16, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_202225085 {n : ℕ} (hlo : 202225085 ≤ n) (hhi : n ≤ 202395627) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 202395627 [8, 14, 8, 4, 0, 6, 16, 4, 22, 16, 20, 40, 10, 0, 32, 0, 10, 2, 22, 44, 30, 0, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_202395628 {n : ℕ} (hlo : 202395628 ≤ n) (hhi : n ≤ 202566180) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 202566180 [12, 50, 20, 46, 0, 30, 20, 0, 8, 0, 32, 0, 20, 8, 12, 18, 22, 0, 14, 42, 10, 32, 34, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_202566181 {n : ℕ} (hlo : 202566181 ≤ n) (hhi : n ≤ 202736845) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 202736845 [14, 20, 14, 2, 20, 4, 16, 14, 4, 0, 4, 20, 24, 16, 0, 68, 0, 24, 12, 16, 20, 0, 10, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_202736846 {n : ℕ} (hlo : 202736846 ≤ n) (hhi : n ≤ 202907608) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 202907608 [20, 8, 10, 26, 8, 8, 4, 24, 8, 22, 58, 6, 8, 42, 0, 0, 12, 26, 0, 6, 4, 2, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_202907609 {n : ℕ} (hlo : 202907609 ≤ n) (hhi : n ≤ 203078449) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 203078449 [70, 6, 22, 0, 16, 14, 0, 8, 0, 4, 2, 6, 4, 4, 20, 18, 12, 22, 24, 20, 0, 8, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_203078450 {n : ℕ} (hlo : 203078450 ≤ n) (hhi : n ≤ 203249289) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 203249289 [2, 2, 20, 10, 6, 4, 58, 40, 10, 4, 34, 6, 20, 2, 12, 4, 38, 16, 60, 20, 28, 32, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_203249290 {n : ℕ} (hlo : 203249290 ≤ n) (hhi : n ≤ 203420175) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 203420175 [72, 2, 34, 38, 18, 30, 14, 6, 26, 40, 10, 0, 2, 0, 0, 2, 12, 22, 14, 4, 18, 34, 20, 74] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_203420176 {n : ℕ} (hlo : 203420176 ≤ n) (hhi : n ≤ 203591146) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 203591146 [24, 2, 2, 4, 2, 86, 12, 10, 10, 8, 6, 10, 2, 38, 34, 6, 24, 74, 18, 42, 4, 2, 20, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_203591147 {n : ℕ} (hlo : 203591147 ≤ n) (hhi : n ≤ 203762268) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 203762268 [4, 2, 0, 28, 2, 10, 4, 8, 22, 0, 32, 48, 8, 14, 58, 8, 6, 12, 18, 10, 0, 4, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_203762269 {n : ℕ} (hlo : 203762269 ≤ n) (hhi : n ≤ 203933491) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 203933491 [8, 6, 8, 16, 12, 36, 4, 2, 28, 4, 34, 40, 0, 4, 0, 12, 14, 4, 0, 14, 0, 0, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_203933492 {n : ℕ} (hlo : 203933492 ≤ n) (hhi : n ≤ 204104674) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 204104674 [22, 20, 2, 26, 38, 26, 6, 74, 16, 22, 12, 22, 4, 10, 2, 52, 0, 18, 6, 8, 28, 16, 20, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_204104675 {n : ℕ} (hlo : 204104675 ≤ n) (hhi : n ≤ 204276001) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 204276001 [22, 24, 8, 10, 6, 12, 16, 40, 4, 8, 24, 4, 2, 14, 10, 0, 12, 6, 2, 24, 12, 8, 6, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_204276002 {n : ℕ} (hlo : 204276002 ≤ n) (hhi : n ≤ 204447370) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 204447370 [4, 24, 4, 12, 58, 40, 2, 0, 22, 14, 4, 6, 46, 6, 10, 8, 6, 40, 0, 14, 12, 18, 40, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_204447371 {n : ℕ} (hlo : 204447371 ≤ n) (hhi : n ≤ 204618783) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 204618783 [22, 18, 32, 50, 2, 0, 2, 40, 24, 2, 12, 4, 10, 4, 6, 18, 0, 2, 52, 42, 54, 8, 26, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_204618784 {n : ℕ} (hlo : 204618784 ≤ n) (hhi : n ≤ 204790317) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 204790317 [20, 0, 2, 2, 20, 6, 34, 44, 12, 34, 2, 12, 40, 4, 0, 0, 4, 8, 52, 30, 0, 0, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_204790318 {n : ℕ} (hlo : 204790318 ≤ n) (hhi : n ≤ 204961777) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 204961777 [6, 40, 14, 18, 4, 30, 4, 24, 16, 22, 4, 46, 28, 2, 14, 16, 8, 12, 22, 102, 164, 16, 20, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_204961778 {n : ℕ} (hlo : 204961778 ≤ n) (hhi : n ≤ 205133472) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 205133472 [88, 14, 32, 6, 8, 4, 2, 0, 2, 6, 2, 12, 8, 0, 22, 6, 20, 28, 2, 4, 0, 18, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_205133473 {n : ℕ} (hlo : 205133473 ≤ n) (hhi : n ≤ 205305204) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 205305204 [14, 2, 14, 6, 64, 2, 20, 46, 4, 18, 22, 28, 16, 26, 18, 8, 12, 4, 0, 6, 0, 18, 22, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_205305205 {n : ℕ} (hlo : 205305205 ≤ n) (hhi : n ≤ 205477038) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 205477038 [36, 10, 0, 2, 2, 16, 2, 6, 14, 18, 2, 4, 24, 16, 4, 18, 0, 6, 12, 50, 30, 12, 0, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_205477039 {n : ℕ} (hlo : 205477039 ≤ n) (hhi : n ≤ 205648866) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 205648866 [68, 2, 18, 10, 0, 20, 24, 14, 36, 10, 16, 26, 0, 16, 12, 36, 0, 10, 24, 12, 68, 22, 28, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_205648867 {n : ℕ} (hlo : 205648867 ≤ n) (hhi : n ≤ 205820872) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 205820872 [6, 2, 16, 24, 16, 2, 4, 14, 4, 4, 10, 16, 0, 20, 0, 8, 0, 54, 6, 12, 42, 0, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_205820873 {n : ℕ} (hlo : 205820873 ≤ n) (hhi : n ≤ 205992891) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 205992891 [2, 10, 0, 40, 32, 72, 30, 2, 6, 4, 10, 20, 0, 20, 12, 8, 4, 0, 2, 0, 4, 62, 36, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_205992892 {n : ℕ} (hlo : 205992892 ≤ n) (hhi : n ≤ 206165011) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 206165011 [12, 28, 8, 108, 4, 2, 4, 8, 6, 4, 8, 4, 0, 2, 54, 18, 8, 4, 8, 18, 0, 6, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_206165012 {n : ℕ} (hlo : 206165012 ≤ n) (hhi : n ≤ 206337148) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 206337148 [20, 14, 2, 58, 6, 22, 2, 10, 16, 12, 10, 14, 24, 16, 6, 22, 44, 46, 2, 6, 36, 4, 26, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_206337149 {n : ℕ} (hlo : 206337149 ≤ n) (hhi : n ≤ 206509351) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 206509351 [8, 26, 2, 16, 18, 44, 42, 8, 6, 2, 6, 44, 4, 6, 28, 12, 18, 32, 12, 4, 2, 54, 0, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_206509352 {n : ℕ} (hlo : 206509352 ≤ n) (hhi : n ≤ 206681647) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 206681647 [2, 20, 2, 8, 22, 86, 8, 24, 4, 32, 6, 2, 28, 42, 24, 4, 0, 24, 14, 6, 0, 28, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_206681648 {n : ℕ} (hlo : 206681648 ≤ n) (hhi : n ≤ 206853972) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 206853972 [8, 26, 26, 20, 8, 4, 2, 40, 24, 10, 8, 0, 58, 2, 2, 18, 4, 30, 24, 12, 30, 96, 14, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_206853973 {n : ℕ} (hlo : 206853973 ≤ n) (hhi : n ≤ 207026478) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 207026478 [32, 0, 4, 18, 8, 4, 22, 8, 10, 6, 2, 24, 8, 0, 4, 18, 8, 12, 16, 8, 4, 44, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_207026479 {n : ℕ} (hlo : 207026479 ≤ n) (hhi : n ≤ 207198991) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 207198991 [8, 2, 6, 8, 10, 12, 42, 22, 22, 26, 42, 8, 42, 14, 6, 8, 4, 24, 14, 24, 4, 0, 20, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_207198992 {n : ℕ} (hlo : 207198992 ≤ n) (hhi : n ≤ 207371535) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 207371535 [4, 18, 10, 12, 2, 16, 28, 38, 30, 124, 10, 10, 10, 26, 18, 38, 0, 12, 10, 18, 30, 6, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_207371536 {n : ℕ} (hlo : 207371536 ≤ n) (hhi : n ≤ 207436312) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 207436312 [12, 22, 2, 0, 2, 2, 12, 10, 10] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro n hlo hhi
  by_cases h201714028 : n ≤ 201884284
  · exact covered_201714028 (by omega) h201714028
  by_cases h201884285 : n ≤ 202054672
  · exact covered_201884285 (by omega) h201884285
  by_cases h202054673 : n ≤ 202225084
  · exact covered_202054673 (by omega) h202054673
  by_cases h202225085 : n ≤ 202395627
  · exact covered_202225085 (by omega) h202225085
  by_cases h202395628 : n ≤ 202566180
  · exact covered_202395628 (by omega) h202395628
  by_cases h202566181 : n ≤ 202736845
  · exact covered_202566181 (by omega) h202566181
  by_cases h202736846 : n ≤ 202907608
  · exact covered_202736846 (by omega) h202736846
  by_cases h202907609 : n ≤ 203078449
  · exact covered_202907609 (by omega) h202907609
  by_cases h203078450 : n ≤ 203249289
  · exact covered_203078450 (by omega) h203078450
  by_cases h203249290 : n ≤ 203420175
  · exact covered_203249290 (by omega) h203249290
  by_cases h203420176 : n ≤ 203591146
  · exact covered_203420176 (by omega) h203420176
  by_cases h203591147 : n ≤ 203762268
  · exact covered_203591147 (by omega) h203591147
  by_cases h203762269 : n ≤ 203933491
  · exact covered_203762269 (by omega) h203762269
  by_cases h203933492 : n ≤ 204104674
  · exact covered_203933492 (by omega) h203933492
  by_cases h204104675 : n ≤ 204276001
  · exact covered_204104675 (by omega) h204104675
  by_cases h204276002 : n ≤ 204447370
  · exact covered_204276002 (by omega) h204276002
  by_cases h204447371 : n ≤ 204618783
  · exact covered_204447371 (by omega) h204447371
  by_cases h204618784 : n ≤ 204790317
  · exact covered_204618784 (by omega) h204618784
  by_cases h204790318 : n ≤ 204961777
  · exact covered_204790318 (by omega) h204790318
  by_cases h204961778 : n ≤ 205133472
  · exact covered_204961778 (by omega) h204961778
  by_cases h205133473 : n ≤ 205305204
  · exact covered_205133473 (by omega) h205133473
  by_cases h205305205 : n ≤ 205477038
  · exact covered_205305205 (by omega) h205305205
  by_cases h205477039 : n ≤ 205648866
  · exact covered_205477039 (by omega) h205477039
  by_cases h205648867 : n ≤ 205820872
  · exact covered_205648867 (by omega) h205648867
  by_cases h205820873 : n ≤ 205992891
  · exact covered_205820873 (by omega) h205820873
  by_cases h205992892 : n ≤ 206165011
  · exact covered_205992892 (by omega) h205992892
  by_cases h206165012 : n ≤ 206337148
  · exact covered_206165012 (by omega) h206165012
  by_cases h206337149 : n ≤ 206509351
  · exact covered_206337149 (by omega) h206337149
  by_cases h206509352 : n ≤ 206681647
  · exact covered_206509352 (by omega) h206509352
  by_cases h206681648 : n ≤ 206853972
  · exact covered_206681648 (by omega) h206681648
  by_cases h206853973 : n ≤ 207026478
  · exact covered_206853973 (by omega) h206853973
  by_cases h207026479 : n ≤ 207198991
  · exact covered_207026479 (by omega) h207026479
  by_cases h207198992 : n ≤ 207371535
  · exact covered_207198992 (by omega) h207198992
  exact covered_207371536 (by omega) hhi
