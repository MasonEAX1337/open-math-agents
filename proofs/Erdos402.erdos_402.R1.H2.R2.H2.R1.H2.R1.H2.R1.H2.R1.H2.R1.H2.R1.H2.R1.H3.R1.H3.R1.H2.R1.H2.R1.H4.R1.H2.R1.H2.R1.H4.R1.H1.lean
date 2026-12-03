import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1

/-!
# Prime windows from 458,379,281 through 466,987,436
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_458379281 {n : ℕ} (hlo : 458379281 ≤ n) (hhi : n ≤ 458636023) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 458636023 [10, 10, 82, 2, 22, 36, 38, 4, 6, 30, 44, 0, 18, 4, 30, 8, 0, 2, 8, 8, 4, 30, 22, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_458636024 {n : ℕ} (hlo : 458636024 ≤ n) (hhi : n ≤ 458892886) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 458892886 [14, 12, 10, 2, 10, 12, 2, 18, 4, 30, 6, 2, 18, 12, 4, 36, 46, 6, 16, 0, 16, 6, 52, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_458892887 {n : ℕ} (hlo : 458892887 ≤ n) (hhi : n ≤ 459149788) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 459149788 [10, 16, 14, 4, 18, 4, 14, 10, 18, 14, 18, 24, 6, 16, 20, 16, 44, 2, 46, 14, 48, 22, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_459149789 {n : ℕ} (hlo : 459149789 ≤ n) (hhi : n ≤ 459406733) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 459406733 [28, 8, 22, 10, 66, 14, 12, 34, 24, 42, 10, 26, 4, 12, 6, 14, 6, 20, 14, 44, 16, 26, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_459406734 {n : ℕ} (hlo : 459406734 ≤ n) (hhi : n ≤ 459663824) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 459663824 [16, 24, 2, 30, 50, 34, 6, 38, 24, 12, 8, 16, 6, 12, 6, 2, 26, 8, 0, 4, 8, 2, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_459663825 {n : ℕ} (hlo : 459663825 ≤ n) (hhi : n ≤ 459921020) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 459921020 [10, 34, 6, 8, 12, 2, 30, 10, 6, 4, 12, 2, 4, 14, 28, 0, 22, 6, 16, 6, 2, 16, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_459921021 {n : ℕ} (hlo : 459921021 ≤ n) (hhi : n ≤ 460178222) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 460178222 [18, 4, 38, 28, 4, 36, 2, 60, 6, 72, 0, 0, 22, 14, 4, 12, 10, 2, 0, 10, 2, 8, 36, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_460178223 {n : ℕ} (hlo : 460178223 ≤ n) (hhi : n ≤ 460435400) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 460435400 [76, 0, 26, 34, 4, 118, 30, 4, 0, 4, 12, 6, 20, 4, 38, 34, 58, 0, 16, 12, 26, 4, 48, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_460435401 {n : ℕ} (hlo : 460435401 ≤ n) (hhi : n ≤ 460692761) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 460692761 [0, 8, 4, 10, 10, 12, 8, 6, 22, 14, 10, 44, 6, 0, 12, 42, 32, 42, 14, 4, 44, 0, 14, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_460692762 {n : ℕ} (hlo : 460692762 ≤ n) (hhi : n ≤ 460950236) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 460950236 [0, 26, 6, 26, 6, 16, 10, 22, 4, 26, 0, 16, 18, 0, 6, 6, 8, 32, 2, 16, 6, 16, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_460950237 {n : ℕ} (hlo : 460950237 ≤ n) (hhi : n ≤ 461207752) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 461207752 [12, 34, 4, 10, 4, 8, 30, 2, 78, 6, 2, 0, 16, 6, 0, 6, 36, 4, 6, 14, 26, 26, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_461207753 {n : ℕ} (hlo : 461207753 ≤ n) (hhi : n ≤ 461465302) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 461465302 [2, 10, 76, 0, 16, 44, 46, 28, 4, 32, 10, 8, 4, 0, 12, 0, 0, 2, 28, 26, 20, 2, 20, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_461465303 {n : ℕ} (hlo : 461465303 ≤ n) (hhi : n ≤ 461722905) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 461722905 [22, 34, 16, 2, 4, 16, 22, 0, 4, 16, 36, 14, 12, 18, 6, 10, 42, 40, 30, 16, 74, 2, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_461722906 {n : ℕ} (hlo : 461722906 ≤ n) (hhi : n ≤ 461980653) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 461980653 [18, 16, 0, 14, 52, 10, 58, 16, 0, 12, 36, 4, 0, 8, 6, 4, 20, 0, 14, 2, 4, 6, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_461980654 {n : ℕ} (hlo : 461980654 ≤ n) (hhi : n ≤ 462238338) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 462238338 [44, 16, 22, 4, 62, 12, 14, 48, 10, 0, 12, 24, 36, 24, 28, 8, 6, 72, 10, 0, 20, 76, 18, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_462238339 {n : ℕ} (hlo : 462238339 ≤ n) (hhi : n ≤ 462496249) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 462496249 [8, 4, 26, 12, 2, 12, 2, 12, 26, 2, 24, 12, 24, 0, 4, 2, 10, 22, 12, 20, 2, 10, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_462496250 {n : ℕ} (hlo : 462496250 ≤ n) (hhi : n ≤ 462754192) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 462754192 [16, 4, 2, 4, 4, 0, 10, 26, 16, 32, 0, 22, 48, 2, 28, 8, 4, 8, 26, 70, 2, 12, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_462754193 {n : ℕ} (hlo : 462754193 ≤ n) (hhi : n ≤ 463012243) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 463012243 [2, 34, 6, 2, 6, 8, 22, 16, 10, 24, 0, 2, 22, 0, 0, 6, 8, 56, 6, 40, 0, 2, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_463012244 {n : ℕ} (hlo : 463012244 ≤ n) (hhi : n ≤ 463270263) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 463270263 [26, 24, 56, 10, 48, 26, 4, 0, 10, 16, 2, 22, 38, 46, 20, 6, 10, 14, 10, 30, 52, 0, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_463270264 {n : ℕ} (hlo : 463270264 ≤ n) (hhi : n ≤ 463528434) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 463528434 [14, 8, 0, 4, 4, 8, 42, 8, 4, 8, 0, 22, 14, 0, 0, 18, 18, 14, 86, 8, 2, 20, 20, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_463528435 {n : ℕ} (hlo : 463528435 ≤ n) (hhi : n ≤ 463786588) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 463786588 [20, 14, 16, 46, 18, 32, 34, 16, 28, 2, 0, 10, 6, 14, 0, 30, 64, 20, 20, 2, 70, 2, 20, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_463786589 {n : ℕ} (hlo : 463786589 ≤ n) (hhi : n ≤ 464044840) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 464044840 [38, 6, 8, 18, 40, 40, 14, 12, 2, 0, 0, 0, 12, 38, 10, 20, 24, 2, 24, 10, 0, 44, 20, 74] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_464044841 {n : ℕ} (hlo : 464044841 ≤ n) (hhi : n ≤ 464303127) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 464303127 [58, 20, 4, 10, 106, 6, 22, 4, 2, 0, 92, 30, 4, 6, 2, 28, 8, 0, 22, 18, 28, 30, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_464303128 {n : ℕ} (hlo : 464303128 ≤ n) (hhi : n ≤ 464561458) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 464561458 [62, 46, 4, 10, 4, 22, 14, 34, 10, 14, 10, 14, 16, 12, 8, 6, 52, 20, 22, 44, 74, 36, 32, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_464561459 {n : ℕ} (hlo : 464561459 ≤ n) (hhi : n ≤ 464819944) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 464819944 [20, 0, 8, 30, 16, 16, 46, 10, 38, 12, 2, 12, 10, 12, 14, 12, 28, 20, 20, 2, 10, 2, 0, 80] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_464819945 {n : ℕ} (hlo : 464819945 ≤ n) (hhi : n ≤ 465078493) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 465078493 [8, 34, 34, 0, 20, 10, 6, 22, 8, 26, 18, 22, 50, 10, 0, 2, 10, 44, 16, 32, 26, 6, 20, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_465078494 {n : ℕ} (hlo : 465078494 ≤ n) (hhi : n ≤ 465337096) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 465337096 [10, 22, 22, 8, 10, 48, 26, 24, 50, 2, 18, 10, 30, 8, 40, 2, 10, 32, 22, 2, 60, 8, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_465337097 {n : ℕ} (hlo : 465337097 ≤ n) (hhi : n ≤ 465595797) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 465595797 [4, 34, 34, 2, 6, 16, 22, 20, 88, 24, 6, 8, 6, 6, 6, 18, 10, 8, 2, 26, 22, 24, 8, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_465595798 {n : ℕ} (hlo : 465595798 ≤ n) (hhi : n ≤ 465854557) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 465854557 [24, 4, 18, 8, 12, 20, 70, 0, 26, 8, 16, 14, 6, 6, 6, 22, 30, 4, 2, 0, 2, 22, 12, 116] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_465854558 {n : ℕ} (hlo : 465854558 ≤ n) (hhi : n ≤ 466113354) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 466113354 [28, 10, 52, 2, 0, 26, 30, 26, 12, 54, 6, 0, 0, 18, 6, 0, 64, 44, 32, 16, 0, 44, 14, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_466113355 {n : ℕ} (hlo : 466113355 ≤ n) (hhi : n ≤ 466372294) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 466372294 [2, 68, 22, 10, 28, 12, 28, 22, 4, 30, 16, 14, 28, 0, 8, 10, 12, 2, 2, 10, 6, 14, 2, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_466372295 {n : ℕ} (hlo : 466372295 ≤ n) (hhi : n ≤ 466631251) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 466631251 [22, 8, 22, 30, 32, 18, 16, 28, 8, 8, 64, 6, 12, 2, 6, 24, 30, 30, 22, 2, 8, 68, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_466631252 {n : ℕ} (hlo : 466631252 ≤ n) (hhi : n ≤ 466890238) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 466890238 [46, 4, 20, 12, 4, 28, 2, 6, 14, 18, 20, 18, 16, 18, 108, 12, 44, 24, 32, 14, 22, 32, 48, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_466890239 {n : ℕ} (hlo : 466890239 ≤ n) (hhi : n ≤ 466987436) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 466987436 [20, 18, 16, 10, 4, 2, 16, 10, 0] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hlo hhi
  by_cases h458379281 : n ≤ 458636023
  · exact covered_458379281 (by omega) h458379281
  by_cases h458636024 : n ≤ 458892886
  · exact covered_458636024 (by omega) h458636024
  by_cases h458892887 : n ≤ 459149788
  · exact covered_458892887 (by omega) h458892887
  by_cases h459149789 : n ≤ 459406733
  · exact covered_459149789 (by omega) h459149789
  by_cases h459406734 : n ≤ 459663824
  · exact covered_459406734 (by omega) h459406734
  by_cases h459663825 : n ≤ 459921020
  · exact covered_459663825 (by omega) h459663825
  by_cases h459921021 : n ≤ 460178222
  · exact covered_459921021 (by omega) h459921021
  by_cases h460178223 : n ≤ 460435400
  · exact covered_460178223 (by omega) h460178223
  by_cases h460435401 : n ≤ 460692761
  · exact covered_460435401 (by omega) h460435401
  by_cases h460692762 : n ≤ 460950236
  · exact covered_460692762 (by omega) h460692762
  by_cases h460950237 : n ≤ 461207752
  · exact covered_460950237 (by omega) h460950237
  by_cases h461207753 : n ≤ 461465302
  · exact covered_461207753 (by omega) h461207753
  by_cases h461465303 : n ≤ 461722905
  · exact covered_461465303 (by omega) h461465303
  by_cases h461722906 : n ≤ 461980653
  · exact covered_461722906 (by omega) h461722906
  by_cases h461980654 : n ≤ 462238338
  · exact covered_461980654 (by omega) h461980654
  by_cases h462238339 : n ≤ 462496249
  · exact covered_462238339 (by omega) h462238339
  by_cases h462496250 : n ≤ 462754192
  · exact covered_462496250 (by omega) h462496250
  by_cases h462754193 : n ≤ 463012243
  · exact covered_462754193 (by omega) h462754193
  by_cases h463012244 : n ≤ 463270263
  · exact covered_463012244 (by omega) h463012244
  by_cases h463270264 : n ≤ 463528434
  · exact covered_463270264 (by omega) h463270264
  by_cases h463528435 : n ≤ 463786588
  · exact covered_463528435 (by omega) h463528435
  by_cases h463786589 : n ≤ 464044840
  · exact covered_463786589 (by omega) h463786589
  by_cases h464044841 : n ≤ 464303127
  · exact covered_464044841 (by omega) h464044841
  by_cases h464303128 : n ≤ 464561458
  · exact covered_464303128 (by omega) h464303128
  by_cases h464561459 : n ≤ 464819944
  · exact covered_464561459 (by omega) h464561459
  by_cases h464819945 : n ≤ 465078493
  · exact covered_464819945 (by omega) h464819945
  by_cases h465078494 : n ≤ 465337096
  · exact covered_465078494 (by omega) h465078494
  by_cases h465337097 : n ≤ 465595797
  · exact covered_465337097 (by omega) h465337097
  by_cases h465595798 : n ≤ 465854557
  · exact covered_465595798 (by omega) h465595798
  by_cases h465854558 : n ≤ 466113354
  · exact covered_465854558 (by omega) h465854558
  by_cases h466113355 : n ≤ 466372294
  · exact covered_466113355 (by omega) h466113355
  by_cases h466372295 : n ≤ 466631251
  · exact covered_466372295 (by omega) h466372295
  by_cases h466631252 : n ≤ 466890238
  · exact covered_466631252 (by omega) h466631252
  exact covered_466890239 (by omega) hhi
