import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-!
# Prime windows from 346,210,580 through 353,696,213
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_346210580 {n : ℕ} (hlo : 346210580 ≤ n) (hhi : n ≤ 346433772) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 346433772 [8, 8, 2, 8, 16, 26, 4, 10, 10, 0, 8, 0, 28, 18, 46, 6, 8, 18, 0, 4, 0, 16, 0, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_346433773 {n : ℕ} (hlo : 346433773 ≤ n) (hhi : n ≤ 346656988) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 346656988 [26, 6, 8, 10, 14, 2, 16, 4, 12, 10, 10, 22, 22, 36, 46, 0, 50, 6, 0, 22, 12, 16, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_346656989 {n : ℕ} (hlo : 346656989 ≤ n) (hhi : n ≤ 346880269) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 346880269 [8, 20, 8, 22, 12, 16, 6, 8, 16, 24, 20, 18, 28, 70, 2, 16, 8, 18, 4, 18, 26, 6, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_346880270 {n : ℕ} (hlo : 346880270 ≤ n) (hhi : n ≤ 347103630) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 347103630 [40, 8, 20, 0, 14, 10, 4, 24, 8, 22, 4, 54, 20, 8, 12, 10, 32, 0, 10, 54, 0, 2, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_347103631 {n : ℕ} (hlo : 347103631 ≤ n) (hhi : n ≤ 347326969) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 347326969 [8, 42, 26, 32, 50, 58, 4, 10, 16, 0, 56, 24, 38, 6, 6, 12, 36, 56, 16, 8, 34, 10, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_347326970 {n : ℕ} (hlo : 347326970 ≤ n) (hhi : n ≤ 347550460) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 347550460 [8, 26, 68, 4, 24, 24, 20, 10, 6, 4, 8, 18, 8, 2, 12, 46, 8, 12, 48, 10, 12, 4, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_347550461 {n : ℕ} (hlo : 347550461 ≤ n) (hhi : n ≤ 347773986) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 347773986 [10, 6, 4, 32, 18, 66, 20, 42, 10, 32, 10, 10, 52, 0, 30, 24, 8, 22, 6, 2, 24, 2, 42, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_347773987 {n : ℕ} (hlo : 347773987 ≤ n) (hhi : n ≤ 347997667) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 347997667 [0, 22, 2, 0, 10, 20, 0, 22, 16, 44, 22, 0, 28, 18, 12, 6, 0, 0, 24, 0, 36, 2, 26, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_347997668 {n : ℕ} (hlo : 347997668 ≤ n) (hhi : n ≤ 348221320) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 348221320 [58, 2, 14, 0, 62, 12, 20, 42, 4, 2, 24, 34, 26, 26, 0, 24, 10, 12, 2, 6, 6, 2, 6, 116] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_348221321 {n : ℕ} (hlo : 348221321 ≤ n) (hhi : n ≤ 348445128) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 348445128 [22, 2, 42, 4, 18, 6, 4, 10, 10, 50, 6, 2, 6, 4, 8, 4, 26, 64, 12, 0, 12, 22, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_348445129 {n : ℕ} (hlo : 348445129 ≤ n) (hhi : n ≤ 348668937) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 348668937 [48, 26, 40, 104, 48, 0, 52, 14, 16, 0, 10, 4, 40, 12, 10, 24, 0, 8, 4, 0, 6, 14, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_348668938 {n : ℕ} (hlo : 348668938 ≤ n) (hhi : n ≤ 348892918) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 348892918 [6, 22, 8, 0, 2, 10, 6, 52, 10, 14, 0, 4, 4, 16, 0, 20, 10, 12, 2, 34, 0, 8, 16, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_348892919 {n : ℕ} (hlo : 348892919 ≤ n) (hhi : n ≤ 349116919) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 349116919 [4, 30, 10, 54, 8, 4, 4, 22, 6, 28, 16, 8, 18, 4, 6, 30, 14, 64, 26, 4, 12, 8, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_349116920 {n : ℕ} (hlo : 349116920 ≤ n) (hhi : n ≤ 349340985) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 349340985 [10, 14, 6, 8, 28, 22, 40, 10, 10, 16, 38, 0, 2, 0, 20, 24, 42, 18, 0, 36, 34, 20, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_349340986 {n : ℕ} (hlo : 349340986 ≤ n) (hhi : n ≤ 349565109) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 349565109 [24, 8, 26, 2, 8, 42, 4, 20, 54, 4, 40, 16, 2, 26, 0, 6, 22, 0, 2, 30, 6, 36, 44, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_349565110 {n : ℕ} (hlo : 349565110 ≤ n) (hhi : n ≤ 349789327) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 349789327 [66, 10, 32, 26, 18, 28, 4, 16, 0, 4, 8, 0, 20, 20, 46, 20, 4, 0, 2, 18, 12, 24, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_349789328 {n : ℕ} (hlo : 349789328 ≤ n) (hhi : n ≤ 350013604) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 350013604 [38, 2, 4, 2, 8, 16, 22, 8, 22, 46, 6, 2, 10, 30, 20, 24, 34, 8, 46, 14, 30, 8, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_350013605 {n : ℕ} (hlo : 350013605 ≤ n) (hhi : n ≤ 350238006) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 350238006 [10, 6, 32, 10, 24, 0, 4, 10, 8, 4, 16, 60, 14, 0, 18, 12, 14, 4, 12, 2, 16, 4, 20, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_350238007 {n : ℕ} (hlo : 350238007 ≤ n) (hhi : n ≤ 350462505) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 350462505 [26, 2, 8, 2, 12, 12, 2, 6, 2, 6, 10, 14, 60, 0, 6, 22, 20, 4, 0, 0, 14, 6, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_350462506 {n : ℕ} (hlo : 350462506 ≤ n) (hhi : n ≤ 350686945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 350686945 [2, 8, 6, 8, 28, 28, 10, 22, 20, 10, 28, 54, 14, 6, 30, 14, 10, 6, 20, 0, 72, 50, 72, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_350686946 {n : ℕ} (hlo : 350686946 ≤ n) (hhi : n ≤ 350911455) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 350911455 [14, 44, 16, 42, 14, 12, 4, 16, 34, 16, 14, 24, 52, 12, 22, 6, 0, 60, 44, 28, 14, 12, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_350911456 {n : ℕ} (hlo : 350911456 ≤ n) (hhi : n ≤ 351136131) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 351136131 [12, 26, 2, 2, 16, 4, 20, 4, 12, 28, 14, 10, 16, 6, 0, 30, 18, 6, 14, 18, 0, 18, 14, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_351136132 {n : ℕ} (hlo : 351136132 ≤ n) (hhi : n ≤ 351360882) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 351360882 [6, 8, 8, 4, 8, 32, 4, 10, 22, 24, 20, 18, 8, 0, 14, 22, 0, 12, 26, 28, 6, 8, 28, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_351360883 {n : ℕ} (hlo : 351360883 ≤ n) (hhi : n ≤ 351585600) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 351585600 [2, 8, 30, 26, 16, 26, 76, 30, 10, 74, 30, 4, 20, 12, 12, 24, 2, 22, 32, 4, 14, 0, 64, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_351585601 {n : ℕ} (hlo : 351585601 ≤ n) (hhi : n ≤ 351810472) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 351810472 [32, 2, 12, 14, 50, 10, 0, 28, 10, 20, 24, 8, 22, 6, 14, 10, 2, 0, 30, 0, 4, 22, 54, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_351810473 {n : ℕ} (hlo : 351810473 ≤ n) (hhi : n ≤ 352035418) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 352035418 [2, 10, 6, 14, 26, 6, 10, 44, 10, 12, 34, 22, 8, 44, 12, 6, 0, 4, 42, 6, 14, 26, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_352035419 {n : ℕ} (hlo : 352035419 ≤ n) (hhi : n ≤ 352260325) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 352260325 [34, 8, 0, 46, 14, 34, 20, 24, 74, 12, 10, 22, 44, 20, 64, 8, 16, 8, 18, 70, 6, 10, 30, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_352260326 {n : ℕ} (hlo : 352260326 ≤ n) (hhi : n ≤ 352485426) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 352485426 [14, 14, 20, 2, 2, 22, 10, 0, 68, 0, 22, 14, 10, 2, 16, 12, 2, 58, 14, 0, 30, 2, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_352485427 {n : ℕ} (hlo : 352485427 ≤ n) (hhi : n ≤ 352710550) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 352710550 [42, 26, 64, 26, 2, 8, 12, 20, 28, 18, 32, 18, 8, 6, 30, 0, 8, 4, 32, 0, 24, 6, 10, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_352710551 {n : ℕ} (hlo : 352710551 ≤ n) (hhi : n ≤ 352935702) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 352935702 [4, 0, 8, 2, 76, 56, 84, 32, 22, 42, 10, 10, 2, 8, 16, 8, 12, 6, 36, 30, 18, 12, 32, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_352935703 {n : ℕ} (hlo : 352935703 ≤ n) (hhi : n ≤ 353160925) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 353160925 [24, 32, 14, 32, 2, 24, 8, 30, 128, 40, 34, 30, 8, 2, 6, 16, 8, 10, 38, 22, 2, 6, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_353160926 {n : ℕ} (hlo : 353160926 ≤ n) (hhi : n ≤ 353386179) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 353386179 [52, 6, 8, 8, 14, 22, 28, 28, 16, 34, 24, 22, 2, 50, 24, 0, 52, 24, 6, 0, 96, 44, 40, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_353386180 {n : ℕ} (hlo : 353386180 ≤ n) (hhi : n ≤ 353611656) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 353611656 [38, 0, 8, 14, 2, 16, 12, 4, 4, 22, 34, 8, 6, 10, 12, 50, 10, 14, 16, 6, 0, 8, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_353611657 {n : ℕ} (hlo : 353611657 ≤ n) (hhi : n ≤ 353696213) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 353696213 [36, 14, 16, 6, 2, 28, 18, 8, 22] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro n hlo hhi
  by_cases h346210580 : n ≤ 346433772
  · exact covered_346210580 (by omega) h346210580
  by_cases h346433773 : n ≤ 346656988
  · exact covered_346433773 (by omega) h346433773
  by_cases h346656989 : n ≤ 346880269
  · exact covered_346656989 (by omega) h346656989
  by_cases h346880270 : n ≤ 347103630
  · exact covered_346880270 (by omega) h346880270
  by_cases h347103631 : n ≤ 347326969
  · exact covered_347103631 (by omega) h347103631
  by_cases h347326970 : n ≤ 347550460
  · exact covered_347326970 (by omega) h347326970
  by_cases h347550461 : n ≤ 347773986
  · exact covered_347550461 (by omega) h347550461
  by_cases h347773987 : n ≤ 347997667
  · exact covered_347773987 (by omega) h347773987
  by_cases h347997668 : n ≤ 348221320
  · exact covered_347997668 (by omega) h347997668
  by_cases h348221321 : n ≤ 348445128
  · exact covered_348221321 (by omega) h348221321
  by_cases h348445129 : n ≤ 348668937
  · exact covered_348445129 (by omega) h348445129
  by_cases h348668938 : n ≤ 348892918
  · exact covered_348668938 (by omega) h348668938
  by_cases h348892919 : n ≤ 349116919
  · exact covered_348892919 (by omega) h348892919
  by_cases h349116920 : n ≤ 349340985
  · exact covered_349116920 (by omega) h349116920
  by_cases h349340986 : n ≤ 349565109
  · exact covered_349340986 (by omega) h349340986
  by_cases h349565110 : n ≤ 349789327
  · exact covered_349565110 (by omega) h349565110
  by_cases h349789328 : n ≤ 350013604
  · exact covered_349789328 (by omega) h349789328
  by_cases h350013605 : n ≤ 350238006
  · exact covered_350013605 (by omega) h350013605
  by_cases h350238007 : n ≤ 350462505
  · exact covered_350238007 (by omega) h350238007
  by_cases h350462506 : n ≤ 350686945
  · exact covered_350462506 (by omega) h350462506
  by_cases h350686946 : n ≤ 350911455
  · exact covered_350686946 (by omega) h350686946
  by_cases h350911456 : n ≤ 351136131
  · exact covered_350911456 (by omega) h350911456
  by_cases h351136132 : n ≤ 351360882
  · exact covered_351136132 (by omega) h351136132
  by_cases h351360883 : n ≤ 351585600
  · exact covered_351360883 (by omega) h351360883
  by_cases h351585601 : n ≤ 351810472
  · exact covered_351585601 (by omega) h351585601
  by_cases h351810473 : n ≤ 352035418
  · exact covered_351810473 (by omega) h351810473
  by_cases h352035419 : n ≤ 352260325
  · exact covered_352035419 (by omega) h352035419
  by_cases h352260326 : n ≤ 352485426
  · exact covered_352260326 (by omega) h352260326
  by_cases h352485427 : n ≤ 352710550
  · exact covered_352485427 (by omega) h352485427
  by_cases h352710551 : n ≤ 352935702
  · exact covered_352710551 (by omega) h352710551
  by_cases h352935703 : n ≤ 353160925
  · exact covered_352935703 (by omega) h352935703
  by_cases h353160926 : n ≤ 353386179
  · exact covered_353160926 (by omega) h353160926
  by_cases h353386180 : n ≤ 353611656
  · exact covered_353386180 (by omega) h353386180
  exact covered_353611657 (by omega) hhi
