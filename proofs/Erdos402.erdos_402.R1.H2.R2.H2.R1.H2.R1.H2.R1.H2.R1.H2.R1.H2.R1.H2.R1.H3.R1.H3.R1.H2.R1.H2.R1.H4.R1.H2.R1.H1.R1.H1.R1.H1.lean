import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
# Prime windows from 296,026,830 through 302,951,663
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_296026830 {n : ℕ} (hlo : 296026830 ≤ n) (hhi : n ≤ 296233124) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 296233124 [58, 28, 0, 2, 4, 38, 16, 48, 6, 0, 40, 18, 20, 4, 30, 14, 22, 14, 10, 20, 16, 6, 14, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_296233125 {n : ℕ} (hlo : 296233125 ≤ n) (hhi : n ≤ 296439505) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 296439505 [0, 8, 26, 4, 62, 18, 6, 30, 12, 24, 12, 40, 20, 12, 56, 8, 4, 12, 12, 14, 16, 4, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_296439506 {n : ℕ} (hlo : 296439506 ≤ n) (hhi : n ≤ 296645945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 296645945 [8, 4, 36, 0, 14, 30, 4, 54, 12, 18, 32, 8, 16, 0, 4, 0, 26, 38, 22, 6, 22, 64, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_296645946 {n : ℕ} (hlo : 296645946 ≤ n) (hhi : n ≤ 296852533) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 296852533 [4, 4, 24, 38, 40, 18, 6, 8, 34, 0, 2, 4, 12, 2, 8, 38, 8, 4, 2, 4, 10, 0, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_296852534 {n : ℕ} (hlo : 296852534 ≤ n) (hhi : n ≤ 297059093) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 297059093 [26, 4, 0, 32, 54, 0, 10, 14, 60, 10, 16, 12, 16, 12, 4, 0, 14, 2, 16, 28, 54, 92, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_297059094 {n : ℕ} (hlo : 297059094 ≤ n) (hhi : n ≤ 297265855) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 297265855 [16, 16, 12, 2, 0, 0, 18, 24, 18, 0, 0, 4, 0, 8, 8, 8, 4, 0, 18, 28, 10, 8, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_297265856 {n : ℕ} (hlo : 297265856 ≤ n) (hhi : n ≤ 297472627) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 297472627 [2, 64, 0, 14, 22, 8, 6, 0, 6, 4, 8, 50, 2, 4, 66, 4, 6, 8, 10, 4, 30, 8, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_297472628 {n : ℕ} (hlo : 297472628 ≤ n) (hhi : n ≤ 297679405) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 297679405 [4, 38, 38, 42, 22, 12, 6, 8, 6, 34, 34, 26, 20, 12, 40, 14, 42, 8, 6, 22, 4, 40, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_297679406 {n : ℕ} (hlo : 297679406 ≤ n) (hhi : n ≤ 297886298) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 297886298 [10, 4, 34, 20, 4, 80, 0, 18, 4, 0, 26, 2, 2, 38, 20, 8, 2, 34, 40, 14, 30, 4, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_297886299 {n : ℕ} (hlo : 297886299 ≤ n) (hhi : n ≤ 298093264) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 298093264 [10, 24, 18, 6, 12, 16, 30, 0, 2, 16, 10, 24, 44, 40, 12, 14, 40, 20, 4, 8, 0, 26, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_298093265 {n : ℕ} (hlo : 298093265 ≤ n) (hhi : n ≤ 298300309) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 298300309 [2, 22, 0, 26, 16, 30, 8, 12, 4, 32, 18, 8, 34, 24, 40, 2, 8, 0, 4, 4, 12, 44, 12, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_298300310 {n : ℕ} (hlo : 298300310 ≤ n) (hhi : n ≤ 298507384) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 298507384 [28, 20, 18, 0, 18, 62, 16, 42, 14, 12, 6, 28, 8, 2, 50, 2, 36, 46, 8, 18, 2, 24, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_298507385 {n : ℕ} (hlo : 298507385 ≤ n) (hhi : n ≤ 298714547) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 298714547 [28, 2, 8, 16, 2, 28, 26, 4, 20, 12, 2, 0, 4, 0, 52, 36, 14, 20, 12, 28, 68, 16, 28, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_298714548 {n : ℕ} (hlo : 298714548 ≤ n) (hhi : n ≤ 298921844) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 298921844 [12, 68, 6, 26, 6, 16, 6, 8, 6, 10, 8, 4, 14, 0, 14, 8, 2, 14, 10, 40, 4, 10, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_298921845 {n : ℕ} (hlo : 298921845 ≤ n) (hhi : n ≤ 299129204) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 299129204 [10, 0, 10, 2, 10, 32, 42, 18, 12, 6, 0, 4, 32, 2, 6, 16, 62, 0, 6, 40, 2, 10, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_299129205 {n : ℕ} (hlo : 299129205 ≤ n) (hhi : n ≤ 299336549) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 299336549 [40, 34, 8, 36, 12, 4, 8, 0, 36, 52, 28, 18, 56, 8, 8, 8, 2, 80, 6, 2, 16, 22, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_299336550 {n : ℕ} (hlo : 299336550 ≤ n) (hhi : n ≤ 299544032) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 299544032 [0, 4, 0, 6, 10, 14, 24, 16, 92, 6, 14, 30, 28, 0, 16, 6, 10, 12, 12, 20, 4, 0, 26, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_299544033 {n : ℕ} (hlo : 299544033 ≤ n) (hhi : n ≤ 299751478) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 299751478 [6, 50, 6, 8, 100, 12, 20, 0, 18, 82, 10, 14, 24, 8, 8, 40, 14, 8, 88, 8, 24, 4, 16, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_299751479 {n : ℕ} (hlo : 299751479 ≤ n) (hhi : n ≤ 299959124) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 299959124 [8, 16, 0, 2, 36, 16, 2, 0, 24, 16, 38, 4, 8, 2, 18, 26, 8, 16, 2, 24, 10, 26, 22, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_299959125 {n : ℕ} (hlo : 299959125 ≤ n) (hhi : n ≤ 300166883) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 300166883 [10, 16, 2, 16, 2, 12, 0, 0, 6, 0, 26, 2, 12, 26, 34, 2, 18, 4, 16, 4, 4, 10, 14, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_300166884 {n : ℕ} (hlo : 300166884 ≤ n) (hhi : n ≤ 300374620) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 300374620 [4, 12, 6, 64, 14, 64, 2, 16, 0, 18, 4, 26, 26, 24, 16, 14, 38, 12, 6, 4, 10, 2, 16, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_300374621 {n : ℕ} (hlo : 300374621 ≤ n) (hhi : n ≤ 300582472) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 300582472 [10, 50, 18, 2, 12, 18, 0, 4, 18, 14, 2, 2, 24, 16, 2, 18, 58, 8, 22, 4, 4, 28, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_300582473 {n : ℕ} (hlo : 300582473 ≤ n) (hhi : n ≤ 300790336) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 300790336 [22, 10, 10, 0, 0, 42, 6, 110, 0, 36, 26, 54, 2, 10, 2, 8, 32, 20, 22, 4, 2, 6, 14, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_300790337 {n : ℕ} (hlo : 300790337 ≤ n) (hhi : n ≤ 300998306) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 300998306 [74, 0, 6, 22, 6, 0, 8, 0, 0, 18, 6, 4, 42, 2, 8, 44, 2, 8, 46, 6, 8, 42, 16, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_300998307 {n : ℕ} (hlo : 300998307 ≤ n) (hhi : n ≤ 301206331) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 301206331 [0, 4, 12, 4, 6, 98, 0, 30, 0, 24, 38, 8, 6, 22, 26, 6, 16, 38, 28, 4, 20, 24, 10, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_301206332 {n : ℕ} (hlo : 301206332 ≤ n) (hhi : n ≤ 301414444) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 301414444 [4, 2, 0, 26, 18, 54, 4, 12, 2, 24, 24, 4, 0, 10, 36, 10, 6, 68, 12, 2, 4, 60, 8, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_301414445 {n : ℕ} (hlo : 301414445 ≤ n) (hhi : n ≤ 301622614) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 301622614 [8, 16, 24, 12, 6, 0, 14, 34, 38, 0, 0, 2, 70, 32, 38, 2, 6, 22, 8, 46, 16, 0, 40, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_301622615 {n : ℕ} (hlo : 301622615 ≤ n) (hhi : n ≤ 301830901) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 301830901 [32, 16, 2, 16, 12, 8, 0, 4, 0, 0, 20, 40, 6, 2, 2, 32, 76, 14, 2, 0, 14, 0, 8, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_301830902 {n : ℕ} (hlo : 301830902 ≤ n) (hhi : n ≤ 302039255) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 302039255 [50, 4, 12, 2, 40, 14, 12, 12, 0, 12, 32, 2, 6, 2, 22, 14, 18, 32, 0, 2, 28, 10, 16, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_302039256 {n : ℕ} (hlo : 302039256 ≤ n) (hhi : n ≤ 302247671) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 302247671 [4, 6, 16, 30, 20, 6, 60, 10, 12, 14, 12, 14, 32, 4, 18, 2, 2, 10, 4, 14, 36, 50, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_302247672 {n : ℕ} (hlo : 302247672 ≤ n) (hhi : n ≤ 302456171) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 302456171 [6, 4, 4, 24, 2, 0, 6, 28, 30, 12, 8, 20, 2, 10, 6, 4, 38, 78, 0, 4, 26, 6, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_302456172 {n : ℕ} (hlo : 302456172 ≤ n) (hhi : n ≤ 302664715) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 302664715 [4, 52, 0, 14, 4, 6, 6, 26, 54, 30, 0, 32, 8, 14, 34, 18, 26, 8, 6, 38, 0, 8, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_302664716 {n : ℕ} (hlo : 302664716 ≤ n) (hhi : n ≤ 302873396) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 302873396 [4, 8, 20, 60, 6, 18, 6, 18, 0, 16, 4, 12, 14, 44, 22, 2, 0, 2, 0, 10, 4, 2, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_302873397 {n : ℕ} (hlo : 302873397 ≤ n) (hhi : n ≤ 302951663) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 302951663 [16, 12, 6, 4, 14, 6, 16, 18, 26] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h296026830 : n ≤ 296233124
  · exact covered_296026830 (by omega) h296026830
  by_cases h296233125 : n ≤ 296439505
  · exact covered_296233125 (by omega) h296233125
  by_cases h296439506 : n ≤ 296645945
  · exact covered_296439506 (by omega) h296439506
  by_cases h296645946 : n ≤ 296852533
  · exact covered_296645946 (by omega) h296645946
  by_cases h296852534 : n ≤ 297059093
  · exact covered_296852534 (by omega) h296852534
  by_cases h297059094 : n ≤ 297265855
  · exact covered_297059094 (by omega) h297059094
  by_cases h297265856 : n ≤ 297472627
  · exact covered_297265856 (by omega) h297265856
  by_cases h297472628 : n ≤ 297679405
  · exact covered_297472628 (by omega) h297472628
  by_cases h297679406 : n ≤ 297886298
  · exact covered_297679406 (by omega) h297679406
  by_cases h297886299 : n ≤ 298093264
  · exact covered_297886299 (by omega) h297886299
  by_cases h298093265 : n ≤ 298300309
  · exact covered_298093265 (by omega) h298093265
  by_cases h298300310 : n ≤ 298507384
  · exact covered_298300310 (by omega) h298300310
  by_cases h298507385 : n ≤ 298714547
  · exact covered_298507385 (by omega) h298507385
  by_cases h298714548 : n ≤ 298921844
  · exact covered_298714548 (by omega) h298714548
  by_cases h298921845 : n ≤ 299129204
  · exact covered_298921845 (by omega) h298921845
  by_cases h299129205 : n ≤ 299336549
  · exact covered_299129205 (by omega) h299129205
  by_cases h299336550 : n ≤ 299544032
  · exact covered_299336550 (by omega) h299336550
  by_cases h299544033 : n ≤ 299751478
  · exact covered_299544033 (by omega) h299544033
  by_cases h299751479 : n ≤ 299959124
  · exact covered_299751479 (by omega) h299751479
  by_cases h299959125 : n ≤ 300166883
  · exact covered_299959125 (by omega) h299959125
  by_cases h300166884 : n ≤ 300374620
  · exact covered_300166884 (by omega) h300166884
  by_cases h300374621 : n ≤ 300582472
  · exact covered_300374621 (by omega) h300374621
  by_cases h300582473 : n ≤ 300790336
  · exact covered_300582473 (by omega) h300582473
  by_cases h300790337 : n ≤ 300998306
  · exact covered_300790337 (by omega) h300790337
  by_cases h300998307 : n ≤ 301206331
  · exact covered_300998307 (by omega) h300998307
  by_cases h301206332 : n ≤ 301414444
  · exact covered_301206332 (by omega) h301206332
  by_cases h301414445 : n ≤ 301622614
  · exact covered_301414445 (by omega) h301414445
  by_cases h301622615 : n ≤ 301830901
  · exact covered_301622615 (by omega) h301622615
  by_cases h301830902 : n ≤ 302039255
  · exact covered_301830902 (by omega) h301830902
  by_cases h302039256 : n ≤ 302247671
  · exact covered_302039256 (by omega) h302039256
  by_cases h302247672 : n ≤ 302456171
  · exact covered_302247672 (by omega) h302247672
  by_cases h302456172 : n ≤ 302664715
  · exact covered_302456172 (by omega) h302456172
  by_cases h302664716 : n ≤ 302873396
  · exact covered_302664716 (by omega) h302664716
  exact covered_302873397 (by omega) hhi
