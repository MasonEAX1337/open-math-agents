import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-!
# Prime windows from 112,363,725 through 116,643,277
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_112363725 {n : ℕ} (hlo : 112363725 ≤ n) (hhi : n ≤ 112490822) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 112490822 [36, 6, 0, 4, 8, 4, 12, 2, 4, 0, 4, 24, 32, 14, 2, 16, 4, 18, 8, 24, 4, 56, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_112490823 {n : ℕ} (hlo : 112490823 ≤ n) (hhi : n ≤ 112617960) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 112617960 [16, 18, 8, 0, 18, 22, 30, 22, 2, 0, 34, 50, 0, 4, 6, 4, 12, 16, 28, 4, 20, 16, 12, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_112617961 {n : ℕ} (hlo : 112617961 ≤ n) (hhi : n ≤ 112745223) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 112745223 [0, 6, 0, 6, 6, 2, 18, 2, 38, 2, 6, 20, 38, 4, 8, 4, 10, 20, 6, 8, 18, 16, 22, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_112745224 {n : ℕ} (hlo : 112745224 ≤ n) (hhi : n ≤ 112872531) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 112872531 [8, 16, 32, 4, 20, 4, 12, 10, 2, 2, 2, 62, 12, 22, 6, 6, 10, 8, 4, 10, 22, 10, 22, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_112872532 {n : ℕ} (hlo : 112872532 ≤ n) (hhi : n ≤ 112999941) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 112999941 [36, 12, 8, 6, 4, 0, 12, 8, 2, 8, 32, 4, 14, 12, 16, 2, 36, 20, 10, 0, 10, 4, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_112999942 {n : ℕ} (hlo : 112999942 ≤ n) (hhi : n ≤ 113127353) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 113127353 [0, 44, 12, 6, 10, 42, 12, 22, 54, 8, 14, 2, 10, 6, 14, 0, 34, 2, 22, 24, 4, 38, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_113127354 {n : ℕ} (hlo : 113127354 ≤ n) (hhi : n ≤ 113254835) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 113254835 [46, 66, 0, 12, 2, 10, 2, 8, 0, 26, 4, 0, 26, 16, 14, 22, 8, 78, 16, 16, 2, 16, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_113254836 {n : ℕ} (hlo : 113254836 ≤ n) (hhi : n ≤ 113382450) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 113382450 [30, 16, 6, 8, 0, 4, 0, 28, 12, 2, 2, 20, 10, 2, 0, 4, 18, 4, 2, 18, 2, 30, 50, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_113382451 {n : ℕ} (hlo : 113382451 ≤ n) (hhi : n ≤ 113510067) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 113510067 [8, 10, 2, 10, 12, 8, 34, 2, 10, 24, 10, 44, 8, 36, 38, 22, 0, 28, 56, 6, 14, 0, 8, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_113510068 {n : ℕ} (hlo : 113510068 ≤ n) (hhi : n ≤ 113637750) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 113637750 [2, 0, 34, 26, 6, 10, 72, 2, 22, 14, 6, 8, 14, 8, 28, 46, 8, 6, 4, 22, 8, 48, 4, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_113637751 {n : ℕ} (hlo : 113637751 ≤ n) (hhi : n ≤ 113765555) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 113765555 [14, 0, 18, 16, 2, 24, 36, 6, 8, 20, 4, 24, 2, 4, 6, 64, 6, 2, 4, 16, 12, 16, 26, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_113765556 {n : ℕ} (hlo : 113765556 ≤ n) (hhi : n ≤ 113893386) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 113893386 [48, 24, 16, 14, 0, 10, 8, 2, 20, 6, 22, 2, 48, 2, 4, 4, 34, 28, 14, 4, 52, 40, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_113893387 {n : ℕ} (hlo : 113893387 ≤ n) (hhi : n ≤ 114021320) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 114021320 [2, 6, 66, 10, 2, 6, 64, 8, 2, 22, 14, 26, 6, 22, 38, 8, 28, 18, 8, 0, 8, 4, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_114021321 {n : ℕ} (hlo : 114021321 ≤ n) (hhi : n ≤ 114149198) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 114149198 [72, 36, 16, 30, 8, 12, 96, 14, 8, 24, 32, 32, 2, 46, 42, 30, 52, 8, 0, 8, 6, 22, 20, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_114149199 {n : ℕ} (hlo : 114149199 ≤ n) (hhi : n ≤ 114277316) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 114277316 [0, 6, 4, 72, 20, 22, 0, 4, 2, 0, 16, 6, 2, 52, 8, 14, 22, 4, 6, 14, 0, 2, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_114277317 {n : ℕ} (hlo : 114277317 ≤ n) (hhi : n ≤ 114405444) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 114405444 [0, 4, 0, 44, 0, 34, 56, 2, 30, 10, 30, 16, 12, 8, 4, 4, 8, 60, 10, 2, 40, 4, 0, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_114405445 {n : ℕ} (hlo : 114405445 ≤ n) (hhi : n ≤ 114533588) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 114533588 [68, 12, 22, 0, 26, 4, 44, 18, 40, 0, 14, 2, 26, 4, 30, 0, 2, 0, 26, 30, 58, 88, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_114533589 {n : ℕ} (hlo : 114533589 ≤ n) (hhi : n ≤ 114661841) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 114661841 [0, 0, 28, 12, 42, 6, 6, 10, 18, 4, 2, 2, 26, 8, 26, 40, 4, 8, 10, 0, 82, 110, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_114661842 {n : ℕ} (hlo : 114661842 ≤ n) (hhi : n ≤ 114790212) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 114790212 [12, 0, 0, 30, 10, 8, 22, 44, 2, 14, 46, 6, 10, 30, 2, 6, 8, 22, 0, 20, 34, 10, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_114790213 {n : ℕ} (hlo : 114790213 ≤ n) (hhi : n ≤ 114918651) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 114918651 [2, 0, 6, 36, 4, 8, 4, 28, 20, 0, 2, 2, 10, 26, 30, 4, 22, 24, 8, 36, 2, 4, 84, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_114918652 {n : ℕ} (hlo : 114918652 ≤ n) (hhi : n ≤ 115047183) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 115047183 [2, 60, 6, 0, 10, 14, 10, 10, 8, 14, 8, 20, 6, 2, 26, 16, 16, 4, 16, 36, 10, 2, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_115047184 {n : ℕ} (hlo : 115047184 ≤ n) (hhi : n ≤ 115175696) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 115175696 [14, 54, 18, 102, 0, 30, 16, 8, 40, 24, 22, 6, 4, 18, 26, 16, 8, 0, 2, 18, 16, 2, 42, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_115175697 {n : ℕ} (hlo : 115175697 ≤ n) (hhi : n ≤ 115304351) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 115304351 [24, 0, 0, 18, 10, 8, 0, 10, 14, 8, 8, 22, 2, 6, 20, 46, 22, 16, 2, 16, 64, 0, 8, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_115304352 {n : ℕ} (hlo : 115304352 ≤ n) (hhi : n ≤ 115433091) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 115433091 [34, 18, 2, 10, 26, 60, 0, 4, 2, 14, 26, 2, 2, 8, 10, 2, 4, 10, 40, 14, 28, 4, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_115433092 {n : ℕ} (hlo : 115433092 ≤ n) (hhi : n ≤ 115561874) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 115561874 [60, 26, 12, 10, 2, 6, 6, 4, 10, 14, 38, 2, 6, 16, 62, 6, 16, 30, 10, 10, 2, 0, 20, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_115561875 {n : ℕ} (hlo : 115561875 ≤ n) (hhi : n ≤ 115690725) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 115690725 [36, 22, 12, 8, 48, 6, 28, 0, 4, 24, 8, 14, 10, 6, 38, 10, 14, 6, 20, 12, 8, 16, 16, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_115690726 {n : ℕ} (hlo : 115690726 ≤ n) (hhi : n ≤ 115819673) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 115819673 [8, 0, 0, 4, 30, 0, 66, 12, 8, 16, 0, 2, 10, 0, 22, 20, 10, 4, 20, 6, 106, 2, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_115819674 {n : ℕ} (hlo : 115819674 ≤ n) (hhi : n ≤ 115948680) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 115948680 [10, 2, 6, 10, 6, 2, 4, 8, 50, 8, 0, 46, 14, 12, 10, 2, 14, 34, 48, 26, 52, 6, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_115948681 {n : ℕ} (hlo : 115948681 ≤ n) (hhi : n ≤ 116077763) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 116077763 [18, 0, 2, 0, 0, 0, 34, 78, 4, 6, 2, 46, 38, 32, 8, 20, 14, 22, 4, 16, 16, 4, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_116077764 {n : ℕ} (hlo : 116077764 ≤ n) (hhi : n ≤ 116206940) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 116206940 [4, 18, 26, 4, 0, 2, 6, 0, 14, 20, 6, 4, 54, 8, 16, 8, 4, 20, 6, 44, 36, 2, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_116206941 {n : ℕ} (hlo : 116206941 ≤ n) (hhi : n ≤ 116336144) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 116336144 [34, 12, 6, 12, 2, 4, 24, 8, 18, 2, 4, 8, 18, 28, 14, 32, 14, 60, 38, 24, 2, 6, 8, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_116336145 {n : ℕ} (hlo : 116336145 ≤ n) (hhi : n ≤ 116465358) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 116465358 [0, 34, 0, 2, 12, 22, 18, 18, 22, 26, 0, 4, 68, 32, 0, 94, 4, 40, 16, 2, 12, 28, 38, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_116465359 {n : ℕ} (hlo : 116465359 ≤ n) (hhi : n ≤ 116594721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 116594721 [14, 6, 22, 14, 16, 8, 10, 14, 86, 44, 6, 2, 2, 20, 2, 8, 6, 2, 42, 2, 18, 14, 18, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_116594722 {n : ℕ} (hlo : 116594722 ≤ n) (hhi : n ≤ 116643277) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 116643277 [0, 32, 10, 24, 14, 4, 0, 6, 2] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h112363725 : n ≤ 112490822
  · exact covered_112363725 (by omega) h112363725
  by_cases h112490823 : n ≤ 112617960
  · exact covered_112490823 (by omega) h112490823
  by_cases h112617961 : n ≤ 112745223
  · exact covered_112617961 (by omega) h112617961
  by_cases h112745224 : n ≤ 112872531
  · exact covered_112745224 (by omega) h112745224
  by_cases h112872532 : n ≤ 112999941
  · exact covered_112872532 (by omega) h112872532
  by_cases h112999942 : n ≤ 113127353
  · exact covered_112999942 (by omega) h112999942
  by_cases h113127354 : n ≤ 113254835
  · exact covered_113127354 (by omega) h113127354
  by_cases h113254836 : n ≤ 113382450
  · exact covered_113254836 (by omega) h113254836
  by_cases h113382451 : n ≤ 113510067
  · exact covered_113382451 (by omega) h113382451
  by_cases h113510068 : n ≤ 113637750
  · exact covered_113510068 (by omega) h113510068
  by_cases h113637751 : n ≤ 113765555
  · exact covered_113637751 (by omega) h113637751
  by_cases h113765556 : n ≤ 113893386
  · exact covered_113765556 (by omega) h113765556
  by_cases h113893387 : n ≤ 114021320
  · exact covered_113893387 (by omega) h113893387
  by_cases h114021321 : n ≤ 114149198
  · exact covered_114021321 (by omega) h114021321
  by_cases h114149199 : n ≤ 114277316
  · exact covered_114149199 (by omega) h114149199
  by_cases h114277317 : n ≤ 114405444
  · exact covered_114277317 (by omega) h114277317
  by_cases h114405445 : n ≤ 114533588
  · exact covered_114405445 (by omega) h114405445
  by_cases h114533589 : n ≤ 114661841
  · exact covered_114533589 (by omega) h114533589
  by_cases h114661842 : n ≤ 114790212
  · exact covered_114661842 (by omega) h114661842
  by_cases h114790213 : n ≤ 114918651
  · exact covered_114790213 (by omega) h114790213
  by_cases h114918652 : n ≤ 115047183
  · exact covered_114918652 (by omega) h114918652
  by_cases h115047184 : n ≤ 115175696
  · exact covered_115047184 (by omega) h115047184
  by_cases h115175697 : n ≤ 115304351
  · exact covered_115175697 (by omega) h115175697
  by_cases h115304352 : n ≤ 115433091
  · exact covered_115304352 (by omega) h115304352
  by_cases h115433092 : n ≤ 115561874
  · exact covered_115433092 (by omega) h115433092
  by_cases h115561875 : n ≤ 115690725
  · exact covered_115561875 (by omega) h115561875
  by_cases h115690726 : n ≤ 115819673
  · exact covered_115690726 (by omega) h115690726
  by_cases h115819674 : n ≤ 115948680
  · exact covered_115819674 (by omega) h115819674
  by_cases h115948681 : n ≤ 116077763
  · exact covered_115948681 (by omega) h115948681
  by_cases h116077764 : n ≤ 116206940
  · exact covered_116077764 (by omega) h116077764
  by_cases h116206941 : n ≤ 116336144
  · exact covered_116206941 (by omega) h116206941
  by_cases h116336145 : n ≤ 116465358
  · exact covered_116336145 (by omega) h116336145
  by_cases h116465359 : n ≤ 116594721
  · exact covered_116465359 (by omega) h116465359
  exact covered_116594722 (by omega) hhi
