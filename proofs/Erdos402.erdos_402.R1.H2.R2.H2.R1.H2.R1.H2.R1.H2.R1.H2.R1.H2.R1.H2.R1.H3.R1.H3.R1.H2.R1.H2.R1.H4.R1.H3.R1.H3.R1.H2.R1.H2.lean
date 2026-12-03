import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

/-!
# Prime windows from 901,224,173 through 913,296,186
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_901224173 {n : ℕ} (hlo : 901224173 ≤ n) (hhi : n ≤ 901584230) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 901584230 [28, 8, 6, 22, 2, 12, 4, 50, 6, 36, 40, 38, 18, 34, 2, 46, 2, 8, 12, 22, 36, 22, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_901584231 {n : ℕ} (hlo : 901584231 ≤ n) (hhi : n ≤ 901944407) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 901944407 [82, 28, 28, 36, 8, 16, 0, 2, 0, 0, 0, 72, 12, 16, 14, 2, 4, 2, 2, 8, 42, 2, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_901944408 {n : ℕ} (hlo : 901944408 ≤ n) (hhi : n ≤ 902304671) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 902304671 [6, 14, 22, 16, 10, 28, 14, 10, 44, 6, 12, 0, 34, 44, 2, 0, 14, 2, 8, 2, 10, 20, 32, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_902304672 {n : ℕ} (hlo : 902304672 ≤ n) (hhi : n ≤ 902664982) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 902664982 [10, 6, 10, 14, 34, 48, 16, 6, 12, 8, 40, 8, 12, 6, 0, 4, 14, 38, 6, 40, 6, 34, 4, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_902664983 {n : ℕ} (hlo : 902664983 ≤ n) (hhi : n ≤ 903025390) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 903025390 [14, 30, 44, 18, 2, 6, 18, 12, 4, 8, 10, 18, 0, 2, 12, 40, 18, 22, 18, 20, 2, 4, 22, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_903025391 {n : ℕ} (hlo : 903025391 ≤ n) (hhi : n ≤ 903385855) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 903385855 [14, 30, 8, 4, 36, 26, 6, 12, 6, 24, 26, 22, 2, 18, 14, 8, 12, 26, 20, 2, 2, 32, 6, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_903385856 {n : ℕ} (hlo : 903385856 ≤ n) (hhi : n ≤ 903746323) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 903746323 [2, 28, 0, 16, 14, 60, 0, 4, 20, 4, 2, 0, 88, 44, 20, 24, 8, 62, 8, 20, 70, 20, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_903746324 {n : ℕ} (hlo : 903746324 ≤ n) (hhi : n ≤ 904106941) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 904106941 [10, 32, 4, 36, 8, 24, 22, 6, 20, 6, 18, 0, 4, 6, 20, 4, 6, 10, 32, 72, 2, 4, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_904106942 {n : ℕ} (hlo : 904106942 ≤ n) (hhi : n ≤ 904467524) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 904467524 [2, 22, 22, 10, 28, 40, 12, 18, 68, 0, 0, 36, 48, 10, 34, 44, 44, 20, 2, 14, 36, 2, 64, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_904467525 {n : ℕ} (hlo : 904467525 ≤ n) (hhi : n ≤ 904828297) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 904828297 [0, 8, 34, 16, 42, 26, 2, 16, 20, 0, 22, 12, 24, 8, 42, 4, 20, 8, 2, 6, 2, 20, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_904828298 {n : ℕ} (hlo : 904828298 ≤ n) (hhi : n ≤ 905189089) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 905189089 [2, 12, 2, 4, 6, 20, 72, 26, 6, 0, 64, 14, 28, 8, 8, 24, 10, 24, 16, 14, 32, 42, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_905189090 {n : ℕ} (hlo : 905189090 ≤ n) (hhi : n ≤ 905549980) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 905549980 [2, 46, 16, 12, 4, 16, 34, 2, 0, 24, 24, 18, 24, 4, 14, 14, 4, 32, 12, 2, 8, 20, 64, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_905549981 {n : ℕ} (hlo : 905549981 ≤ n) (hhi : n ≤ 905910913) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 905910913 [4, 2, 22, 12, 14, 18, 4, 14, 16, 72, 50, 72, 0, 28, 10, 0, 4, 26, 12, 38, 8, 8, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_905910914 {n : ℕ} (hlo : 905910914 ≤ n) (hhi : n ≤ 906271919) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 906271919 [58, 8, 18, 10, 2, 0, 4, 12, 54, 32, 48, 24, 18, 64, 2, 4, 14, 8, 20, 6, 26, 2, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_906271920 {n : ℕ} (hlo : 906271920 ≤ n) (hhi : n ≤ 906633001) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 906633001 [16, 0, 16, 2, 16, 42, 22, 30, 20, 24, 0, 16, 0, 6, 52, 2, 12, 16, 18, 2, 62, 8, 54, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_906633002 {n : ℕ} (hlo : 906633002 ≤ n) (hhi : n ≤ 906994118) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 906994118 [4, 10, 70, 8, 10, 48, 0, 10, 2, 4, 18, 62, 52, 6, 14, 26, 8, 8, 68, 10, 20, 8, 52, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_906994119 {n : ℕ} (hlo : 906994119 ≤ n) (hhi : n ≤ 907355335) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 907355335 [16, 22, 16, 0, 22, 4, 10, 36, 30, 32, 46, 6, 8, 10, 44, 56, 14, 10, 2, 12, 8, 26, 6, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_907355336 {n : ℕ} (hlo : 907355336 ≤ n) (hhi : n ≤ 907716649) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 907716649 [2, 42, 44, 12, 50, 34, 0, 0, 24, 0, 2, 18, 46, 12, 2, 8, 14, 32, 8, 8, 20, 4, 14, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_907716650 {n : ℕ} (hlo : 907716650 ≤ n) (hhi : n ≤ 908078036) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 908078036 [62, 0, 28, 26, 4, 22, 12, 0, 24, 12, 12, 2, 12, 22, 4, 0, 14, 2, 8, 64, 24, 22, 26, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_908078037 {n : ℕ} (hlo : 908078037 ≤ n) (hhi : n ≤ 908439547) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 908439547 [16, 6, 16, 14, 18, 20, 2, 4, 12, 6, 26, 0, 18, 6, 2, 8, 12, 20, 4, 6, 38, 4, 38, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_908439548 {n : ℕ} (hlo : 908439548 ≤ n) (hhi : n ≤ 908801084) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 908801084 [26, 10, 12, 10, 32, 12, 4, 0, 0, 2, 18, 12, 4, 78, 14, 2, 22, 20, 8, 6, 88, 6, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_908801085 {n : ℕ} (hlo : 908801085 ≤ n) (hhi : n ≤ 909162691) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 909162691 [10, 4, 4, 34, 60, 38, 0, 0, 12, 0, 0, 38, 12, 4, 4, 0, 2, 26, 14, 8, 16, 80, 22, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_909162692 {n : ℕ} (hlo : 909162692 ≤ n) (hhi : n ≤ 909524366) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 909524366 [20, 28, 16, 12, 10, 28, 4, 18, 38, 34, 18, 32, 24, 0, 14, 38, 24, 14, 8, 2, 2, 2, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_909524367 {n : ℕ} (hlo : 909524367 ≤ n) (hhi : n ≤ 909886151) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 909886151 [22, 10, 40, 0, 28, 14, 14, 16, 14, 12, 0, 16, 32, 4, 22, 12, 28, 2, 0, 4, 6, 28, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_909886152 {n : ℕ} (hlo : 909886152 ≤ n) (hhi : n ≤ 910247957) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 910247957 [22, 10, 0, 56, 6, 8, 18, 36, 8, 40, 0, 0, 2, 34, 14, 22, 32, 36, 2, 4, 8, 20, 8, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_910247958 {n : ℕ} (hlo : 910247958 ≤ n) (hhi : n ≤ 910609835) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 910609835 [54, 10, 44, 4, 24, 26, 18, 2, 16, 20, 6, 22, 6, 24, 16, 48, 16, 24, 4, 8, 20, 2, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_910609836 {n : ℕ} (hlo : 910609836 ≤ n) (hhi : n ≤ 910971821) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 910971821 [0, 8, 46, 60, 2, 18, 6, 10, 8, 6, 28, 12, 18, 6, 8, 10, 0, 16, 8, 42, 10, 38, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_910971822 {n : ℕ} (hlo : 910971822 ≤ n) (hhi : n ≤ 911333866) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 911333866 [6, 20, 12, 4, 4, 14, 30, 12, 20, 6, 4, 20, 24, 4, 22, 8, 108, 16, 0, 8, 22, 12, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_911333867 {n : ℕ} (hlo : 911333867 ≤ n) (hhi : n ≤ 911696014) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 911696014 [2, 28, 4, 42, 14, 0, 6, 0, 24, 12, 10, 0, 2, 22, 38, 14, 26, 52, 2, 14, 6, 2, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_911696015 {n : ℕ} (hlo : 911696015 ≤ n) (hhi : n ≤ 912058130) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 912058130 [2, 34, 28, 12, 64, 40, 6, 0, 30, 34, 8, 10, 38, 30, 48, 32, 14, 2, 38, 10, 14, 0, 28, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_912058131 {n : ℕ} (hlo : 912058131 ≤ n) (hhi : n ≤ 912420445) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 912420445 [10, 4, 40, 10, 12, 8, 2, 16, 18, 0, 14, 0, 16, 0, 10, 12, 2, 22, 14, 2, 56, 0, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_912420446 {n : ℕ} (hlo : 912420446 ≤ n) (hhi : n ≤ 912782741) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 912782741 [10, 16, 2, 10, 12, 22, 12, 48, 0, 6, 0, 36, 6, 30, 6, 2, 20, 62, 80, 14, 8, 62, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_912782742 {n : ℕ} (hlo : 912782742 ≤ n) (hhi : n ≤ 913145153) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 913145153 [12, 28, 40, 2, 36, 8, 66, 20, 0, 4, 8, 16, 26, 4, 20, 8, 20, 2, 14, 2, 8, 2, 30, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_913145154 {n : ℕ} (hlo : 913145154 ≤ n) (hhi : n ≤ 913296186) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 913296186 [4, 12, 34, 26, 4, 28, 12, 0, 20, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro n hlo hhi
  by_cases h901224173 : n ≤ 901584230
  · exact covered_901224173 (by omega) h901224173
  by_cases h901584231 : n ≤ 901944407
  · exact covered_901584231 (by omega) h901584231
  by_cases h901944408 : n ≤ 902304671
  · exact covered_901944408 (by omega) h901944408
  by_cases h902304672 : n ≤ 902664982
  · exact covered_902304672 (by omega) h902304672
  by_cases h902664983 : n ≤ 903025390
  · exact covered_902664983 (by omega) h902664983
  by_cases h903025391 : n ≤ 903385855
  · exact covered_903025391 (by omega) h903025391
  by_cases h903385856 : n ≤ 903746323
  · exact covered_903385856 (by omega) h903385856
  by_cases h903746324 : n ≤ 904106941
  · exact covered_903746324 (by omega) h903746324
  by_cases h904106942 : n ≤ 904467524
  · exact covered_904106942 (by omega) h904106942
  by_cases h904467525 : n ≤ 904828297
  · exact covered_904467525 (by omega) h904467525
  by_cases h904828298 : n ≤ 905189089
  · exact covered_904828298 (by omega) h904828298
  by_cases h905189090 : n ≤ 905549980
  · exact covered_905189090 (by omega) h905189090
  by_cases h905549981 : n ≤ 905910913
  · exact covered_905549981 (by omega) h905549981
  by_cases h905910914 : n ≤ 906271919
  · exact covered_905910914 (by omega) h905910914
  by_cases h906271920 : n ≤ 906633001
  · exact covered_906271920 (by omega) h906271920
  by_cases h906633002 : n ≤ 906994118
  · exact covered_906633002 (by omega) h906633002
  by_cases h906994119 : n ≤ 907355335
  · exact covered_906994119 (by omega) h906994119
  by_cases h907355336 : n ≤ 907716649
  · exact covered_907355336 (by omega) h907355336
  by_cases h907716650 : n ≤ 908078036
  · exact covered_907716650 (by omega) h907716650
  by_cases h908078037 : n ≤ 908439547
  · exact covered_908078037 (by omega) h908078037
  by_cases h908439548 : n ≤ 908801084
  · exact covered_908439548 (by omega) h908439548
  by_cases h908801085 : n ≤ 909162691
  · exact covered_908801085 (by omega) h908801085
  by_cases h909162692 : n ≤ 909524366
  · exact covered_909162692 (by omega) h909162692
  by_cases h909524367 : n ≤ 909886151
  · exact covered_909524367 (by omega) h909524367
  by_cases h909886152 : n ≤ 910247957
  · exact covered_909886152 (by omega) h909886152
  by_cases h910247958 : n ≤ 910609835
  · exact covered_910247958 (by omega) h910247958
  by_cases h910609836 : n ≤ 910971821
  · exact covered_910609836 (by omega) h910609836
  by_cases h910971822 : n ≤ 911333866
  · exact covered_910971822 (by omega) h910971822
  by_cases h911333867 : n ≤ 911696014
  · exact covered_911333867 (by omega) h911333867
  by_cases h911696015 : n ≤ 912058130
  · exact covered_911696015 (by omega) h911696015
  by_cases h912058131 : n ≤ 912420445
  · exact covered_912058131 (by omega) h912058131
  by_cases h912420446 : n ≤ 912782741
  · exact covered_912420446 (by omega) h912420446
  by_cases h912782742 : n ≤ 913145153
  · exact covered_912782742 (by omega) h912782742
  exact covered_913145154 (by omega) hhi
