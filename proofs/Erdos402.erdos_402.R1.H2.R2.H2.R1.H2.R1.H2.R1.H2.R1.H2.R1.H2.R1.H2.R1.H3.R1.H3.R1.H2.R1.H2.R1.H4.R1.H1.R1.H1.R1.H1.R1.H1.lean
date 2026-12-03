import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-!
# Prime windows from 100,000,001 through 104,039,527
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_100000001 {n : ℕ} (hlo : 100000001 ≤ n) (hhi : n ≤ 100119912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 100119912 [10, 4, 12, 0, 2, 6, 40, 0, 14, 22, 0, 10, 14, 32, 6, 4, 4, 2, 0, 22, 4, 38, 0, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_100119913 {n : ℕ} (hlo : 100119913 ≤ n) (hhi : n ≤ 100239882) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 100239882 [18, 2, 0, 0, 24, 0, 0, 6, 24, 4, 24, 22, 6, 14, 10, 26, 40, 8, 16, 24, 16, 2, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_100239883 {n : ℕ} (hlo : 100239883 ≤ n) (hhi : n ≤ 100359888) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 100359888 [26, 0, 10, 2, 36, 24, 28, 30, 4, 18, 26, 2, 20, 4, 6, 2, 28, 10, 12, 4, 32, 4, 0, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_100359889 {n : ℕ} (hlo : 100359889 ≤ n) (hhi : n ≤ 100479954) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 100479954 [30, 8, 40, 26, 6, 6, 12, 0, 20, 0, 22, 26, 44, 26, 8, 30, 34, 0, 8, 6, 8, 0, 14, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_100479955 {n : ℕ} (hlo : 100479955 ≤ n) (hhi : n ≤ 100600160) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 100600160 [0, 2, 6, 6, 16, 8, 16, 14, 0, 8, 22, 8, 14, 2, 12, 2, 46, 34, 18, 8, 6, 4, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_100600161 {n : ℕ} (hlo : 100600161 ≤ n) (hhi : n ≤ 100720335) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 100720335 [4, 8, 36, 0, 0, 12, 0, 12, 6, 34, 8, 38, 6, 26, 46, 8, 28, 38, 22, 12, 22, 26, 4, 76] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_100720336 {n : ℕ} (hlo : 100720336 ≤ n) (hhi : n ≤ 100840616) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 100840616 [0, 6, 8, 22, 8, 18, 16, 12, 38, 110, 2, 8, 28, 24, 4, 50, 8, 0, 20, 4, 10, 0, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_100840617 {n : ℕ} (hlo : 100840617 ≤ n) (hhi : n ≤ 100960989) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 100960989 [22, 32, 0, 12, 0, 28, 20, 6, 0, 2, 28, 2, 36, 2, 26, 62, 22, 4, 6, 14, 16, 16, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_100960990 {n : ℕ} (hlo : 100960990 ≤ n) (hhi : n ≤ 101081397) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 101081397 [48, 12, 68, 24, 0, 4, 26, 4, 4, 14, 2, 2, 0, 10, 38, 56, 4, 4, 26, 18, 14, 4, 22, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_101081398 {n : ℕ} (hlo : 101081398 ≤ n) (hhi : n ≤ 101201916) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 101201916 [6, 18, 2, 46, 14, 10, 24, 0, 46, 24, 14, 8, 4, 2, 2, 0, 0, 34, 28, 2, 4, 64, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_101201917 {n : ℕ} (hlo : 101201917 ≤ n) (hhi : n ≤ 101322444) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 101322444 [36, 8, 4, 18, 12, 24, 0, 6, 44, 10, 0, 50, 2, 64, 6, 34, 14, 22, 22, 60, 2, 46, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_101322445 {n : ℕ} (hlo : 101322445 ≤ n) (hhi : n ≤ 101443143) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 101443143 [30, 0, 2, 0, 18, 0, 6, 0, 6, 4, 60, 16, 0, 32, 22, 2, 2, 16, 4, 36, 2, 0, 8, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_101443144 {n : ℕ} (hlo : 101443144 ≤ n) (hhi : n ≤ 101563928) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 101563928 [14, 6, 4, 6, 2, 6, 10, 6, 4, 2, 26, 24, 8, 2, 20, 16, 14, 0, 10, 2, 42, 8, 10, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_101563929 {n : ℕ} (hlo : 101563929 ≤ n) (hhi : n ≤ 101684723) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 101684723 [6, 12, 42, 78, 10, 18, 8, 12, 30, 34, 2, 0, 32, 2, 4, 2, 2, 0, 8, 48, 2, 4, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_101684724 {n : ℕ} (hlo : 101684724 ≤ n) (hhi : n ≤ 101805575) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 101805575 [0, 4, 6, 6, 48, 24, 2, 12, 14, 18, 20, 4, 20, 2, 8, 8, 10, 44, 12, 34, 10, 40, 44, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_101805576 {n : ℕ} (hlo : 101805576 ≤ n) (hhi : n ≤ 101926553) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 101926553 [4, 12, 0, 2, 30, 4, 2, 0, 2, 6, 44, 34, 6, 22, 6, 64, 2, 10, 12, 2, 12, 16, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_101926554 {n : ℕ} (hlo : 101926554 ≤ n) (hhi : n ≤ 102047610) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 102047610 [34, 0, 30, 24, 0, 2, 6, 6, 0, 14, 8, 32, 14, 10, 20, 14, 2, 4, 10, 22, 18, 2, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_102047611 {n : ℕ} (hlo : 102047611 ≤ n) (hhi : n ≤ 102168725) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 102168725 [20, 4, 6, 2, 6, 10, 8, 0, 12, 4, 2, 12, 22, 50, 14, 42, 18, 8, 10, 18, 10, 10, 4, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_102168726 {n : ℕ} (hlo : 102168726 ≤ n) (hhi : n ≤ 102289853) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 102289853 [22, 38, 4, 18, 8, 40, 14, 24, 12, 32, 8, 38, 20, 4, 30, 8, 18, 20, 18, 8, 16, 22, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_102289854 {n : ℕ} (hlo : 102289854 ≤ n) (hhi : n ≤ 102411135) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 102411135 [4, 2, 4, 12, 2, 0, 10, 24, 16, 8, 2, 20, 24, 16, 8, 2, 10, 16, 4, 28, 20, 24, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_102411136 {n : ℕ} (hlo : 102411136 ≤ n) (hhi : n ≤ 102532454) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 102532454 [14, 12, 10, 12, 30, 20, 4, 14, 2, 2, 14, 8, 6, 32, 14, 26, 22, 10, 12, 26, 4, 6, 22, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_102532455 {n : ℕ} (hlo : 102532455 ≤ n) (hhi : n ≤ 102653705) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 102653705 [52, 2, 58, 50, 36, 48, 18, 24, 30, 86, 4, 6, 14, 38, 20, 16, 2, 18, 10, 2, 18, 8, 48, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_102653706 {n : ℕ} (hlo : 102653706 ≤ n) (hhi : n ≤ 102775173) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 102775173 [18, 18, 30, 18, 4, 2, 22, 0, 2, 16, 30, 4, 38, 20, 2, 0, 4, 4, 22, 16, 10, 16, 10, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_102775174 {n : ℕ} (hlo : 102775174 ≤ n) (hhi : n ≤ 102896721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 102896721 [8, 0, 18, 34, 50, 16, 0, 0, 2, 4, 2, 0, 14, 8, 22, 32, 14, 0, 20, 12, 26, 16, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_102896722 {n : ℕ} (hlo : 102896722 ≤ n) (hhi : n ≤ 103018296) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 103018296 [60, 0, 26, 24, 0, 34, 6, 2, 8, 2, 26, 18, 16, 8, 12, 14, 12, 4, 4, 2, 60, 14, 16, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_103018297 {n : ℕ} (hlo : 103018297 ≤ n) (hhi : n ≤ 103139993) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 103139993 [36, 2, 0, 30, 12, 22, 2, 6, 8, 6, 2, 4, 8, 36, 2, 20, 28, 6, 8, 4, 10, 34, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_103139994 {n : ℕ} (hlo : 103139994 ≤ n) (hhi : n ≤ 103261760) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 103261760 [10, 6, 48, 24, 12, 8, 6, 28, 4, 6, 14, 14, 2, 2, 10, 36, 16, 4, 18, 10, 8, 0, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_103261761 {n : ℕ} (hlo : 103261761 ≤ n) (hhi : n ≤ 103383611) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 103383611 [18, 48, 36, 24, 10, 18, 0, 12, 28, 18, 8, 4, 8, 2, 0, 10, 4, 14, 0, 8, 0, 14, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_103383612 {n : ℕ} (hlo : 103383612 ≤ n) (hhi : n ≤ 103505562) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 103505562 [4, 2, 10, 24, 6, 14, 4, 0, 2, 20, 4, 8, 2, 6, 8, 2, 0, 4, 20, 6, 20, 0, 62, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_103505563 {n : ℕ} (hlo : 103505563 ≤ n) (hhi : n ≤ 103627497) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 103627497 [14, 6, 36, 16, 8, 6, 46, 2, 18, 2, 4, 12, 44, 4, 6, 38, 16, 36, 10, 8, 18, 22, 32, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_103627498 {n : ℕ} (hlo : 103627498 ≤ n) (hhi : n ≤ 103749504) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 103749504 [8, 0, 4, 2, 22, 2, 42, 6, 60, 38, 10, 0, 22, 0, 38, 16, 4, 20, 36, 16, 16, 32, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_103749505 {n : ℕ} (hlo : 103749505 ≤ n) (hhi : n ≤ 103871632) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 103871632 [20, 4, 54, 2, 0, 22, 6, 6, 20, 2, 8, 38, 8, 26, 6, 10, 0, 24, 10, 2, 6, 20, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_103871633 {n : ℕ} (hlo : 103871633 ≤ n) (hhi : n ≤ 103993687) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 103993687 [62, 0, 30, 62, 0, 10, 2, 34, 24, 16, 0, 4, 20, 2, 30, 80, 22, 34, 38, 70, 0, 4, 16, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_103993688 {n : ℕ} (hlo : 103993688 ≤ n) (hhi : n ≤ 104039527) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 104039527 [38, 14, 30, 12, 12, 0, 12, 0, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h100000001 : n ≤ 100119912
  · exact covered_100000001 (by omega) h100000001
  by_cases h100119913 : n ≤ 100239882
  · exact covered_100119913 (by omega) h100119913
  by_cases h100239883 : n ≤ 100359888
  · exact covered_100239883 (by omega) h100239883
  by_cases h100359889 : n ≤ 100479954
  · exact covered_100359889 (by omega) h100359889
  by_cases h100479955 : n ≤ 100600160
  · exact covered_100479955 (by omega) h100479955
  by_cases h100600161 : n ≤ 100720335
  · exact covered_100600161 (by omega) h100600161
  by_cases h100720336 : n ≤ 100840616
  · exact covered_100720336 (by omega) h100720336
  by_cases h100840617 : n ≤ 100960989
  · exact covered_100840617 (by omega) h100840617
  by_cases h100960990 : n ≤ 101081397
  · exact covered_100960990 (by omega) h100960990
  by_cases h101081398 : n ≤ 101201916
  · exact covered_101081398 (by omega) h101081398
  by_cases h101201917 : n ≤ 101322444
  · exact covered_101201917 (by omega) h101201917
  by_cases h101322445 : n ≤ 101443143
  · exact covered_101322445 (by omega) h101322445
  by_cases h101443144 : n ≤ 101563928
  · exact covered_101443144 (by omega) h101443144
  by_cases h101563929 : n ≤ 101684723
  · exact covered_101563929 (by omega) h101563929
  by_cases h101684724 : n ≤ 101805575
  · exact covered_101684724 (by omega) h101684724
  by_cases h101805576 : n ≤ 101926553
  · exact covered_101805576 (by omega) h101805576
  by_cases h101926554 : n ≤ 102047610
  · exact covered_101926554 (by omega) h101926554
  by_cases h102047611 : n ≤ 102168725
  · exact covered_102047611 (by omega) h102047611
  by_cases h102168726 : n ≤ 102289853
  · exact covered_102168726 (by omega) h102168726
  by_cases h102289854 : n ≤ 102411135
  · exact covered_102289854 (by omega) h102289854
  by_cases h102411136 : n ≤ 102532454
  · exact covered_102411136 (by omega) h102411136
  by_cases h102532455 : n ≤ 102653705
  · exact covered_102532455 (by omega) h102532455
  by_cases h102653706 : n ≤ 102775173
  · exact covered_102653706 (by omega) h102653706
  by_cases h102775174 : n ≤ 102896721
  · exact covered_102775174 (by omega) h102775174
  by_cases h102896722 : n ≤ 103018296
  · exact covered_102896722 (by omega) h102896722
  by_cases h103018297 : n ≤ 103139993
  · exact covered_103018297 (by omega) h103018297
  by_cases h103139994 : n ≤ 103261760
  · exact covered_103139994 (by omega) h103139994
  by_cases h103261761 : n ≤ 103383611
  · exact covered_103261761 (by omega) h103261761
  by_cases h103383612 : n ≤ 103505562
  · exact covered_103383612 (by omega) h103383612
  by_cases h103505563 : n ≤ 103627497
  · exact covered_103505563 (by omega) h103505563
  by_cases h103627498 : n ≤ 103749504
  · exact covered_103627498 (by omega) h103627498
  by_cases h103749505 : n ≤ 103871632
  · exact covered_103749505 (by omega) h103749505
  by_cases h103871633 : n ≤ 103993687
  · exact covered_103871633 (by omega) h103871633
  exact covered_103993688 (by omega) hhi
