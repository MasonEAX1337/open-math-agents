import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-!
# Prime windows from 853,784,422 through 865,520,068
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_853784422 {n : ℕ} (hlo : 853784422 ≤ n) (hhi : n ≤ 854134871) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 854134871 [20, 68, 0, 4, 12, 32, 2, 22, 26, 10, 4, 14, 28, 70, 12, 44, 4, 8, 16, 26, 0, 52, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_854134872 {n : ℕ} (hlo : 854134872 ≤ n) (hhi : n ≤ 854485379) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 854485379 [10, 2, 10, 8, 2, 0, 2, 14, 28, 20, 4, 10, 10, 16, 78, 10, 14, 18, 42, 14, 82, 56, 36, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_854485380 {n : ℕ} (hlo : 854485380 ≤ n) (hhi : n ≤ 854836019) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 854836019 [52, 8, 16, 2, 0, 4, 2, 30, 8, 12, 2, 0, 2, 24, 8, 30, 26, 8, 54, 16, 24, 12, 18, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_854836020 {n : ℕ} (hlo : 854836020 ≤ n) (hhi : n ≤ 855186668) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 855186668 [22, 8, 32, 4, 12, 8, 10, 2, 54, 6, 2, 34, 36, 20, 0, 2, 42, 12, 4, 14, 58, 74, 40, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_855186669 {n : ℕ} (hlo : 855186669 ≤ n) (hhi : n ≤ 855537371) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 855537371 [0, 2, 44, 8, 6, 38, 26, 46, 8, 26, 0, 8, 12, 8, 88, 12, 16, 28, 12, 32, 18, 72, 36, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_855537372 {n : ℕ} (hlo : 855537372 ≤ n) (hhi : n ≤ 855888098) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 855888098 [30, 14, 42, 40, 6, 2, 38, 34, 12, 22, 78, 2, 16, 10, 6, 14, 48, 4, 26, 46, 108, 20, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_855888099 {n : ℕ} (hlo : 855888099 ≤ n) (hhi : n ≤ 856238970) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 856238970 [36, 6, 4, 8, 42, 8, 28, 38, 18, 16, 4, 66, 20, 4, 16, 34, 10, 8, 0, 18, 18, 12, 6, 76] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_856238971 {n : ℕ} (hlo : 856238971 ≤ n) (hhi : n ≤ 856589978) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 856589978 [12, 14, 10, 6, 4, 2, 6, 32, 88, 4, 8, 36, 2, 30, 4, 14, 0, 0, 24, 36, 18, 4, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_856589979 {n : ℕ} (hlo : 856589979 ≤ n) (hhi : n ≤ 856941021) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 856941021 [54, 44, 0, 32, 38, 10, 6, 14, 50, 30, 4, 2, 10, 22, 4, 0, 20, 0, 8, 24, 28, 0, 18, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_856941022 {n : ℕ} (hlo : 856941022 ≤ n) (hhi : n ≤ 857292164) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 857292164 [12, 34, 12, 20, 10, 38, 0, 8, 4, 8, 18, 4, 44, 28, 6, 8, 4, 18, 48, 20, 4, 0, 6, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_857292165 {n : ℕ} (hlo : 857292165 ≤ n) (hhi : n ≤ 857643368) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 857643368 [60, 38, 42, 2, 22, 14, 0, 2, 2, 16, 28, 24, 34, 14, 0, 22, 8, 2, 10, 2, 58, 0, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_857643369 {n : ℕ} (hlo : 857643369 ≤ n) (hhi : n ≤ 857994666) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 857994666 [16, 28, 6, 4, 6, 4, 8, 14, 12, 0, 22, 4, 26, 0, 58, 2, 4, 2, 12, 16, 32, 66, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_857994667 {n : ℕ} (hlo : 857994667 ≤ n) (hhi : n ≤ 858346022) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 858346022 [24, 10, 0, 2, 2, 52, 0, 20, 26, 18, 4, 4, 20, 4, 54, 16, 14, 14, 22, 38, 0, 12, 4, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_858346023 {n : ℕ} (hlo : 858346023 ≤ n) (hhi : n ≤ 858697407) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 858697407 [52, 20, 16, 14, 20, 30, 14, 8, 20, 24, 28, 32, 24, 22, 82, 4, 4, 34, 2, 16, 2, 4, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_858697408 {n : ℕ} (hlo : 858697408 ≤ n) (hhi : n ≤ 859048908) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 859048908 [2, 0, 34, 6, 4, 48, 4, 0, 4, 52, 4, 10, 14, 18, 14, 4, 6, 12, 58, 0, 14, 40, 30, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_859048909 {n : ℕ} (hlo : 859048909 ≤ n) (hhi : n ≤ 859400444) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 859400444 [14, 8, 6, 8, 68, 10, 2, 32, 42, 6, 14, 22, 30, 44, 0, 38, 10, 0, 12, 20, 4, 36, 14, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_859400445 {n : ℕ} (hlo : 859400445 ≤ n) (hhi : n ≤ 859752101) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 859752101 [6, 2, 8, 20, 26, 6, 32, 4, 6, 12, 20, 18, 2, 10, 88, 6, 4, 18, 6, 16, 20, 0, 22, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_859752102 {n : ℕ} (hlo : 859752102 ≤ n) (hhi : n ≤ 860103774) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 860103774 [24, 0, 14, 50, 22, 50, 6, 8, 2, 4, 18, 4, 20, 34, 18, 10, 2, 8, 6, 48, 48, 10, 68, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_860103775 {n : ℕ} (hlo : 860103775 ≤ n) (hhi : n ≤ 860455536) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 860455536 [2, 48, 28, 2, 6, 20, 26, 14, 10, 38, 6, 2, 28, 6, 38, 6, 2, 18, 26, 48, 10, 50, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_860455537 {n : ℕ} (hlo : 860455537 ≤ n) (hhi : n ≤ 860807369) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 860807369 [12, 16, 56, 78, 106, 2, 38, 20, 6, 4, 12, 4, 2, 22, 0, 2, 4, 0, 18, 2, 4, 0, 36, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_860807370 {n : ℕ} (hlo : 860807370 ≤ n) (hhi : n ≤ 861159329) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 861159329 [6, 6, 2, 38, 26, 20, 2, 4, 20, 22, 10, 20, 4, 16, 6, 10, 4, 4, 36, 42, 32, 6, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_861159330 {n : ℕ} (hlo : 861159330 ≤ n) (hhi : n ≤ 861511290) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 861511290 [30, 50, 12, 20, 10, 14, 8, 2, 6, 40, 0, 8, 0, 20, 10, 46, 0, 16, 44, 64, 8, 28, 38, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_861511291 {n : ℕ} (hlo : 861511291 ≤ n) (hhi : n ≤ 861863382) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 861863382 [12, 4, 0, 10, 18, 4, 0, 14, 14, 6, 52, 26, 4, 12, 20, 0, 2, 2, 10, 18, 14, 30, 36, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_861863383 {n : ℕ} (hlo : 861863383 ≤ n) (hhi : n ≤ 862215390) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 862215390 [42, 40, 12, 2, 56, 14, 10, 0, 16, 2, 28, 46, 6, 8, 66, 40, 10, 10, 78, 0, 44, 142, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_862215391 {n : ℕ} (hlo : 862215391 ≤ n) (hhi : n ≤ 862567604) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 862567604 [2, 6, 16, 6, 46, 36, 22, 8, 26, 26, 4, 6, 14, 12, 34, 32, 90, 0, 0, 4, 2, 10, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_862567605 {n : ℕ} (hlo : 862567605 ≤ n) (hhi : n ≤ 862919829) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 862919829 [10, 2, 8, 2, 4, 32, 2, 2, 84, 0, 14, 16, 18, 22, 100, 8, 72, 2, 20, 16, 14, 0, 42, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_862919830 {n : ℕ} (hlo : 862919830 ≤ n) (hhi : n ≤ 863272181) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 863272181 [0, 12, 8, 82, 6, 68, 2, 16, 0, 32, 6, 38, 6, 32, 10, 12, 16, 14, 0, 2, 10, 12, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_863272182 {n : ℕ} (hlo : 863272182 ≤ n) (hhi : n ≤ 863624634) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 863624634 [30, 24, 6, 34, 24, 14, 4, 12, 2, 8, 6, 14, 16, 0, 44, 28, 22, 6, 12, 4, 8, 6, 22, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_863624635 {n : ℕ} (hlo : 863624635 ≤ n) (hhi : n ≤ 863977137) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 863977137 [12, 2, 14, 2, 14, 24, 2, 28, 12, 50, 30, 22, 10, 4, 4, 32, 12, 26, 6, 18, 14, 42, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_863977138 {n : ℕ} (hlo : 863977138 ≤ n) (hhi : n ≤ 864329634) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 864329634 [42, 30, 26, 16, 14, 24, 8, 38, 2, 8, 54, 22, 58, 14, 54, 2, 12, 4, 10, 14, 72, 4, 12, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_864329635 {n : ℕ} (hlo : 864329635 ≤ n) (hhi : n ≤ 864682278) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 864682278 [30, 12, 2, 20, 32, 2, 2, 40, 30, 16, 2, 24, 2, 4, 10, 10, 12, 4, 10, 12, 32, 4, 44, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_864682279 {n : ℕ} (hlo : 864682279 ≤ n) (hhi : n ≤ 865034967) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 865034967 [0, 2, 8, 8, 32, 2, 20, 26, 68, 0, 4, 30, 14, 0, 82, 32, 16, 0, 42, 6, 24, 0, 4, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_865034968 {n : ℕ} (hlo : 865034968 ≤ n) (hhi : n ≤ 865387740) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 865387740 [2, 34, 4, 8, 0, 4, 2, 0, 2, 56, 40, 6, 2, 52, 48, 46, 8, 10, 0, 18, 6, 62, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_865387741 {n : ℕ} (hlo : 865387741 ≤ n) (hhi : n ≤ 865520068) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 865520068 [48, 12, 2, 16, 12, 8, 20, 2, 2] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h853784422 : n ≤ 854134871
  · exact covered_853784422 (by omega) h853784422
  by_cases h854134872 : n ≤ 854485379
  · exact covered_854134872 (by omega) h854134872
  by_cases h854485380 : n ≤ 854836019
  · exact covered_854485380 (by omega) h854485380
  by_cases h854836020 : n ≤ 855186668
  · exact covered_854836020 (by omega) h854836020
  by_cases h855186669 : n ≤ 855537371
  · exact covered_855186669 (by omega) h855186669
  by_cases h855537372 : n ≤ 855888098
  · exact covered_855537372 (by omega) h855537372
  by_cases h855888099 : n ≤ 856238970
  · exact covered_855888099 (by omega) h855888099
  by_cases h856238971 : n ≤ 856589978
  · exact covered_856238971 (by omega) h856238971
  by_cases h856589979 : n ≤ 856941021
  · exact covered_856589979 (by omega) h856589979
  by_cases h856941022 : n ≤ 857292164
  · exact covered_856941022 (by omega) h856941022
  by_cases h857292165 : n ≤ 857643368
  · exact covered_857292165 (by omega) h857292165
  by_cases h857643369 : n ≤ 857994666
  · exact covered_857643369 (by omega) h857643369
  by_cases h857994667 : n ≤ 858346022
  · exact covered_857994667 (by omega) h857994667
  by_cases h858346023 : n ≤ 858697407
  · exact covered_858346023 (by omega) h858346023
  by_cases h858697408 : n ≤ 859048908
  · exact covered_858697408 (by omega) h858697408
  by_cases h859048909 : n ≤ 859400444
  · exact covered_859048909 (by omega) h859048909
  by_cases h859400445 : n ≤ 859752101
  · exact covered_859400445 (by omega) h859400445
  by_cases h859752102 : n ≤ 860103774
  · exact covered_859752102 (by omega) h859752102
  by_cases h860103775 : n ≤ 860455536
  · exact covered_860103775 (by omega) h860103775
  by_cases h860455537 : n ≤ 860807369
  · exact covered_860455537 (by omega) h860455537
  by_cases h860807370 : n ≤ 861159329
  · exact covered_860807370 (by omega) h860807370
  by_cases h861159330 : n ≤ 861511290
  · exact covered_861159330 (by omega) h861159330
  by_cases h861511291 : n ≤ 861863382
  · exact covered_861511291 (by omega) h861511291
  by_cases h861863383 : n ≤ 862215390
  · exact covered_861863383 (by omega) h861863383
  by_cases h862215391 : n ≤ 862567604
  · exact covered_862215391 (by omega) h862215391
  by_cases h862567605 : n ≤ 862919829
  · exact covered_862567605 (by omega) h862567605
  by_cases h862919830 : n ≤ 863272181
  · exact covered_862919830 (by omega) h862919830
  by_cases h863272182 : n ≤ 863624634
  · exact covered_863272182 (by omega) h863272182
  by_cases h863624635 : n ≤ 863977137
  · exact covered_863624635 (by omega) h863624635
  by_cases h863977138 : n ≤ 864329634
  · exact covered_863977138 (by omega) h863977138
  by_cases h864329635 : n ≤ 864682278
  · exact covered_864329635 (by omega) h864329635
  by_cases h864682279 : n ≤ 865034967
  · exact covered_864682279 (by omega) h864682279
  by_cases h865034968 : n ≤ 865387740
  · exact covered_865034968 (by omega) h865034968
  exact covered_865387741 (by omega) hhi
