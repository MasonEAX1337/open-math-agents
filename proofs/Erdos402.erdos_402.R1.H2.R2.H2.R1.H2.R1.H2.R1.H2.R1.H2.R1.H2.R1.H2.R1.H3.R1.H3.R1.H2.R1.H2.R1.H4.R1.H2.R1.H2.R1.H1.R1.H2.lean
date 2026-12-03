import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Prime windows from 392,356,991 through 400,323,969
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_392356991 {n : ℕ} (hlo : 392356991 ≤ n) (hhi : n ≤ 392594518) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 392594518 [14, 4, 34, 16, 42, 14, 36, 0, 4, 20, 34, 0, 12, 36, 0, 38, 34, 38, 18, 2, 22, 0, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_392594519 {n : ℕ} (hlo : 392594519 ≤ n) (hhi : n ≤ 392832172) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 392832172 [14, 10, 16, 6, 8, 36, 16, 4, 0, 18, 6, 10, 12, 44, 4, 0, 22, 20, 14, 20, 6, 28, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_392832173 {n : ℕ} (hlo : 392832173 ≤ n) (hhi : n ≤ 393069835) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 393069835 [14, 22, 30, 38, 0, 4, 16, 14, 2, 6, 16, 12, 14, 34, 24, 26, 44, 8, 6, 26, 56, 2, 40, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_393069836 {n : ℕ} (hlo : 393069836 ≤ n) (hhi : n ≤ 393307660) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 393307660 [14, 18, 4, 8, 10, 0, 4, 32, 0, 14, 10, 20, 16, 24, 14, 0, 8, 8, 8, 14, 8, 14, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_393307661 {n : ℕ} (hlo : 393307661 ≤ n) (hhi : n ≤ 393545476) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 393545476 [62, 52, 4, 22, 34, 16, 16, 0, 28, 0, 12, 24, 32, 0, 6, 12, 6, 16, 0, 4, 2, 38, 50, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_393545477 {n : ℕ} (hlo : 393545477 ≤ n) (hhi : n ≤ 393783359) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 393783359 [4, 8, 28, 0, 4, 8, 48, 2, 2, 10, 98, 6, 48, 10, 8, 22, 14, 8, 22, 42, 14, 8, 32, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_393783360 {n : ℕ} (hlo : 393783360 ≤ n) (hhi : n ≤ 394021315) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 394021315 [12, 22, 44, 42, 4, 4, 4, 86, 12, 0, 6, 6, 2, 46, 8, 4, 20, 20, 10, 14, 26, 24, 26, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_394021316 {n : ℕ} (hlo : 394021316 ≤ n) (hhi : n ≤ 394259393) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 394259393 [4, 16, 2, 16, 28, 12, 8, 28, 32, 18, 0, 6, 18, 24, 0, 42, 18, 20, 16, 12, 14, 10, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_394259394 {n : ℕ} (hlo : 394259394 ≤ n) (hhi : n ≤ 394497545) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 394497545 [24, 4, 14, 0, 14, 10, 16, 4, 8, 0, 10, 36, 2, 12, 6, 10, 22, 2, 84, 20, 14, 4, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_394497546 {n : ℕ} (hlo : 394497546 ≤ n) (hhi : n ≤ 394735726) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 394735726 [42, 4, 40, 8, 0, 58, 22, 38, 24, 2, 12, 4, 18, 2, 18, 16, 14, 40, 0, 4, 0, 8, 8, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_394735727 {n : ℕ} (hlo : 394735727 ≤ n) (hhi : n ≤ 394973939) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 394973939 [52, 14, 16, 40, 12, 10, 20, 10, 44, 22, 2, 12, 0, 24, 16, 2, 36, 8, 32, 14, 22, 2, 36, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_394973940 {n : ℕ} (hlo : 394973940 ≤ n) (hhi : n ≤ 395212246) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 395212246 [10, 58, 0, 16, 76, 8, 34, 10, 14, 24, 4, 6, 20, 6, 0, 22, 8, 10, 30, 16, 20, 0, 50, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_395212247 {n : ℕ} (hlo : 395212247 ≤ n) (hhi : n ≤ 395450660) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 395450660 [22, 14, 12, 8, 18, 16, 2, 16, 14, 22, 18, 0, 32, 4, 48, 30, 2, 34, 8, 12, 4, 12, 10, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_395450661 {n : ℕ} (hlo : 395450661 ≤ n) (hhi : n ≤ 395689091) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 395689091 [4, 6, 10, 16, 14, 12, 34, 52, 0, 6, 0, 22, 114, 48, 0, 0, 32, 2, 44, 26, 4, 20, 24, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_395689092 {n : ℕ} (hlo : 395689092 ≤ n) (hhi : n ≤ 395927669) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 395927669 [4, 0, 8, 0, 4, 10, 20, 16, 2, 22, 0, 62, 6, 0, 48, 30, 44, 38, 6, 8, 8, 2, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_395927670 {n : ℕ} (hlo : 395927670 ≤ n) (hhi : n ≤ 396166337) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 396166337 [6, 20, 0, 16, 8, 6, 4, 8, 0, 42, 26, 0, 6, 42, 6, 36, 0, 10, 62, 0, 4, 0, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_396166338 {n : ℕ} (hlo : 396166338 ≤ n) (hhi : n ≤ 396404876) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 396404876 [88, 4, 54, 8, 66, 14, 6, 8, 44, 18, 4, 6, 14, 18, 22, 0, 4, 92, 0, 44, 20, 164, 2, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_396404877 {n : ℕ} (hlo : 396404877 ≤ n) (hhi : n ≤ 396643673) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 396643673 [0, 52, 14, 4, 18, 32, 4, 4, 0, 8, 12, 18, 18, 10, 2, 16, 22, 36, 10, 2, 0, 10, 0, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_396643674 {n : ℕ} (hlo : 396643674 ≤ n) (hhi : n ≤ 396882530) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 396882530 [18, 8, 4, 18, 10, 2, 22, 0, 54, 4, 6, 8, 0, 10, 0, 48, 14, 32, 20, 14, 44, 2, 32, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_396882531 {n : ℕ} (hlo : 396882531 ≤ n) (hhi : n ≤ 397121503) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 397121503 [10, 12, 4, 8, 6, 8, 0, 14, 0, 6, 32, 24, 16, 24, 0, 0, 2, 4, 2, 14, 24, 28, 18, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_397121504 {n : ℕ} (hlo : 397121504 ≤ n) (hhi : n ≤ 397360439) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 397360439 [28, 8, 22, 40, 36, 22, 8, 22, 2, 22, 54, 2, 60, 30, 16, 2, 0, 14, 16, 6, 4, 80, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_397360440 {n : ℕ} (hlo : 397360440 ≤ n) (hhi : n ≤ 397599469) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 397599469 [10, 6, 16, 16, 26, 34, 90, 10, 70, 6, 8, 0, 30, 0, 12, 10, 2, 10, 6, 10, 14, 18, 22, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_397599470 {n : ℕ} (hlo : 397599470 ≤ n) (hhi : n ≤ 397838615) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 397838615 [26, 6, 2, 0, 4, 20, 24, 44, 12, 6, 0, 42, 0, 0, 42, 20, 6, 10, 12, 40, 0, 4, 14, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_397838616 {n : ℕ} (hlo : 397838616 ≤ n) (hhi : n ≤ 398077880) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 398077880 [4, 12, 10, 10, 8, 18, 10, 2, 24, 8, 0, 28, 14, 0, 18, 4, 10, 18, 2, 8, 10, 30, 14, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_398077881 {n : ℕ} (hlo : 398077881 ≤ n) (hhi : n ≤ 398317208) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 398317208 [12, 2, 42, 16, 14, 12, 38, 0, 6, 0, 28, 14, 24, 0, 22, 6, 8, 22, 6, 8, 4, 2, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_398317209 {n : ℕ} (hlo : 398317209 ≤ n) (hhi : n ≤ 398556548) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 398556548 [6, 20, 18, 34, 22, 8, 16, 6, 58, 0, 12, 38, 6, 24, 0, 4, 28, 8, 6, 22, 8, 20, 26, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_398556549 {n : ℕ} (hlo : 398556549 ≤ n) (hhi : n ≤ 398795900) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 398795900 [30, 16, 2, 16, 16, 16, 24, 20, 80, 18, 52, 2, 0, 22, 18, 24, 4, 2, 24, 44, 32, 20, 32, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_398795901 {n : ℕ} (hlo : 398795901 ≤ n) (hhi : n ≤ 399035380) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 399035380 [12, 4, 10, 10, 22, 4, 22, 8, 20, 10, 14, 18, 24, 82, 0, 60, 10, 20, 12, 26, 8, 10, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_399035381 {n : ℕ} (hlo : 399035381 ≤ n) (hhi : n ≤ 399274991) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 399274991 [10, 56, 22, 0, 14, 12, 22, 4, 4, 0, 24, 0, 6, 20, 16, 18, 32, 4, 8, 14, 8, 8, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_399274992 {n : ℕ} (hlo : 399274992 ≤ n) (hhi : n ≤ 399514619) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 399514619 [30, 28, 20, 36, 2, 36, 64, 26, 12, 6, 12, 6, 2, 0, 4, 12, 4, 24, 10, 0, 2, 34, 38, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_399514620 {n : ℕ} (hlo : 399514620 ≤ n) (hhi : n ≤ 399754399) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 399754399 [6, 2, 22, 10, 0, 10, 10, 26, 26, 0, 12, 6, 10, 38, 16, 0, 8, 10, 2, 8, 12, 2, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_399754400 {n : ℕ} (hlo : 399754400 ≤ n) (hhi : n ≤ 399994156) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 399994156 [8, 0, 50, 0, 22, 16, 8, 58, 6, 0, 48, 74, 30, 0, 16, 30, 2, 20, 8, 20, 8, 10, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_399994157 {n : ℕ} (hlo : 399994157 ≤ n) (hhi : n ≤ 400234033) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 400234033 [22, 80, 16, 10, 0, 2, 34, 6, 4, 32, 0, 0, 18, 6, 12, 0, 42, 14, 10, 6, 2, 8, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_400234034 {n : ℕ} (hlo : 400234034 ≤ n) (hhi : n ≤ 400323969) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 400323969 [38, 58, 24, 8, 4, 22, 0, 32, 18] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h392356991 : n ≤ 392594518
  · exact covered_392356991 (by omega) h392356991
  by_cases h392594519 : n ≤ 392832172
  · exact covered_392594519 (by omega) h392594519
  by_cases h392832173 : n ≤ 393069835
  · exact covered_392832173 (by omega) h392832173
  by_cases h393069836 : n ≤ 393307660
  · exact covered_393069836 (by omega) h393069836
  by_cases h393307661 : n ≤ 393545476
  · exact covered_393307661 (by omega) h393307661
  by_cases h393545477 : n ≤ 393783359
  · exact covered_393545477 (by omega) h393545477
  by_cases h393783360 : n ≤ 394021315
  · exact covered_393783360 (by omega) h393783360
  by_cases h394021316 : n ≤ 394259393
  · exact covered_394021316 (by omega) h394021316
  by_cases h394259394 : n ≤ 394497545
  · exact covered_394259394 (by omega) h394259394
  by_cases h394497546 : n ≤ 394735726
  · exact covered_394497546 (by omega) h394497546
  by_cases h394735727 : n ≤ 394973939
  · exact covered_394735727 (by omega) h394735727
  by_cases h394973940 : n ≤ 395212246
  · exact covered_394973940 (by omega) h394973940
  by_cases h395212247 : n ≤ 395450660
  · exact covered_395212247 (by omega) h395212247
  by_cases h395450661 : n ≤ 395689091
  · exact covered_395450661 (by omega) h395450661
  by_cases h395689092 : n ≤ 395927669
  · exact covered_395689092 (by omega) h395689092
  by_cases h395927670 : n ≤ 396166337
  · exact covered_395927670 (by omega) h395927670
  by_cases h396166338 : n ≤ 396404876
  · exact covered_396166338 (by omega) h396166338
  by_cases h396404877 : n ≤ 396643673
  · exact covered_396404877 (by omega) h396404877
  by_cases h396643674 : n ≤ 396882530
  · exact covered_396643674 (by omega) h396643674
  by_cases h396882531 : n ≤ 397121503
  · exact covered_396882531 (by omega) h396882531
  by_cases h397121504 : n ≤ 397360439
  · exact covered_397121504 (by omega) h397121504
  by_cases h397360440 : n ≤ 397599469
  · exact covered_397360440 (by omega) h397360440
  by_cases h397599470 : n ≤ 397838615
  · exact covered_397599470 (by omega) h397599470
  by_cases h397838616 : n ≤ 398077880
  · exact covered_397838616 (by omega) h397838616
  by_cases h398077881 : n ≤ 398317208
  · exact covered_398077881 (by omega) h398077881
  by_cases h398317209 : n ≤ 398556548
  · exact covered_398317209 (by omega) h398317209
  by_cases h398556549 : n ≤ 398795900
  · exact covered_398556549 (by omega) h398556549
  by_cases h398795901 : n ≤ 399035380
  · exact covered_398795901 (by omega) h398795901
  by_cases h399035381 : n ≤ 399274991
  · exact covered_399035381 (by omega) h399035381
  by_cases h399274992 : n ≤ 399514619
  · exact covered_399274992 (by omega) h399274992
  by_cases h399514620 : n ≤ 399754399
  · exact covered_399514620 (by omega) h399514620
  by_cases h399754400 : n ≤ 399994156
  · exact covered_399754400 (by omega) h399754400
  by_cases h399994157 : n ≤ 400234033
  · exact covered_399994157 (by omega) h399994157
  exact covered_400234034 (by omega) hhi
