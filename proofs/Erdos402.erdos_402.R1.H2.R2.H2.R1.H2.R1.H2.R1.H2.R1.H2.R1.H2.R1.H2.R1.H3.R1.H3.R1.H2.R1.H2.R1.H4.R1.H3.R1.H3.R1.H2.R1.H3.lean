import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

/-!
# Prime windows from 913,296,187 through 925,448,287
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_913296187 {n : ℕ} (hlo : 913296187 ≤ n) (hhi : n ≤ 913658633) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 913658633 [44, 30, 10, 14, 14, 12, 10, 48, 14, 34, 8, 14, 34, 16, 8, 42, 26, 6, 2, 12, 58, 6, 0, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_913658634 {n : ℕ} (hlo : 913658634 ≤ n) (hhi : n ≤ 914021090) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 914021090 [4, 50, 6, 18, 26, 36, 8, 4, 26, 24, 8, 88, 16, 28, 4, 4, 10, 40, 52, 16, 42, 24, 94, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_914021091 {n : ℕ} (hlo : 914021091 ≤ n) (hhi : n ≤ 914383749) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 914383749 [10, 8, 10, 2, 2, 62, 14, 42, 10, 30, 46, 12, 0, 22, 2, 0, 38, 18, 2, 4, 18, 6, 6, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_914383750 {n : ℕ} (hlo : 914383750 ≤ n) (hhi : n ≤ 914746449) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 914746449 [2, 34, 0, 30, 28, 6, 28, 60, 22, 8, 14, 6, 10, 54, 4, 76, 2, 18, 2, 4, 8, 10, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_914746450 {n : ℕ} (hlo : 914746450 ≤ n) (hhi : n ≤ 915109220) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 915109220 [48, 8, 6, 12, 30, 16, 18, 2, 34, 32, 0, 8, 10, 16, 28, 6, 68, 12, 40, 20, 6, 2, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_915109221 {n : ℕ} (hlo : 915109221 ≤ n) (hhi : n ≤ 915472113) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 915472113 [4, 8, 12, 36, 2, 0, 8, 4, 42, 26, 2, 4, 14, 22, 10, 70, 12, 2, 24, 2, 2, 18, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_915472114 {n : ℕ} (hlo : 915472114 ≤ n) (hhi : n ≤ 915834936) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 915834936 [30, 38, 4, 132, 20, 28, 0, 20, 76, 0, 52, 2, 32, 24, 10, 4, 16, 8, 22, 16, 24, 26, 16, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_915834937 {n : ℕ} (hlo : 915834937 ≤ n) (hhi : n ≤ 916197971) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 916197971 [2, 16, 6, 8, 18, 10, 0, 10, 26, 56, 8, 12, 6, 32, 0, 8, 16, 10, 18, 28, 6, 40, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_916197972 {n : ℕ} (hlo : 916197972 ≤ n) (hhi : n ≤ 916560984) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 916560984 [10, 30, 44, 22, 20, 20, 2, 64, 44, 30, 32, 22, 2, 46, 6, 40, 2, 28, 16, 4, 26, 10, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_916560985 {n : ℕ} (hlo : 916560985 ≤ n) (hhi : n ≤ 916924146) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 916924146 [6, 0, 2, 36, 0, 8, 22, 44, 8, 2, 2, 14, 8, 22, 18, 28, 2, 0, 10, 22, 52, 36, 6, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_916924147 {n : ℕ} (hlo : 916924147 ≤ n) (hhi : n ≤ 917287374) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 917287374 [20, 6, 0, 66, 8, 18, 40, 20, 12, 4, 0, 16, 14, 10, 12, 16, 22, 2, 24, 26, 20, 6, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_917287375 {n : ℕ} (hlo : 917287375 ≤ n) (hhi : n ≤ 917650721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 917650721 [6, 8, 0, 22, 10, 60, 10, 8, 2, 6, 10, 0, 10, 16, 4, 0, 14, 6, 34, 4, 10, 0, 24, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_917650722 {n : ℕ} (hlo : 917650722 ≤ n) (hhi : n ≤ 918014091) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 918014091 [4, 24, 0, 36, 16, 24, 16, 0, 22, 8, 0, 10, 2, 2, 0, 8, 72, 14, 22, 24, 2, 6, 42, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_918014092 {n : ℕ} (hlo : 918014092 ≤ n) (hhi : n ≤ 918377478) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 918377478 [42, 44, 18, 18, 0, 14, 30, 26, 20, 10, 6, 56, 44, 4, 4, 12, 4, 20, 48, 10, 4, 6, 6, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_918377479 {n : ℕ} (hlo : 918377479 ≤ n) (hhi : n ≤ 918740954) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 918740954 [8, 12, 12, 10, 8, 6, 8, 20, 22, 8, 12, 20, 28, 14, 0, 40, 26, 48, 14, 100, 0, 0, 36, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_918740955 {n : ℕ} (hlo : 918740955 ≤ n) (hhi : n ≤ 919104482) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 919104482 [6, 16, 30, 44, 48, 14, 0, 2, 26, 58, 26, 6, 64, 22, 8, 10, 34, 18, 34, 2, 12, 4, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_919104483 {n : ℕ} (hlo : 919104483 ≤ n) (hhi : n ≤ 919468100) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 919468100 [6, 16, 8, 40, 20, 18, 2, 10, 26, 104, 6, 2, 8, 12, 2, 16, 48, 10, 2, 18, 2, 30, 42, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_919468101 {n : ℕ} (hlo : 919468101 ≤ n) (hhi : n ≤ 919831871) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 919831871 [0, 24, 46, 2, 4, 4, 20, 24, 4, 2, 6, 20, 2, 54, 2, 6, 8, 4, 4, 4, 30, 30, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_919831872 {n : ℕ} (hlo : 919831872 ≤ n) (hhi : n ≤ 920195672) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 920195672 [0, 12, 18, 22, 24, 10, 0, 4, 20, 12, 20, 46, 14, 4, 32, 6, 22, 4, 14, 4, 40, 8, 54, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_920195673 {n : ℕ} (hlo : 920195673 ≤ n) (hhi : n ≤ 920559534) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 920559534 [6, 6, 6, 12, 0, 8, 0, 28, 14, 42, 34, 12, 38, 66, 40, 14, 24, 2, 12, 20, 0, 0, 0, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_920559535 {n : ℕ} (hlo : 920559535 ≤ n) (hhi : n ≤ 920923472) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 920923472 [0, 12, 12, 14, 0, 6, 20, 16, 0, 20, 2, 16, 14, 10, 8, 58, 24, 26, 24, 28, 16, 10, 50, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_920923473 {n : ℕ} (hlo : 920923473 ≤ n) (hhi : n ≤ 921287426) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 921287426 [24, 10, 48, 0, 38, 8, 60, 16, 26, 0, 10, 0, 8, 4, 6, 16, 4, 92, 0, 8, 48, 52, 36, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_921287427 {n : ℕ} (hlo : 921287427 ≤ n) (hhi : n ≤ 921651558) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 921651558 [10, 8, 6, 18, 0, 14, 18, 46, 24, 4, 8, 38, 2, 20, 34, 10, 10, 0, 8, 4, 0, 12, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_921651559 {n : ℕ} (hlo : 921651559 ≤ n) (hhi : n ≤ 922015704) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 922015704 [0, 14, 36, 18, 0, 8, 8, 8, 30, 26, 4, 26, 38, 2, 4, 12, 28, 4, 10, 56, 6, 46, 14, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_922015705 {n : ℕ} (hlo : 922015705 ≤ n) (hhi : n ≤ 922379945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 922379945 [30, 62, 6, 36, 10, 34, 2, 8, 6, 10, 18, 4, 8, 4, 10, 8, 30, 10, 8, 12, 32, 18, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_922379946 {n : ℕ} (hlo : 922379946 ≤ n) (hhi : n ≤ 922744253) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 922744253 [4, 8, 0, 4, 62, 6, 2, 4, 8, 20, 2, 6, 2, 52, 16, 6, 16, 26, 54, 52, 8, 8, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_922744254 {n : ℕ} (hlo : 922744254 ≤ n) (hhi : n ≤ 923108607) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 923108607 [54, 34, 12, 12, 6, 20, 8, 4, 0, 22, 0, 20, 38, 0, 16, 22, 22, 58, 4, 8, 22, 6, 26, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_923108608 {n : ℕ} (hlo : 923108608 ≤ n) (hhi : n ≤ 923473050) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 923473050 [36, 32, 12, 4, 50, 2, 6, 10, 2, 8, 24, 20, 10, 4, 14, 22, 6, 56, 52, 4, 10, 0, 6, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_923473051 {n : ℕ} (hlo : 923473051 ≤ n) (hhi : n ≤ 923837568) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 923837568 [2, 10, 0, 0, 18, 26, 10, 2, 30, 4, 32, 50, 0, 4, 24, 26, 34, 48, 4, 10, 8, 2, 16, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_923837569 {n : ℕ} (hlo : 923837569 ≤ n) (hhi : n ≤ 924202170) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 924202170 [6, 50, 12, 0, 12, 18, 22, 2, 24, 16, 20, 26, 6, 24, 8, 0, 2, 16, 12, 26, 34, 0, 30, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_924202171 {n : ℕ} (hlo : 924202171 ≤ n) (hhi : n ≤ 924566813) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 924566813 [12, 12, 0, 12, 32, 8, 2, 20, 20, 0, 22, 0, 4, 20, 6, 16, 32, 0, 40, 32, 22, 26, 30, 66] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_924566814 {n : ℕ} (hlo : 924566814 ≤ n) (hhi : n ≤ 924931508) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 924931508 [6, 0, 10, 56, 60, 18, 2, 26, 8, 2, 14, 16, 18, 4, 54, 62, 18, 26, 18, 4, 40, 0, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_924931509 {n : ℕ} (hlo : 924931509 ≤ n) (hhi : n ≤ 925296291) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 925296291 [18, 0, 30, 22, 6, 40, 32, 6, 20, 20, 2, 22, 32, 2, 6, 34, 40, 38, 16, 24, 22, 6, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_925296292 {n : ℕ} (hlo : 925296292 ≤ n) (hhi : n ≤ 925448287) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 925448287 [6, 24, 140, 0, 0, 2, 12, 22, 2, 12] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases h913296187 : n ≤ 913658633
  · exact covered_913296187 (by omega) h913296187
  by_cases h913658634 : n ≤ 914021090
  · exact covered_913658634 (by omega) h913658634
  by_cases h914021091 : n ≤ 914383749
  · exact covered_914021091 (by omega) h914021091
  by_cases h914383750 : n ≤ 914746449
  · exact covered_914383750 (by omega) h914383750
  by_cases h914746450 : n ≤ 915109220
  · exact covered_914746450 (by omega) h914746450
  by_cases h915109221 : n ≤ 915472113
  · exact covered_915109221 (by omega) h915109221
  by_cases h915472114 : n ≤ 915834936
  · exact covered_915472114 (by omega) h915472114
  by_cases h915834937 : n ≤ 916197971
  · exact covered_915834937 (by omega) h915834937
  by_cases h916197972 : n ≤ 916560984
  · exact covered_916197972 (by omega) h916197972
  by_cases h916560985 : n ≤ 916924146
  · exact covered_916560985 (by omega) h916560985
  by_cases h916924147 : n ≤ 917287374
  · exact covered_916924147 (by omega) h916924147
  by_cases h917287375 : n ≤ 917650721
  · exact covered_917287375 (by omega) h917287375
  by_cases h917650722 : n ≤ 918014091
  · exact covered_917650722 (by omega) h917650722
  by_cases h918014092 : n ≤ 918377478
  · exact covered_918014092 (by omega) h918014092
  by_cases h918377479 : n ≤ 918740954
  · exact covered_918377479 (by omega) h918377479
  by_cases h918740955 : n ≤ 919104482
  · exact covered_918740955 (by omega) h918740955
  by_cases h919104483 : n ≤ 919468100
  · exact covered_919104483 (by omega) h919104483
  by_cases h919468101 : n ≤ 919831871
  · exact covered_919468101 (by omega) h919468101
  by_cases h919831872 : n ≤ 920195672
  · exact covered_919831872 (by omega) h919831872
  by_cases h920195673 : n ≤ 920559534
  · exact covered_920195673 (by omega) h920195673
  by_cases h920559535 : n ≤ 920923472
  · exact covered_920559535 (by omega) h920559535
  by_cases h920923473 : n ≤ 921287426
  · exact covered_920923473 (by omega) h920923473
  by_cases h921287427 : n ≤ 921651558
  · exact covered_921287427 (by omega) h921287427
  by_cases h921651559 : n ≤ 922015704
  · exact covered_921651559 (by omega) h921651559
  by_cases h922015705 : n ≤ 922379945
  · exact covered_922015705 (by omega) h922015705
  by_cases h922379946 : n ≤ 922744253
  · exact covered_922379946 (by omega) h922379946
  by_cases h922744254 : n ≤ 923108607
  · exact covered_922744254 (by omega) h922744254
  by_cases h923108608 : n ≤ 923473050
  · exact covered_923108608 (by omega) h923108608
  by_cases h923473051 : n ≤ 923837568
  · exact covered_923473051 (by omega) h923473051
  by_cases h923837569 : n ≤ 924202170
  · exact covered_923837569 (by omega) h923837569
  by_cases h924202171 : n ≤ 924566813
  · exact covered_924202171 (by omega) h924202171
  by_cases h924566814 : n ≤ 924931508
  · exact covered_924566814 (by omega) h924566814
  by_cases h924931509 : n ≤ 925296291
  · exact covered_924931509 (by omega) h924931509
  exact covered_925296292 (by omega) hhi
