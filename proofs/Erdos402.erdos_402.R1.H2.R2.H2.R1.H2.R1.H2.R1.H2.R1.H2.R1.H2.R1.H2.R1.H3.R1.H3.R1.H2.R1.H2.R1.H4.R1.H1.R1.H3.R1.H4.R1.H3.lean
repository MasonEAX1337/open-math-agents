import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1

/-!
# Prime windows from 289,173,722 through 296,026,829
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_289173722 {n : ℕ} (hlo : 289173722 ≤ n) (hhi : n ≤ 289377664) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 289377664 [34, 8, 2, 22, 16, 14, 28, 24, 14, 16, 0, 0, 18, 24, 16, 0, 6, 56, 0, 2, 2, 0, 38, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_289377665 {n : ℕ} (hlo : 289377665 ≤ n) (hhi : n ≤ 289581658) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 289581658 [58, 0, 4, 26, 30, 10, 34, 10, 14, 48, 4, 6, 6, 16, 0, 26, 22, 20, 6, 20, 6, 2, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_289581659 {n : ℕ} (hlo : 289581659 ≤ n) (hhi : n ≤ 289785718) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 289785718 [4, 0, 58, 2, 22, 16, 42, 22, 10, 10, 10, 60, 48, 6, 4, 0, 8, 12, 4, 2, 50, 4, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_289785719 {n : ℕ} (hlo : 289785719 ≤ n) (hhi : n ≤ 289989844) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 289989844 [34, 6, 2, 12, 2, 6, 8, 12, 8, 28, 18, 18, 12, 42, 6, 18, 10, 38, 16, 34, 8, 66, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_289989845 {n : ℕ} (hlo : 289989845 ≤ n) (hhi : n ≤ 290194036) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 290194036 [10, 2, 0, 40, 88, 42, 16, 28, 8, 12, 22, 12, 6, 12, 0, 18, 10, 38, 22, 4, 12, 4, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_290194037 {n : ℕ} (hlo : 290194037 ≤ n) (hhi : n ≤ 290398264) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 290398264 [10, 20, 2, 20, 36, 8, 0, 20, 0, 2, 0, 30, 22, 26, 6, 18, 106, 0, 50, 8, 30, 20, 56, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_290398265 {n : ℕ} (hlo : 290398265 ≤ n) (hhi : n ≤ 290602650) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 290602650 [10, 50, 0, 10, 10, 16, 10, 10, 4, 18, 16, 4, 2, 6, 0, 0, 12, 18, 36, 42, 2, 10, 20, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_290602651 {n : ℕ} (hlo : 290602651 ≤ n) (hhi : n ≤ 290807097) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 290807097 [0, 10, 0, 28, 10, 0, 10, 16, 14, 58, 0, 4, 12, 30, 50, 16, 18, 14, 0, 26, 6, 2, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_290807098 {n : ℕ} (hlo : 290807098 ≤ n) (hhi : n ≤ 291011584) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 291011584 [14, 2, 18, 4, 28, 24, 20, 66, 10, 32, 4, 0, 8, 4, 6, 24, 32, 24, 18, 26, 2, 6, 20, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_291011585 {n : ℕ} (hlo : 291011585 ≤ n) (hhi : n ≤ 291216199) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 291216199 [8, 2, 2, 12, 20, 4, 16, 6, 44, 6, 8, 18, 26, 6, 0, 18, 4, 2, 12, 8, 0, 64, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_291216200 {n : ℕ} (hlo : 291216200 ≤ n) (hhi : n ≤ 291420729) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 291420729 [8, 80, 14, 16, 16, 48, 38, 34, 4, 48, 10, 18, 28, 24, 0, 20, 12, 16, 8, 48, 38, 34, 42, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_291420730 {n : ℕ} (hlo : 291420730 ≤ n) (hhi : n ≤ 291625438) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 291625438 [8, 14, 18, 46, 4, 18, 32, 6, 10, 2, 0, 6, 10, 0, 12, 12, 0, 0, 48, 58, 12, 4, 8, 66] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_291625439 {n : ℕ} (hlo : 291625439 ≤ n) (hhi : n ≤ 291830190) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 291830190 [10, 24, 62, 0, 8, 76, 12, 2, 12, 4, 56, 48, 6, 18, 12, 20, 4, 24, 32, 6, 4, 2, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_291830191 {n : ℕ} (hlo : 291830191 ≤ n) (hhi : n ≤ 292035084) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 292035084 [12, 4, 0, 0, 16, 44, 18, 8, 0, 86, 0, 0, 16, 0, 2, 4, 26, 18, 18, 12, 8, 10, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_292035085 {n : ℕ} (hlo : 292035085 ≤ n) (hhi : n ≤ 292239972) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 292239972 [26, 0, 46, 10, 4, 8, 46, 6, 58, 8, 22, 14, 18, 12, 6, 54, 4, 24, 30, 28, 2, 6, 10, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_292239973 {n : ℕ} (hlo : 292239973 ≤ n) (hhi : n ≤ 292444980) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 292444980 [2, 26, 30, 16, 18, 10, 4, 4, 52, 2, 4, 6, 48, 36, 30, 0, 6, 0, 36, 10, 2, 12, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_292444981 {n : ℕ} (hlo : 292444981 ≤ n) (hhi : n ≤ 292649994) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 292649994 [2, 54, 32, 54, 10, 2, 24, 10, 44, 18, 8, 42, 18, 6, 26, 16, 30, 24, 12, 28, 2, 18, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_292649995 {n : ℕ} (hlo : 292649995 ≤ n) (hhi : n ≤ 292855173) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 292855173 [0, 4, 30, 48, 4, 2, 18, 2, 30, 14, 0, 18, 22, 38, 0, 16, 0, 0, 8, 8, 14, 18, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_292855174 {n : ℕ} (hlo : 292855174 ≤ n) (hhi : n ≤ 293060359) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 293060359 [8, 60, 14, 16, 46, 12, 2, 24, 10, 32, 30, 4, 14, 6, 0, 58, 6, 24, 8, 6, 10, 6, 28, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_293060360 {n : ℕ} (hlo : 293060360 ≤ n) (hhi : n ≤ 293265721) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 293265721 [20, 16, 20, 2, 12, 2, 6, 2, 18, 2, 16, 32, 6, 10, 0, 8, 0, 4, 0, 8, 22, 8, 18, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_293265722 {n : ℕ} (hlo : 293265722 ≤ n) (hhi : n ≤ 293471052) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 293471052 [16, 14, 8, 4, 26, 4, 6, 40, 2, 0, 52, 46, 8, 24, 16, 32, 12, 58, 24, 0, 2, 22, 8, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_293471053 {n : ℕ} (hlo : 293471053 ≤ n) (hhi : n ≤ 293676448) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 293676448 [26, 0, 10, 48, 0, 8, 18, 8, 24, 2, 16, 22, 30, 12, 18, 8, 4, 12, 18, 24, 4, 18, 82, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_293676449 {n : ℕ} (hlo : 293676449 ≤ n) (hhi : n ≤ 293881918) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 293881918 [8, 58, 0, 2, 6, 20, 18, 22, 8, 36, 32, 0, 4, 0, 56, 12, 60, 4, 20, 48, 18, 2, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_293881919 {n : ℕ} (hlo : 293881919 ≤ n) (hhi : n ≤ 294087534) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 294087534 [46, 12, 4, 24, 30, 38, 4, 4, 0, 20, 12, 16, 12, 10, 0, 8, 0, 4, 6, 18, 4, 20, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_294087535 {n : ℕ} (hlo : 294087535 ≤ n) (hhi : n ≤ 294293148) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 294293148 [0, 2, 8, 16, 8, 76, 12, 22, 28, 20, 0, 10, 16, 44, 16, 36, 68, 10, 0, 2, 32, 6, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_294293149 {n : ℕ} (hlo : 294293149 ≤ n) (hhi : n ≤ 294498882) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 294498882 [38, 6, 32, 20, 30, 2, 34, 28, 12, 4, 4, 16, 10, 0, 12, 14, 0, 0, 4, 2, 32, 0, 14, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_294498883 {n : ℕ} (hlo : 294498883 ≤ n) (hhi : n ≤ 294704668) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 294704668 [2, 6, 10, 0, 6, 22, 8, 4, 52, 46, 4, 4, 12, 0, 8, 22, 6, 56, 4, 0, 50, 14, 10, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_294704669 {n : ℕ} (hlo : 294704669 ≤ n) (hhi : n ≤ 294910600) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 294910600 [4, 0, 20, 20, 10, 40, 34, 0, 20, 0, 4, 2, 2, 0, 12, 22, 2, 4, 8, 30, 0, 2, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_294910601 {n : ℕ} (hlo : 294910601 ≤ n) (hhi : n ≤ 295116505) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 295116505 [28, 24, 34, 0, 66, 14, 12, 28, 10, 4, 8, 6, 4, 0, 24, 12, 48, 30, 18, 48, 10, 8, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_295116506 {n : ℕ} (hlo : 295116506 ≤ n) (hhi : n ≤ 295322533) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 295322533 [2, 20, 8, 10, 10, 8, 0, 28, 16, 8, 6, 40, 6, 40, 18, 6, 12, 6, 20, 16, 16, 8, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_295322534 {n : ℕ} (hlo : 295322534 ≤ n) (hhi : n ≤ 295528564) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 295528564 [14, 56, 2, 22, 20, 4, 0, 38, 12, 8, 12, 8, 14, 16, 12, 18, 14, 10, 108, 14, 26, 24, 20, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_295528565 {n : ℕ} (hlo : 295528565 ≤ n) (hhi : n ≤ 295734729) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 295734729 [2, 26, 2, 32, 0, 4, 4, 8, 36, 26, 0, 38, 6, 8, 10, 2, 10, 26, 0, 4, 22, 6, 76, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_295734730 {n : ℕ} (hlo : 295734730 ≤ n) (hhi : n ≤ 295940932) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 295940932 [50, 18, 20, 16, 58, 4, 4, 10, 14, 42, 10, 8, 24, 12, 36, 14, 4, 12, 12, 14, 0, 2, 4, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_295940933 {n : ℕ} (hlo : 295940933 ≤ n) (hhi : n ≤ 296026829) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 296026829 [28, 0, 64, 2, 50, 64, 16, 0, 32, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro n hlo hhi
  by_cases h289173722 : n ≤ 289377664
  · exact covered_289173722 (by omega) h289173722
  by_cases h289377665 : n ≤ 289581658
  · exact covered_289377665 (by omega) h289377665
  by_cases h289581659 : n ≤ 289785718
  · exact covered_289581659 (by omega) h289581659
  by_cases h289785719 : n ≤ 289989844
  · exact covered_289785719 (by omega) h289785719
  by_cases h289989845 : n ≤ 290194036
  · exact covered_289989845 (by omega) h289989845
  by_cases h290194037 : n ≤ 290398264
  · exact covered_290194037 (by omega) h290194037
  by_cases h290398265 : n ≤ 290602650
  · exact covered_290398265 (by omega) h290398265
  by_cases h290602651 : n ≤ 290807097
  · exact covered_290602651 (by omega) h290602651
  by_cases h290807098 : n ≤ 291011584
  · exact covered_290807098 (by omega) h290807098
  by_cases h291011585 : n ≤ 291216199
  · exact covered_291011585 (by omega) h291011585
  by_cases h291216200 : n ≤ 291420729
  · exact covered_291216200 (by omega) h291216200
  by_cases h291420730 : n ≤ 291625438
  · exact covered_291420730 (by omega) h291420730
  by_cases h291625439 : n ≤ 291830190
  · exact covered_291625439 (by omega) h291625439
  by_cases h291830191 : n ≤ 292035084
  · exact covered_291830191 (by omega) h291830191
  by_cases h292035085 : n ≤ 292239972
  · exact covered_292035085 (by omega) h292035085
  by_cases h292239973 : n ≤ 292444980
  · exact covered_292239973 (by omega) h292239973
  by_cases h292444981 : n ≤ 292649994
  · exact covered_292444981 (by omega) h292444981
  by_cases h292649995 : n ≤ 292855173
  · exact covered_292649995 (by omega) h292649995
  by_cases h292855174 : n ≤ 293060359
  · exact covered_292855174 (by omega) h292855174
  by_cases h293060360 : n ≤ 293265721
  · exact covered_293060360 (by omega) h293060360
  by_cases h293265722 : n ≤ 293471052
  · exact covered_293265722 (by omega) h293265722
  by_cases h293471053 : n ≤ 293676448
  · exact covered_293471053 (by omega) h293471053
  by_cases h293676449 : n ≤ 293881918
  · exact covered_293676449 (by omega) h293676449
  by_cases h293881919 : n ≤ 294087534
  · exact covered_293881919 (by omega) h293881919
  by_cases h294087535 : n ≤ 294293148
  · exact covered_294087535 (by omega) h294087535
  by_cases h294293149 : n ≤ 294498882
  · exact covered_294293149 (by omega) h294293149
  by_cases h294498883 : n ≤ 294704668
  · exact covered_294498883 (by omega) h294498883
  by_cases h294704669 : n ≤ 294910600
  · exact covered_294704669 (by omega) h294704669
  by_cases h294910601 : n ≤ 295116505
  · exact covered_294910601 (by omega) h294910601
  by_cases h295116506 : n ≤ 295322533
  · exact covered_295116506 (by omega) h295116506
  by_cases h295322534 : n ≤ 295528564
  · exact covered_295322534 (by omega) h295322534
  by_cases h295528565 : n ≤ 295734729
  · exact covered_295528565 (by omega) h295528565
  by_cases h295734730 : n ≤ 295940932
  · exact covered_295734730 (by omega) h295734730
  exact covered_295940933 (by omega) hhi
