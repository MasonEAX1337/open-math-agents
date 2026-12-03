import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-!
# Prime windows from 502,245,157 through 511,265,771
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_502245157 {n : ℕ} (hlo : 502245157 ≤ n) (hhi : n ≤ 502513780) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 502513780 [84, 40, 0, 76, 16, 20, 24, 26, 0, 34, 8, 40, 8, 70, 26, 16, 12, 38, 58, 36, 22, 14, 12, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_502513781 {n : ℕ} (hlo : 502513781 ≤ n) (hhi : n ≤ 502782676) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 502782676 [4, 8, 14, 8, 8, 4, 0, 2, 10, 28, 0, 88, 4, 0, 2, 4, 0, 32, 24, 0, 18, 40, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_502782677 {n : ℕ} (hlo : 502782677 ≤ n) (hhi : n ≤ 503051608) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 503051608 [20, 4, 6, 28, 4, 4, 8, 42, 8, 0, 16, 10, 30, 16, 54, 24, 30, 8, 4, 0, 20, 4, 26, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_503051609 {n : ℕ} (hlo : 503051609 ≤ n) (hhi : n ≤ 503320593) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 503320593 [4, 44, 2, 18, 0, 4, 14, 0, 50, 12, 4, 2, 0, 14, 6, 18, 0, 24, 54, 46, 26, 52, 2, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_503320594 {n : ℕ} (hlo : 503320594 ≤ n) (hhi : n ≤ 503589694) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 503589694 [30, 14, 22, 0, 18, 4, 40, 20, 0, 2, 18, 20, 12, 8, 4, 0, 8, 12, 24, 36, 18, 10, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_503589695 {n : ℕ} (hlo : 503589695 ≤ n) (hhi : n ≤ 503858799) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 503858799 [46, 26, 14, 0, 22, 4, 6, 52, 52, 4, 8, 0, 66, 6, 16, 6, 26, 18, 18, 4, 20, 26, 26, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_503858800 {n : ℕ} (hlo : 503858800 ≤ n) (hhi : n ≤ 504127951) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 504127951 [2, 24, 16, 62, 26, 6, 14, 16, 6, 2, 0, 8, 24, 20, 16, 30, 50, 52, 84, 24, 2, 2, 16, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_504127952 {n : ℕ} (hlo : 504127952 ≤ n) (hhi : n ≤ 504397180) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 504397180 [52, 2, 50, 8, 2, 96, 4, 26, 28, 0, 26, 6, 10, 66, 38, 4, 12, 12, 0, 24, 2, 8, 10, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_504397181 {n : ℕ} (hlo : 504397181 ≤ n) (hhi : n ≤ 504666567) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 504666567 [2, 2, 16, 20, 32, 4, 24, 22, 32, 18, 22, 20, 0, 30, 6, 14, 4, 14, 0, 30, 0, 2, 22, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_504666568 {n : ℕ} (hlo : 504666568 ≤ n) (hhi : n ≤ 504935982) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 504935982 [24, 16, 80, 12, 30, 4, 22, 38, 4, 10, 10, 6, 22, 12, 30, 18, 2, 6, 40, 0, 2, 16, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_504935983 {n : ℕ} (hlo : 504935983 ≤ n) (hhi : n ≤ 505205437) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 505205437 [42, 2, 8, 8, 4, 12, 8, 22, 16, 0, 20, 4, 32, 88, 36, 18, 20, 0, 16, 8, 6, 104, 8, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_505205438 {n : ℕ} (hlo : 505205438 ≤ n) (hhi : n ≤ 505475067) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 505475067 [2, 14, 8, 4, 2, 18, 2, 30, 2, 4, 36, 34, 6, 10, 20, 6, 4, 8, 0, 28, 8, 4, 24, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_505475068 {n : ℕ} (hlo : 505475068 ≤ n) (hhi : n ≤ 505744675) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 505744675 [84, 2, 8, 14, 6, 2, 12, 32, 4, 18, 40, 4, 4, 42, 26, 36, 28, 14, 16, 8, 12, 10, 50, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_505744676 {n : ℕ} (hlo : 505744676 ≤ n) (hhi : n ≤ 506014419) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 506014419 [32, 2, 14, 14, 10, 36, 22, 20, 10, 12, 2, 12, 4, 2, 6, 52, 26, 22, 14, 0, 12, 4, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_506014420 {n : ℕ} (hlo : 506014420 ≤ n) (hhi : n ≤ 506284239) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 506284239 [26, 12, 2, 8, 30, 4, 10, 16, 16, 8, 4, 4, 0, 0, 8, 10, 0, 14, 6, 4, 14, 2, 20, 124] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_506284240 {n : ℕ} (hlo : 506284240 ≤ n) (hhi : n ≤ 506554099) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 506554099 [2, 12, 40, 24, 0, 14, 6, 10, 26, 16, 30, 8, 18, 56, 36, 0, 10, 32, 30, 4, 8, 2, 2, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_506554100 {n : ℕ} (hlo : 506554100 ≤ n) (hhi : n ≤ 506824047) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 506824047 [10, 14, 32, 6, 4, 10, 6, 40, 2, 22, 0, 4, 4, 66, 32, 30, 4, 0, 32, 12, 0, 20, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_506824048 {n : ℕ} (hlo : 506824048 ≤ n) (hhi : n ≤ 507094108) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 507094108 [6, 14, 14, 14, 22, 28, 6, 4, 32, 12, 10, 16, 6, 0, 28, 8, 16, 6, 6, 20, 2, 6, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_507094109 {n : ℕ} (hlo : 507094109 ≤ n) (hhi : n ≤ 507364179) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 507364179 [26, 28, 6, 8, 50, 0, 10, 2, 22, 12, 14, 46, 18, 16, 14, 22, 44, 4, 8, 22, 24, 4, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_507364180 {n : ℕ} (hlo : 507364180 ≤ n) (hhi : n ≤ 507634426) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 507634426 [0, 2, 10, 6, 34, 10, 8, 4, 10, 16, 24, 16, 8, 0, 2, 16, 2, 10, 0, 6, 2, 6, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_507634427 {n : ℕ} (hlo : 507634427 ≤ n) (hhi : n ≤ 507904657) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 507904657 [2, 16, 20, 2, 42, 12, 32, 28, 6, 10, 34, 16, 4, 6, 4, 18, 2, 6, 76, 18, 6, 16, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_507904658 {n : ℕ} (hlo : 507904658 ≤ n) (hhi : n ≤ 508174978) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 508174978 [28, 6, 58, 6, 8, 0, 4, 20, 0, 28, 22, 8, 0, 0, 40, 2, 24, 4, 2, 18, 4, 16, 32, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_508174979 {n : ℕ} (hlo : 508174979 ≤ n) (hhi : n ≤ 508445374) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 508445374 [16, 8, 2, 6, 2, 12, 16, 16, 2, 6, 32, 0, 22, 42, 6, 4, 12, 0, 42, 20, 28, 14, 20, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_508445375 {n : ℕ} (hlo : 508445375 ≤ n) (hhi : n ≤ 508715782) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 508715782 [10, 36, 22, 20, 2, 38, 16, 48, 16, 2, 18, 4, 4, 16, 0, 8, 12, 22, 62, 10, 30, 14, 32, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_508715783 {n : ℕ} (hlo : 508715783 ≤ n) (hhi : n ≤ 508986271) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 508986271 [4, 24, 22, 0, 40, 8, 30, 2, 4, 4, 46, 18, 4, 100, 20, 0, 6, 4, 56, 0, 18, 2, 26, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_508986272 {n : ℕ} (hlo : 508986272 ≤ n) (hhi : n ≤ 509256867) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 509256867 [10, 32, 36, 4, 0, 6, 10, 32, 10, 4, 12, 10, 14, 36, 20, 22, 2, 0, 6, 48, 4, 14, 34, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_509256868 {n : ℕ} (hlo : 509256868 ≤ n) (hhi : n ≤ 509527498) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 509527498 [32, 24, 2, 40, 6, 6, 26, 22, 0, 2, 16, 34, 0, 16, 32, 28, 0, 48, 56, 0, 0, 26, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_509527499 {n : ℕ} (hlo : 509527499 ≤ n) (hhi : n ≤ 509798239) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 509798239 [8, 22, 2, 68, 2, 8, 4, 4, 60, 26, 12, 8, 4, 8, 12, 16, 50, 0, 12, 12, 4, 2, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_509798240 {n : ℕ} (hlo : 509798240 ≤ n) (hhi : n ≤ 510068974) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 510068974 [2, 38, 50, 20, 52, 2, 6, 32, 28, 0, 4, 10, 70, 16, 74, 12, 4, 2, 18, 10, 14, 36, 20, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_510068975 {n : ℕ} (hlo : 510068975 ≤ n) (hhi : n ≤ 510339820) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 510339820 [8, 10, 66, 4, 2, 44, 12, 4, 38, 4, 18, 16, 50, 0, 14, 0, 18, 0, 46, 12, 14, 0, 40, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_510339821 {n : ℕ} (hlo : 510339821 ≤ n) (hhi : n ≤ 510610773) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 510610773 [4, 0, 22, 0, 32, 4, 12, 14, 18, 2, 16, 4, 30, 28, 74, 22, 6, 0, 2, 0, 28, 8, 28, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_510610774 {n : ℕ} (hlo : 510610774 ≤ n) (hhi : n ≤ 510881760) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 510881760 [20, 2, 32, 26, 0, 72, 4, 2, 12, 20, 18, 4, 4, 24, 16, 18, 2, 4, 50, 10, 12, 50, 8, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_510881761 {n : ℕ} (hlo : 510881761 ≤ n) (hhi : n ≤ 511152789) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 511152789 [14, 14, 38, 8, 6, 4, 84, 28, 14, 30, 16, 26, 4, 14, 30, 46, 0, 0, 8, 30, 42, 32, 14, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_511152790 {n : ℕ} (hlo : 511152790 ≤ n) (hhi : n ≤ 511265771) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 511265771 [0, 10, 8, 8, 2, 16, 28, 56, 16, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro n hlo hhi
  by_cases h502245157 : n ≤ 502513780
  · exact covered_502245157 (by omega) h502245157
  by_cases h502513781 : n ≤ 502782676
  · exact covered_502513781 (by omega) h502513781
  by_cases h502782677 : n ≤ 503051608
  · exact covered_502782677 (by omega) h502782677
  by_cases h503051609 : n ≤ 503320593
  · exact covered_503051609 (by omega) h503051609
  by_cases h503320594 : n ≤ 503589694
  · exact covered_503320594 (by omega) h503320594
  by_cases h503589695 : n ≤ 503858799
  · exact covered_503589695 (by omega) h503589695
  by_cases h503858800 : n ≤ 504127951
  · exact covered_503858800 (by omega) h503858800
  by_cases h504127952 : n ≤ 504397180
  · exact covered_504127952 (by omega) h504127952
  by_cases h504397181 : n ≤ 504666567
  · exact covered_504397181 (by omega) h504397181
  by_cases h504666568 : n ≤ 504935982
  · exact covered_504666568 (by omega) h504666568
  by_cases h504935983 : n ≤ 505205437
  · exact covered_504935983 (by omega) h504935983
  by_cases h505205438 : n ≤ 505475067
  · exact covered_505205438 (by omega) h505205438
  by_cases h505475068 : n ≤ 505744675
  · exact covered_505475068 (by omega) h505475068
  by_cases h505744676 : n ≤ 506014419
  · exact covered_505744676 (by omega) h505744676
  by_cases h506014420 : n ≤ 506284239
  · exact covered_506014420 (by omega) h506014420
  by_cases h506284240 : n ≤ 506554099
  · exact covered_506284240 (by omega) h506284240
  by_cases h506554100 : n ≤ 506824047
  · exact covered_506554100 (by omega) h506554100
  by_cases h506824048 : n ≤ 507094108
  · exact covered_506824048 (by omega) h506824048
  by_cases h507094109 : n ≤ 507364179
  · exact covered_507094109 (by omega) h507094109
  by_cases h507364180 : n ≤ 507634426
  · exact covered_507364180 (by omega) h507364180
  by_cases h507634427 : n ≤ 507904657
  · exact covered_507634427 (by omega) h507634427
  by_cases h507904658 : n ≤ 508174978
  · exact covered_507904658 (by omega) h507904658
  by_cases h508174979 : n ≤ 508445374
  · exact covered_508174979 (by omega) h508174979
  by_cases h508445375 : n ≤ 508715782
  · exact covered_508445375 (by omega) h508445375
  by_cases h508715783 : n ≤ 508986271
  · exact covered_508715783 (by omega) h508715783
  by_cases h508986272 : n ≤ 509256867
  · exact covered_508986272 (by omega) h508986272
  by_cases h509256868 : n ≤ 509527498
  · exact covered_509256868 (by omega) h509256868
  by_cases h509527499 : n ≤ 509798239
  · exact covered_509527499 (by omega) h509527499
  by_cases h509798240 : n ≤ 510068974
  · exact covered_509798240 (by omega) h509798240
  by_cases h510068975 : n ≤ 510339820
  · exact covered_510068975 (by omega) h510068975
  by_cases h510339821 : n ≤ 510610773
  · exact covered_510339821 (by omega) h510339821
  by_cases h510610774 : n ≤ 510881760
  · exact covered_510610774 (by omega) h510610774
  by_cases h510881761 : n ≤ 511152789
  · exact covered_510881761 (by omega) h510881761
  exact covered_511152790 (by omega) hhi
