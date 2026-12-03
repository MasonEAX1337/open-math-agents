import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-!
# Prime windows from 865,520,069 through 877,336,739
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_865520069 {n : ℕ} (hlo : 865520069 ≤ n) (hhi : n ≤ 865872952) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 865872952 [28, 10, 20, 4, 12, 22, 32, 0, 46, 30, 4, 14, 28, 6, 0, 18, 0, 28, 2, 6, 52, 2, 38, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_865872953 {n : ℕ} (hlo : 865872953 ≤ n) (hhi : n ≤ 866225944) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 866225944 [16, 4, 10, 26, 28, 10, 28, 0, 10, 0, 30, 4, 14, 10, 2, 6, 10, 20, 8, 32, 20, 38, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_866225945 {n : ℕ} (hlo : 866225945 ≤ n) (hhi : n ≤ 866578993) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 866578993 [52, 8, 0, 2, 34, 10, 4, 6, 4, 0, 6, 6, 12, 10, 24, 6, 24, 16, 24, 14, 26, 4, 14, 60] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_866578994 {n : ℕ} (hlo : 866578994 ≤ n) (hhi : n ≤ 866932102) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 866932102 [20, 4, 0, 16, 136, 8, 0, 10, 4, 22, 2, 0, 34, 0, 66, 0, 8, 8, 20, 0, 10, 2, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_866932103 {n : ℕ} (hlo : 866932103 ≤ n) (hhi : n ≤ 867285355) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 867285355 [26, 6, 16, 4, 20, 4, 6, 2, 12, 16, 6, 2, 18, 22, 8, 4, 6, 20, 22, 8, 2, 0, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_867285356 {n : ℕ} (hlo : 867285356 ≤ n) (hhi : n ≤ 867638629) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 867638629 [52, 8, 12, 8, 60, 4, 8, 6, 20, 14, 12, 4, 14, 6, 4, 0, 14, 2, 6, 10, 12, 44, 14, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_867638630 {n : ℕ} (hlo : 867638630 ≤ n) (hhi : n ≤ 867991840) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 867991840 [28, 8, 36, 44, 114, 50, 10, 16, 0, 18, 12, 18, 70, 0, 2, 10, 30, 2, 32, 32, 2, 2, 56, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_867991841 {n : ℕ} (hlo : 867991841 ≤ n) (hhi : n ≤ 868345192) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 868345192 [20, 4, 34, 16, 72, 2, 0, 20, 18, 112, 14, 28, 6, 6, 6, 0, 0, 8, 2, 58, 0, 4, 32, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_868345193 {n : ℕ} (hlo : 868345193 ≤ n) (hhi : n ≤ 868698607) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 868698607 [22, 34, 28, 4, 10, 16, 2, 22, 4, 12, 8, 18, 4, 20, 30, 4, 50, 24, 34, 8, 30, 50, 28, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_868698608 {n : ℕ} (hlo : 868698608 ≤ n) (hhi : n ≤ 869052190) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 869052190 [38, 10, 6, 2, 12, 8, 6, 8, 6, 4, 20, 4, 12, 14, 0, 10, 20, 8, 20, 8, 8, 50, 6, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_869052191 {n : ℕ} (hlo : 869052191 ≤ n) (hhi : n ≤ 869405848) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 869405848 [80, 10, 16, 0, 10, 2, 18, 8, 4, 2, 6, 0, 24, 16, 2, 36, 18, 0, 10, 8, 26, 0, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_869405849 {n : ℕ} (hlo : 869405849 ≤ n) (hhi : n ≤ 869759544) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 869759544 [4, 2, 4, 0, 2, 6, 14, 30, 32, 36, 20, 78, 12, 10, 18, 12, 8, 14, 20, 14, 12, 4, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_869759545 {n : ℕ} (hlo : 869759545 ≤ n) (hhi : n ≤ 870113307) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 870113307 [12, 0, 28, 44, 10, 6, 10, 26, 4, 6, 26, 4, 20, 12, 12, 10, 12, 14, 28, 6, 8, 68, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_870113308 {n : ℕ} (hlo : 870113308 ≤ n) (hhi : n ≤ 870467160) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 870467160 [14, 8, 6, 10, 8, 10, 10, 0, 22, 0, 18, 6, 0, 42, 22, 0, 8, 0, 2, 34, 8, 84, 14, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_870467161 {n : ℕ} (hlo : 870467161 ≤ n) (hhi : n ≤ 870821038) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 870821038 [2, 2, 0, 26, 12, 20, 36, 2, 10, 18, 6, 50, 16, 48, 6, 54, 14, 0, 8, 26, 26, 20, 2, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_870821039 {n : ℕ} (hlo : 870821039 ≤ n) (hhi : n ≤ 871175034) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 871175034 [4, 2, 6, 32, 30, 4, 32, 12, 10, 6, 4, 20, 24, 0, 10, 18, 20, 0, 34, 8, 0, 38, 8, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_871175035 {n : ℕ} (hlo : 871175035 ≤ n) (hhi : n ≤ 871529077) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 871529077 [36, 18, 2, 18, 16, 28, 8, 22, 4, 24, 38, 16, 14, 12, 4, 44, 12, 6, 8, 28, 0, 4, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_871529078 {n : ℕ} (hlo : 871529078 ≤ n) (hhi : n ≤ 871883253) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 871883253 [2, 36, 2, 0, 38, 6, 28, 22, 20, 2, 6, 6, 10, 12, 0, 0, 14, 30, 14, 4, 8, 2, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_871883254 {n : ℕ} (hlo : 871883254 ≤ n) (hhi : n ≤ 872237470) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 872237470 [8, 20, 28, 4, 10, 16, 30, 8, 30, 6, 4, 8, 12, 0, 4, 44, 4, 8, 4, 18, 26, 8, 4, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_872237471 {n : ℕ} (hlo : 872237471 ≤ n) (hhi : n ≤ 872591739) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 872591739 [4, 2, 4, 16, 46, 16, 10, 4, 0, 12, 0, 28, 26, 10, 6, 24, 54, 40, 2, 26, 0, 14, 28, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_872591740 {n : ℕ} (hlo : 872591740 ≤ n) (hhi : n ≤ 872946084) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 872946084 [30, 10, 6, 2, 42, 16, 44, 0, 32, 8, 12, 22, 18, 6, 42, 6, 18, 20, 2, 8, 14, 2, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_872946085 {n : ℕ} (hlo : 872946085 ≤ n) (hhi : n ≤ 873300564) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 873300564 [12, 6, 4, 28, 2, 0, 8, 16, 76, 0, 12, 2, 6, 22, 8, 4, 0, 10, 0, 4, 2, 2, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_873300565 {n : ℕ} (hlo : 873300565 ≤ n) (hhi : n ≤ 873655029) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 873655029 [2, 22, 10, 4, 104, 24, 4, 4, 26, 0, 26, 10, 12, 2, 10, 0, 0, 34, 68, 0, 2, 4, 18, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_873655030 {n : ℕ} (hlo : 873655030 ≤ n) (hhi : n ≤ 874009632) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 874009632 [2, 4, 14, 6, 14, 10, 0, 22, 8, 0, 0, 12, 2, 12, 4, 30, 2, 24, 8, 2, 14, 22, 36, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_874009633 {n : ℕ} (hlo : 874009633 ≤ n) (hhi : n ≤ 874364136) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 874364136 [2, 26, 60, 4, 40, 16, 10, 38, 16, 38, 0, 54, 10, 38, 22, 14, 52, 8, 46, 24, 22, 38, 0, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_874364137 {n : ℕ} (hlo : 874364137 ≤ n) (hhi : n ≤ 874718896) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 874718896 [2, 4, 2, 22, 10, 4, 0, 4, 28, 10, 2, 4, 0, 26, 16, 0, 6, 8, 8, 52, 26, 6, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_874718897 {n : ℕ} (hlo : 874718897 ≤ n) (hhi : n ≤ 875073654) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 875073654 [2, 30, 4, 52, 8, 10, 4, 10, 24, 0, 12, 58, 0, 0, 2, 10, 24, 26, 28, 20, 38, 6, 20, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_875073655 {n : ℕ} (hlo : 875073655 ≤ n) (hhi : n ≤ 875428438) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 875428438 [68, 4, 26, 12, 2, 66, 106, 50, 6, 0, 4, 6, 6, 8, 10, 30, 12, 2, 4, 8, 24, 2, 20, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_875428439 {n : ℕ} (hlo : 875428439 ≤ n) (hhi : n ≤ 875783298) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 875783298 [4, 20, 16, 28, 28, 12, 82, 40, 8, 8, 4, 14, 10, 26, 0, 12, 4, 2, 26, 62, 4, 36, 10, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_875783299 {n : ℕ} (hlo : 875783299 ≤ n) (hhi : n ≤ 876138271) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 876138271 [68, 2, 28, 6, 10, 10, 8, 58, 4, 2, 4, 30, 0, 14, 16, 8, 10, 2, 16, 14, 30, 28, 14, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_876138272 {n : ℕ} (hlo : 876138272 ≤ n) (hhi : n ≤ 876493264) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 876493264 [32, 6, 52, 2, 16, 28, 12, 20, 54, 0, 16, 36, 18, 14, 6, 58, 2, 6, 28, 0, 38, 38, 14, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_876493265 {n : ℕ} (hlo : 876493265 ≤ n) (hhi : n ≤ 876848385) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 876848385 [16, 2, 18, 20, 12, 2, 4, 34, 36, 10, 0, 32, 4, 12, 8, 42, 4, 26, 16, 2, 18, 52, 2, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_876848386 {n : ℕ} (hlo : 876848386 ≤ n) (hhi : n ≤ 877203573) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 877203573 [0, 24, 14, 16, 10, 0, 2, 6, 70, 0, 10, 20, 34, 44, 0, 34, 36, 40, 8, 14, 8, 0, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_877203574 {n : ℕ} (hlo : 877203574 ≤ n) (hhi : n ≤ 877336739) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 877336739 [0, 120, 20, 6, 14, 36, 10, 32, 12] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h865520069 : n ≤ 865872952
  · exact covered_865520069 (by omega) h865520069
  by_cases h865872953 : n ≤ 866225944
  · exact covered_865872953 (by omega) h865872953
  by_cases h866225945 : n ≤ 866578993
  · exact covered_866225945 (by omega) h866225945
  by_cases h866578994 : n ≤ 866932102
  · exact covered_866578994 (by omega) h866578994
  by_cases h866932103 : n ≤ 867285355
  · exact covered_866932103 (by omega) h866932103
  by_cases h867285356 : n ≤ 867638629
  · exact covered_867285356 (by omega) h867285356
  by_cases h867638630 : n ≤ 867991840
  · exact covered_867638630 (by omega) h867638630
  by_cases h867991841 : n ≤ 868345192
  · exact covered_867991841 (by omega) h867991841
  by_cases h868345193 : n ≤ 868698607
  · exact covered_868345193 (by omega) h868345193
  by_cases h868698608 : n ≤ 869052190
  · exact covered_868698608 (by omega) h868698608
  by_cases h869052191 : n ≤ 869405848
  · exact covered_869052191 (by omega) h869052191
  by_cases h869405849 : n ≤ 869759544
  · exact covered_869405849 (by omega) h869405849
  by_cases h869759545 : n ≤ 870113307
  · exact covered_869759545 (by omega) h869759545
  by_cases h870113308 : n ≤ 870467160
  · exact covered_870113308 (by omega) h870113308
  by_cases h870467161 : n ≤ 870821038
  · exact covered_870467161 (by omega) h870467161
  by_cases h870821039 : n ≤ 871175034
  · exact covered_870821039 (by omega) h870821039
  by_cases h871175035 : n ≤ 871529077
  · exact covered_871175035 (by omega) h871175035
  by_cases h871529078 : n ≤ 871883253
  · exact covered_871529078 (by omega) h871529078
  by_cases h871883254 : n ≤ 872237470
  · exact covered_871883254 (by omega) h871883254
  by_cases h872237471 : n ≤ 872591739
  · exact covered_872237471 (by omega) h872237471
  by_cases h872591740 : n ≤ 872946084
  · exact covered_872591740 (by omega) h872591740
  by_cases h872946085 : n ≤ 873300564
  · exact covered_872946085 (by omega) h872946085
  by_cases h873300565 : n ≤ 873655029
  · exact covered_873300565 (by omega) h873300565
  by_cases h873655030 : n ≤ 874009632
  · exact covered_873655030 (by omega) h873655030
  by_cases h874009633 : n ≤ 874364136
  · exact covered_874009633 (by omega) h874009633
  by_cases h874364137 : n ≤ 874718896
  · exact covered_874364137 (by omega) h874364137
  by_cases h874718897 : n ≤ 875073654
  · exact covered_874718897 (by omega) h874718897
  by_cases h875073655 : n ≤ 875428438
  · exact covered_875073655 (by omega) h875073655
  by_cases h875428439 : n ≤ 875783298
  · exact covered_875428439 (by omega) h875428439
  by_cases h875783299 : n ≤ 876138271
  · exact covered_875783299 (by omega) h875783299
  by_cases h876138272 : n ≤ 876493264
  · exact covered_876138272 (by omega) h876138272
  by_cases h876493265 : n ≤ 876848385
  · exact covered_876493265 (by omega) h876493265
  by_cases h876848386 : n ≤ 877203573
  · exact covered_876848386 (by omega) h876848386
  exact covered_877203574 (by omega) hhi
