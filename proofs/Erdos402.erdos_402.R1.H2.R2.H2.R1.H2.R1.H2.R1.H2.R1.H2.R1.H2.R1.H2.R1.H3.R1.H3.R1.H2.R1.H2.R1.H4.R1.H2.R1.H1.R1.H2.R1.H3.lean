import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-!
# Prime windows from 331,469,915 through 338,804,690
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_331469915 {n : ℕ} (hlo : 331469915 ≤ n) (hhi : n ≤ 331688167) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 331688167 [28, 2, 4, 0, 14, 52, 0, 20, 6, 4, 20, 36, 16, 30, 22, 72, 8, 80, 4, 26, 50, 30, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_331688168 {n : ℕ} (hlo : 331688168 ≤ n) (hhi : n ≤ 331906586) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 331906586 [2, 0, 8, 16, 48, 22, 28, 6, 24, 12, 26, 10, 2, 10, 10, 14, 32, 18, 8, 4, 6, 2, 36, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_331906587 {n : ℕ} (hlo : 331906587 ≤ n) (hhi : n ≤ 332125069) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 332125069 [0, 40, 26, 6, 2, 6, 4, 56, 22, 6, 6, 8, 28, 18, 28, 12, 2, 2, 26, 4, 6, 26, 12, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_332125070 {n : ℕ} (hlo : 332125070 ≤ n) (hhi : n ≤ 332343589) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 332343589 [8, 30, 4, 26, 6, 22, 0, 22, 2, 30, 12, 36, 0, 76, 2, 8, 8, 2, 32, 56, 44, 10, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_332343590 {n : ℕ} (hlo : 332343590 ≤ n) (hhi : n ≤ 332562227) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 332562227 [10, 20, 12, 4, 2, 84, 24, 10, 2, 0, 12, 0, 0, 0, 6, 4, 18, 26, 8, 8, 52, 6, 36, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_332562228 {n : ℕ} (hlo : 332562228 ≤ n) (hhi : n ≤ 332780915) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 332780915 [12, 2, 16, 22, 28, 24, 10, 2, 16, 0, 2, 0, 10, 38, 2, 38, 0, 8, 62, 2, 2, 74, 24, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_332780916 {n : ℕ} (hlo : 332780916 ≤ n) (hhi : n ≤ 332999603) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 332999603 [40, 4, 36, 16, 22, 2, 0, 30, 18, 18, 48, 12, 50, 12, 18, 16, 62, 6, 32, 26, 8, 34, 10, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_332999604 {n : ℕ} (hlo : 332999604 ≤ n) (hhi : n ≤ 333218461) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 333218461 [0, 38, 16, 22, 12, 46, 18, 0, 0, 12, 36, 10, 0, 2, 6, 34, 14, 26, 0, 2, 8, 16, 32, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_333218462 {n : ℕ} (hlo : 333218462 ≤ n) (hhi : n ≤ 333437386) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 333437386 [14, 18, 4, 14, 10, 70, 32, 0, 6, 4, 24, 32, 24, 36, 0, 10, 6, 2, 2, 32, 4, 0, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_333437387 {n : ℕ} (hlo : 333437387 ≤ n) (hhi : n ≤ 333656278) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 333656278 [50, 12, 22, 8, 46, 4, 24, 8, 34, 2, 60, 18, 12, 12, 32, 12, 26, 14, 46, 6, 28, 50, 26, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_333656279 {n : ℕ} (hlo : 333656279 ≤ n) (hhi : n ≤ 333875335) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 333875335 [26, 22, 4, 6, 10, 20, 20, 16, 30, 30, 20, 10, 12, 30, 2, 14, 8, 34, 2, 14, 32, 0, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_333875336 {n : ℕ} (hlo : 333875336 ≤ n) (hhi : n ≤ 334094438) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 334094438 [44, 18, 98, 10, 4, 6, 16, 6, 6, 6, 14, 22, 2, 16, 10, 8, 38, 36, 8, 8, 38, 20, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_334094439 {n : ℕ} (hlo : 334094439 ≤ n) (hhi : n ≤ 334313666) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 334313666 [24, 4, 8, 10, 48, 2, 18, 4, 26, 12, 6, 4, 20, 22, 2, 0, 4, 20, 6, 16, 8, 8, 50, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_334313667 {n : ℕ} (hlo : 334313667 ≤ n) (hhi : n ≤ 334532962) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 334532962 [4, 16, 34, 0, 16, 2, 28, 26, 6, 24, 12, 34, 14, 22, 2, 32, 0, 14, 14, 20, 4, 6, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_334532963 {n : ℕ} (hlo : 334532963 ≤ n) (hhi : n ≤ 334752242) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 334752242 [14, 6, 52, 10, 38, 4, 10, 14, 18, 16, 38, 66, 4, 12, 0, 34, 44, 6, 14, 32, 10, 2, 32, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_334752243 {n : ℕ} (hlo : 334752243 ≤ n) (hhi : n ≤ 334971655) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 334971655 [18, 4, 16, 8, 0, 8, 0, 22, 8, 22, 38, 0, 10, 18, 12, 34, 20, 18, 4, 36, 20, 34, 32, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_334971656 {n : ℕ} (hlo : 334971656 ≤ n) (hhi : n ≤ 335191163) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 335191163 [8, 30, 2, 16, 4, 12, 10, 0, 22, 6, 38, 6, 10, 50, 10, 26, 2, 4, 48, 10, 6, 2, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_335191164 {n : ℕ} (hlo : 335191164 ≤ n) (hhi : n ≤ 335410699) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 335410699 [18, 8, 12, 16, 32, 54, 10, 42, 36, 24, 16, 32, 6, 4, 12, 2, 16, 12, 4, 0, 4, 14, 54, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_335410700 {n : ℕ} (hlo : 335410700 ≤ n) (hhi : n ≤ 335630332) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 335630332 [26, 10, 72, 2, 6, 2, 10, 6, 18, 6, 18, 2, 24, 6, 12, 32, 20, 6, 2, 8, 2, 38, 8, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_335630333 {n : ℕ} (hlo : 335630333 ≤ n) (hhi : n ≤ 335850017) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 335850017 [16, 4, 16, 22, 4, 20, 58, 44, 4, 38, 16, 24, 96, 6, 18, 2, 2, 4, 0, 8, 2, 4, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_335850018 {n : ℕ} (hlo : 335850018 ≤ n) (hhi : n ≤ 336069775) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 336069775 [16, 10, 36, 4, 34, 16, 10, 30, 4, 12, 12, 2, 0, 6, 28, 2, 14, 10, 6, 14, 8, 34, 74, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_336069776 {n : ℕ} (hlo : 336069776 ≤ n) (hhi : n ≤ 336289556) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 336289556 [14, 24, 10, 44, 4, 12, 8, 24, 36, 50, 4, 2, 10, 42, 2, 8, 24, 52, 66, 8, 8, 38, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_336289557 {n : ℕ} (hlo : 336289557 ≤ n) (hhi : n ≤ 336509479) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 336509479 [16, 10, 24, 52, 2, 6, 2, 30, 2, 42, 12, 16, 44, 0, 4, 8, 20, 4, 24, 4, 0, 14, 32, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_336509480 {n : ℕ} (hlo : 336509480 ≤ n) (hhi : n ≤ 336729421) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 336729421 [68, 18, 22, 8, 40, 12, 16, 0, 34, 8, 24, 24, 0, 16, 6, 4, 56, 14, 0, 2, 28, 0, 76, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_336729422 {n : ℕ} (hlo : 336729422 ≤ n) (hhi : n ≤ 336949448) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 336949448 [32, 4, 28, 34, 4, 4, 22, 0, 24, 6, 14, 4, 36, 14, 0, 8, 12, 10, 6, 32, 2, 112, 18, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_336949449 {n : ℕ} (hlo : 336949449 ≤ n) (hhi : n ≤ 337169602) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 337169602 [40, 24, 2, 4, 36, 2, 16, 0, 8, 0, 6, 4, 0, 2, 70, 22, 2, 32, 14, 0, 2, 14, 40, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_337169603 {n : ℕ} (hlo : 337169603 ≤ n) (hhi : n ≤ 337389853) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 337389853 [32, 16, 6, 34, 22, 8, 22, 2, 42, 6, 0, 10, 2, 0, 34, 22, 8, 8, 6, 8, 4, 0, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_337389854 {n : ℕ} (hlo : 337389854 ≤ n) (hhi : n ≤ 337610131) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 337610131 [34, 2, 28, 22, 22, 16, 4, 20, 6, 16, 18, 8, 12, 4, 24, 20, 2, 4, 8, 12, 28, 18, 8, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_337610132 {n : ℕ} (hlo : 337610132 ≤ n) (hhi : n ≤ 337830439) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 337830439 [26, 4, 16, 28, 42, 14, 18, 6, 24, 42, 10, 0, 26, 16, 30, 14, 10, 20, 48, 16, 0, 32, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_337830440 {n : ℕ} (hlo : 337830440 ≤ n) (hhi : n ≤ 338050909) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 338050909 [16, 4, 2, 64, 4, 18, 10, 0, 12, 10, 0, 14, 0, 42, 6, 6, 14, 8, 14, 8, 8, 16, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_338050910 {n : ℕ} (hlo : 338050910 ≤ n) (hhi : n ≤ 338271406) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 338271406 [10, 14, 22, 0, 16, 20, 16, 30, 8, 22, 6, 12, 12, 6, 32, 12, 10, 26, 20, 12, 40, 8, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_338271407 {n : ℕ} (hlo : 338271407 ≤ n) (hhi : n ≤ 338492003) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 338492003 [26, 0, 2, 0, 10, 2, 18, 6, 6, 6, 16, 36, 18, 20, 10, 14, 20, 16, 0, 2, 28, 6, 28, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_338492004 {n : ℕ} (hlo : 338492004 ≤ n) (hhi : n ≤ 338712682) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 338712682 [10, 4, 0, 46, 16, 40, 4, 16, 14, 10, 2, 22, 6, 24, 18, 28, 14, 0, 4, 8, 0, 2, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_338712683 {n : ℕ} (hlo : 338712683 ≤ n) (hhi : n ≤ 338804690) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 338804690 [2, 0, 14, 0, 10, 2, 0, 0, 16, 8] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases h331469915 : n ≤ 331688167
  · exact covered_331469915 (by omega) h331469915
  by_cases h331688168 : n ≤ 331906586
  · exact covered_331688168 (by omega) h331688168
  by_cases h331906587 : n ≤ 332125069
  · exact covered_331906587 (by omega) h331906587
  by_cases h332125070 : n ≤ 332343589
  · exact covered_332125070 (by omega) h332125070
  by_cases h332343590 : n ≤ 332562227
  · exact covered_332343590 (by omega) h332343590
  by_cases h332562228 : n ≤ 332780915
  · exact covered_332562228 (by omega) h332562228
  by_cases h332780916 : n ≤ 332999603
  · exact covered_332780916 (by omega) h332780916
  by_cases h332999604 : n ≤ 333218461
  · exact covered_332999604 (by omega) h332999604
  by_cases h333218462 : n ≤ 333437386
  · exact covered_333218462 (by omega) h333218462
  by_cases h333437387 : n ≤ 333656278
  · exact covered_333437387 (by omega) h333437387
  by_cases h333656279 : n ≤ 333875335
  · exact covered_333656279 (by omega) h333656279
  by_cases h333875336 : n ≤ 334094438
  · exact covered_333875336 (by omega) h333875336
  by_cases h334094439 : n ≤ 334313666
  · exact covered_334094439 (by omega) h334094439
  by_cases h334313667 : n ≤ 334532962
  · exact covered_334313667 (by omega) h334313667
  by_cases h334532963 : n ≤ 334752242
  · exact covered_334532963 (by omega) h334532963
  by_cases h334752243 : n ≤ 334971655
  · exact covered_334752243 (by omega) h334752243
  by_cases h334971656 : n ≤ 335191163
  · exact covered_334971656 (by omega) h334971656
  by_cases h335191164 : n ≤ 335410699
  · exact covered_335191164 (by omega) h335191164
  by_cases h335410700 : n ≤ 335630332
  · exact covered_335410700 (by omega) h335410700
  by_cases h335630333 : n ≤ 335850017
  · exact covered_335630333 (by omega) h335630333
  by_cases h335850018 : n ≤ 336069775
  · exact covered_335850018 (by omega) h335850018
  by_cases h336069776 : n ≤ 336289556
  · exact covered_336069776 (by omega) h336069776
  by_cases h336289557 : n ≤ 336509479
  · exact covered_336289557 (by omega) h336289557
  by_cases h336509480 : n ≤ 336729421
  · exact covered_336509480 (by omega) h336509480
  by_cases h336729422 : n ≤ 336949448
  · exact covered_336729422 (by omega) h336729422
  by_cases h336949449 : n ≤ 337169602
  · exact covered_336949449 (by omega) h336949449
  by_cases h337169603 : n ≤ 337389853
  · exact covered_337169603 (by omega) h337169603
  by_cases h337389854 : n ≤ 337610131
  · exact covered_337389854 (by omega) h337389854
  by_cases h337610132 : n ≤ 337830439
  · exact covered_337610132 (by omega) h337610132
  by_cases h337830440 : n ≤ 338050909
  · exact covered_337830440 (by omega) h337830440
  by_cases h338050910 : n ≤ 338271406
  · exact covered_338050910 (by omega) h338050910
  by_cases h338271407 : n ≤ 338492003
  · exact covered_338271407 (by omega) h338271407
  by_cases h338492004 : n ≤ 338712682
  · exact covered_338492004 (by omega) h338492004
  exact covered_338712683 (by omega) hhi
