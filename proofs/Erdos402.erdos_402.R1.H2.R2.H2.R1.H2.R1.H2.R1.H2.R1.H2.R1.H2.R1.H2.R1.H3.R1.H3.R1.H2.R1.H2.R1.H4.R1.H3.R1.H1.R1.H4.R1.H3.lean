import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1

/-!
# Prime windows from 708,416,524 through 719,123,717
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_708416524 {n : ℕ} (hlo : 708416524 ≤ n) (hhi : n ≤ 708735757) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 708735757 [18, 40, 24, 16, 20, 2, 12, 72, 20, 12, 26, 54, 2, 6, 2, 18, 8, 0, 0, 24, 22, 8, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_708735758 {n : ℕ} (hlo : 708735758 ≤ n) (hhi : n ≤ 709055061) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 709055061 [2, 4, 14, 20, 14, 44, 0, 10, 4, 12, 2, 0, 16, 22, 44, 8, 66, 6, 40, 20, 24, 24, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_709055062 {n : ℕ} (hlo : 709055062 ≤ n) (hhi : n ≤ 709374493) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 709374493 [6, 64, 32, 18, 16, 6, 4, 2, 0, 8, 6, 50, 0, 8, 0, 0, 4, 18, 12, 24, 12, 8, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_709374494 {n : ℕ} (hlo : 709374494 ≤ n) (hhi : n ≤ 709693966) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 709693966 [16, 0, 4, 8, 12, 8, 8, 16, 4, 12, 4, 28, 40, 52, 14, 50, 4, 14, 16, 0, 8, 0, 18, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_709693967 {n : ℕ} (hlo : 709693967 ≤ n) (hhi : n ≤ 710013495) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 710013495 [4, 32, 14, 0, 2, 8, 26, 10, 16, 52, 30, 34, 32, 0, 4, 42, 6, 6, 46, 2, 24, 0, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_710013496 {n : ℕ} (hlo : 710013496 ≤ n) (hhi : n ≤ 710333098) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 710333098 [2, 6, 38, 38, 16, 8, 20, 4, 14, 70, 16, 6, 14, 4, 6, 18, 0, 36, 12, 0, 0, 12, 4, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_710333099 {n : ℕ} (hlo : 710333099 ≤ n) (hhi : n ≤ 710652774) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 710652774 [8, 16, 14, 0, 22, 24, 16, 28, 4, 10, 4, 8, 0, 26, 48, 108, 16, 0, 2, 4, 0, 30, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_710652775 {n : ℕ} (hlo : 710652775 ≤ n) (hhi : n ≤ 710972527) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 710972527 [12, 16, 2, 18, 4, 36, 20, 0, 8, 36, 2, 12, 14, 22, 6, 12, 12, 54, 4, 32, 30, 24, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_710972528 {n : ℕ} (hlo : 710972528 ≤ n) (hhi : n ≤ 711292297) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 711292297 [44, 4, 30, 22, 8, 8, 18, 18, 32, 0, 40, 10, 4, 68, 28, 50, 18, 42, 0, 0, 10, 12, 12, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_711292298 {n : ℕ} (hlo : 711292298 ≤ n) (hhi : n ≤ 711612183) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 711612183 [28, 8, 44, 12, 44, 2, 32, 18, 10, 2, 6, 2, 12, 26, 0, 52, 2, 58, 6, 8, 12, 4, 18, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_711612184 {n : ℕ} (hlo : 711612184 ≤ n) (hhi : n ≤ 711932106) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 711932106 [8, 90, 2, 22, 0, 2, 4, 10, 16, 22, 32, 18, 56, 0, 4, 0, 24, 22, 48, 66, 20, 6, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_711932107 {n : ℕ} (hlo : 711932107 ≤ n) (hhi : n ≤ 712252158) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 712252158 [6, 34, 0, 14, 2, 14, 10, 10, 16, 2, 6, 16, 20, 18, 8, 6, 2, 16, 50, 18, 36, 34, 12, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_712252159 {n : ℕ} (hlo : 712252159 ≤ n) (hhi : n ≤ 712572262) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 712572262 [20, 38, 12, 10, 8, 0, 8, 10, 6, 68, 6, 8, 6, 40, 16, 0, 12, 4, 30, 12, 30, 54, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_712572263 {n : ℕ} (hlo : 712572263 ≤ n) (hhi : n ≤ 712892482) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 712892482 [4, 20, 6, 56, 10, 2, 6, 12, 4, 4, 16, 20, 16, 0, 62, 20, 6, 4, 44, 0, 4, 0, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_712892483 {n : ℕ} (hlo : 712892483 ≤ n) (hhi : n ≤ 713212800) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 713212800 [28, 2, 18, 4, 0, 2, 16, 2, 10, 6, 2, 4, 6, 14, 34, 6, 6, 6, 50, 6, 10, 8, 16, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_713212801 {n : ℕ} (hlo : 713212801 ≤ n) (hhi : n ≤ 713533123) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 713533123 [14, 18, 2, 4, 62, 0, 26, 0, 2, 4, 0, 70, 8, 12, 28, 0, 4, 14, 40, 0, 20, 6, 72, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_713533124 {n : ℕ} (hlo : 713533124 ≤ n) (hhi : n ≤ 713853589) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 713853589 [4, 0, 14, 4, 14, 12, 10, 20, 36, 2, 6, 2, 30, 2, 0, 30, 12, 18, 6, 6, 12, 4, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_713853590 {n : ℕ} (hlo : 713853590 ≤ n) (hhi : n ≤ 714174043) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 714174043 [20, 32, 20, 8, 26, 10, 14, 10, 16, 38, 10, 24, 14, 22, 24, 12, 36, 18, 6, 24, 4, 24, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_714174044 {n : ℕ} (hlo : 714174044 ≤ n) (hhi : n ≤ 714494599) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 714494599 [14, 32, 34, 26, 36, 44, 14, 30, 20, 0, 26, 0, 16, 4, 20, 2, 0, 10, 0, 6, 6, 8, 12, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_714494600 {n : ℕ} (hlo : 714494600 ≤ n) (hhi : n ≤ 714815212) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 714815212 [10, 12, 2, 32, 10, 12, 2, 4, 22, 16, 4, 12, 4, 38, 22, 18, 14, 28, 24, 18, 24, 38, 24, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_714815213 {n : ℕ} (hlo : 714815213 ≤ n) (hhi : n ≤ 715135900) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 715135900 [16, 36, 10, 18, 20, 32, 20, 4, 16, 10, 10, 0, 10, 10, 4, 0, 42, 0, 6, 28, 14, 40, 26, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_715135901 {n : ℕ} (hlo : 715135901 ≤ n) (hhi : n ≤ 715456626) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 715456626 [20, 22, 18, 10, 48, 2, 8, 16, 10, 22, 10, 30, 22, 22, 32, 42, 2, 28, 8, 0, 12, 48, 24, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_715456627 {n : ℕ} (hlo : 715456627 ≤ n) (hhi : n ≤ 715777468) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 715777468 [12, 4, 26, 38, 14, 8, 24, 18, 4, 10, 2, 6, 10, 2, 64, 0, 18, 18, 14, 0, 12, 24, 46, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_715777469 {n : ℕ} (hlo : 715777469 ≤ n) (hhi : n ≤ 716098435) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 716098435 [4, 2, 0, 26, 28, 8, 12, 12, 10, 2, 18, 4, 22, 10, 8, 0, 2, 6, 10, 32, 52, 0, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_716098436 {n : ℕ} (hlo : 716098436 ≤ n) (hhi : n ≤ 716419410) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 716419410 [62, 34, 2, 0, 10, 0, 28, 22, 14, 16, 34, 12, 2, 6, 20, 0, 14, 34, 26, 0, 22, 0, 38, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_716419411 {n : ℕ} (hlo : 716419411 ≤ n) (hhi : n ≤ 716740453) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 716740453 [14, 48, 26, 14, 8, 14, 2, 46, 16, 0, 22, 22, 8, 16, 22, 12, 6, 12, 2, 36, 28, 12, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_716740454 {n : ℕ} (hlo : 716740454 ≤ n) (hhi : n ≤ 717061570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 717061570 [20, 2, 4, 26, 2, 20, 14, 20, 24, 20, 6, 26, 6, 62, 36, 0, 6, 0, 18, 36, 22, 2, 4, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_717061571 {n : ℕ} (hlo : 717061571 ≤ n) (hhi : n ≤ 717382749) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 717382749 [28, 2, 20, 8, 20, 2, 50, 14, 10, 0, 8, 12, 46, 22, 62, 0, 24, 20, 6, 6, 24, 18, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_717382750 {n : ℕ} (hlo : 717382750 ≤ n) (hhi : n ≤ 717704032) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 717704032 [36, 32, 4, 12, 40, 18, 2, 6, 10, 8, 0, 16, 52, 14, 18, 16, 10, 6, 0, 14, 12, 12, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_717704033 {n : ℕ} (hlo : 717704033 ≤ n) (hhi : n ≤ 718025400) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 718025400 [22, 12, 2, 4, 6, 10, 8, 26, 82, 2, 6, 46, 10, 8, 10, 4, 8, 0, 6, 0, 12, 0, 10, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_718025401 {n : ℕ} (hlo : 718025401 ≤ n) (hhi : n ≤ 718346757) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 718346757 [32, 6, 10, 56, 18, 28, 6, 44, 6, 4, 40, 26, 30, 58, 26, 0, 16, 32, 4, 6, 8, 16, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_718346758 {n : ℕ} (hlo : 718346758 ≤ n) (hhi : n ≤ 718668229) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 718668229 [2, 8, 6, 50, 4, 32, 6, 28, 4, 2, 6, 70, 14, 10, 10, 6, 10, 12, 14, 18, 18, 46, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_718668230 {n : ℕ} (hlo : 718668230 ≤ n) (hhi : n ≤ 718989729) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 718989729 [50, 38, 14, 8, 16, 0, 10, 0, 48, 2, 48, 2, 22, 36, 16, 22, 6, 24, 42, 30, 18, 6, 28, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_718989730 {n : ℕ} (hlo : 718989730 ≤ n) (hhi : n ≤ 719123717) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 719123717 [2, 12, 4, 36, 56, 22, 24, 4, 26, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro n hlo hhi
  by_cases h708416524 : n ≤ 708735757
  · exact covered_708416524 (by omega) h708416524
  by_cases h708735758 : n ≤ 709055061
  · exact covered_708735758 (by omega) h708735758
  by_cases h709055062 : n ≤ 709374493
  · exact covered_709055062 (by omega) h709055062
  by_cases h709374494 : n ≤ 709693966
  · exact covered_709374494 (by omega) h709374494
  by_cases h709693967 : n ≤ 710013495
  · exact covered_709693967 (by omega) h709693967
  by_cases h710013496 : n ≤ 710333098
  · exact covered_710013496 (by omega) h710013496
  by_cases h710333099 : n ≤ 710652774
  · exact covered_710333099 (by omega) h710333099
  by_cases h710652775 : n ≤ 710972527
  · exact covered_710652775 (by omega) h710652775
  by_cases h710972528 : n ≤ 711292297
  · exact covered_710972528 (by omega) h710972528
  by_cases h711292298 : n ≤ 711612183
  · exact covered_711292298 (by omega) h711292298
  by_cases h711612184 : n ≤ 711932106
  · exact covered_711612184 (by omega) h711612184
  by_cases h711932107 : n ≤ 712252158
  · exact covered_711932107 (by omega) h711932107
  by_cases h712252159 : n ≤ 712572262
  · exact covered_712252159 (by omega) h712252159
  by_cases h712572263 : n ≤ 712892482
  · exact covered_712572263 (by omega) h712572263
  by_cases h712892483 : n ≤ 713212800
  · exact covered_712892483 (by omega) h712892483
  by_cases h713212801 : n ≤ 713533123
  · exact covered_713212801 (by omega) h713212801
  by_cases h713533124 : n ≤ 713853589
  · exact covered_713533124 (by omega) h713533124
  by_cases h713853590 : n ≤ 714174043
  · exact covered_713853590 (by omega) h713853590
  by_cases h714174044 : n ≤ 714494599
  · exact covered_714174044 (by omega) h714174044
  by_cases h714494600 : n ≤ 714815212
  · exact covered_714494600 (by omega) h714494600
  by_cases h714815213 : n ≤ 715135900
  · exact covered_714815213 (by omega) h714815213
  by_cases h715135901 : n ≤ 715456626
  · exact covered_715135901 (by omega) h715135901
  by_cases h715456627 : n ≤ 715777468
  · exact covered_715456627 (by omega) h715456627
  by_cases h715777469 : n ≤ 716098435
  · exact covered_715777469 (by omega) h715777469
  by_cases h716098436 : n ≤ 716419410
  · exact covered_716098436 (by omega) h716098436
  by_cases h716419411 : n ≤ 716740453
  · exact covered_716419411 (by omega) h716419411
  by_cases h716740454 : n ≤ 717061570
  · exact covered_716740454 (by omega) h716740454
  by_cases h717061571 : n ≤ 717382749
  · exact covered_717061571 (by omega) h717061571
  by_cases h717382750 : n ≤ 717704032
  · exact covered_717382750 (by omega) h717382750
  by_cases h717704033 : n ≤ 718025400
  · exact covered_717704033 (by omega) h717704033
  by_cases h718025401 : n ≤ 718346757
  · exact covered_718025401 (by omega) h718025401
  by_cases h718346758 : n ≤ 718668229
  · exact covered_718346758 (by omega) h718346758
  by_cases h718668230 : n ≤ 718989729
  · exact covered_718668230 (by omega) h718668230
  exact covered_718989730 (by omega) hhi
