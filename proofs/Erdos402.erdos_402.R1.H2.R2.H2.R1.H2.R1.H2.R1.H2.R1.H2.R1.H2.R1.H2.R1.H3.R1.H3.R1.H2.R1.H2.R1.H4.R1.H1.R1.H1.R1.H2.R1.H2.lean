import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-!
# Prime windows from 116,643,278 through 121,008,412
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_116643278 {n : ℕ} (hlo : 116643278 ≤ n) (hhi : n ≤ 116772772) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 116772772 [4, 0, 4, 12, 2, 26, 2, 52, 4, 0, 10, 10, 2, 18, 10, 6, 18, 36, 18, 48, 4, 2, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_116772773 {n : ℕ} (hlo : 116772773 ≤ n) (hhi : n ≤ 116902273) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 116902273 [52, 12, 26, 46, 8, 0, 10, 8, 70, 18, 22, 8, 22, 24, 34, 18, 0, 4, 32, 6, 4, 26, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_116902274 {n : ℕ} (hlo : 116902274 ≤ n) (hhi : n ≤ 117031870) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 117031870 [8, 10, 30, 14, 20, 2, 28, 14, 36, 40, 64, 16, 14, 16, 6, 10, 14, 0, 28, 12, 14, 0, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_117031871 {n : ℕ} (hlo : 117031871 ≤ n) (hhi : n ≤ 117161619) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 117161619 [4, 20, 8, 2, 0, 20, 4, 4, 4, 28, 14, 4, 30, 10, 4, 6, 4, 6, 14, 0, 16, 20, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_117161620 {n : ℕ} (hlo : 117161620 ≤ n) (hhi : n ≤ 117291355) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 117291355 [6, 46, 0, 8, 44, 14, 4, 14, 4, 0, 4, 28, 20, 12, 14, 0, 30, 2, 52, 14, 12, 30, 18, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_117291356 {n : ℕ} (hlo : 117291356 ≤ n) (hhi : n ≤ 117421209) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 117421209 [2, 2, 4, 32, 2, 2, 0, 10, 16, 16, 30, 16, 28, 10, 8, 2, 30, 10, 18, 14, 12, 34, 2, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_117421210 {n : ℕ} (hlo : 117421210 ≤ n) (hhi : n ≤ 117551065) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 117551065 [8, 12, 8, 8, 26, 10, 42, 4, 6, 4, 10, 10, 46, 16, 10, 18, 6, 10, 60, 122, 0, 6, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_117551066 {n : ℕ} (hlo : 117551066 ≤ n) (hhi : n ≤ 117681058) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 117681058 [8, 4, 8, 6, 44, 20, 16, 26, 6, 2, 0, 4, 8, 18, 10, 18, 4, 24, 0, 0, 12, 24, 32, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_117681059 {n : ℕ} (hlo : 117681059 ≤ n) (hhi : n ≤ 117811074) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 117811074 [20, 10, 0, 68, 8, 20, 8, 4, 0, 14, 66, 8, 24, 52, 28, 0, 28, 8, 10, 20, 10, 2, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_117811075 {n : ℕ} (hlo : 117811075 ≤ n) (hhi : n ≤ 117941236) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 117941236 [2, 14, 54, 10, 6, 10, 20, 10, 2, 10, 10, 0, 16, 10, 28, 0, 10, 0, 30, 0, 8, 10, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_117941237 {n : ℕ} (hlo : 117941237 ≤ n) (hhi : n ≤ 118071355) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 118071355 [14, 28, 24, 46, 12, 16, 6, 0, 50, 4, 130, 22, 16, 22, 0, 10, 8, 10, 24, 2, 0, 36, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_118071356 {n : ℕ} (hlo : 118071356 ≤ n) (hhi : n ≤ 118201587) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 118201587 [10, 12, 4, 6, 4, 38, 18, 16, 4, 4, 24, 2, 24, 2, 12, 48, 4, 6, 68, 60, 4, 2, 6, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_118201588 {n : ℕ} (hlo : 118201588 ≤ n) (hhi : n ≤ 118331890) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 118331890 [6, 2, 2, 4, 54, 76, 14, 44, 10, 16, 64, 16, 6, 4, 8, 30, 8, 4, 24, 6, 8, 4, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_118331891 {n : ℕ} (hlo : 118331891 ≤ n) (hhi : n ≤ 118462299) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 118462299 [8, 2, 20, 32, 16, 0, 14, 24, 28, 32, 4, 0, 2, 10, 46, 20, 6, 6, 0, 30, 0, 22, 20, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_118462300 {n : ℕ} (hlo : 118462300 ≤ n) (hhi : n ≤ 118592794) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 118592794 [6, 16, 0, 26, 2, 22, 14, 10, 14, 0, 14, 30, 8, 18, 2, 26, 0, 30, 12, 16, 14, 10, 38, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_118592795 {n : ℕ} (hlo : 118592795 ≤ n) (hhi : n ≤ 118723369) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 118723369 [16, 32, 2, 6, 2, 8, 2, 4, 16, 24, 22, 10, 14, 4, 4, 0, 60, 8, 6, 16, 6, 44, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_118723370 {n : ℕ} (hlo : 118723370 ≤ n) (hhi : n ≤ 118854001) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 118854001 [20, 14, 8, 20, 40, 36, 16, 2, 0, 8, 22, 30, 14, 40, 16, 0, 6, 0, 20, 12, 6, 0, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_118854002 {n : ℕ} (hlo : 118854002 ≤ n) (hhi : n ≤ 118984681) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 118984681 [2, 38, 28, 90, 4, 2, 20, 26, 0, 2, 12, 20, 10, 34, 0, 52, 32, 0, 4, 0, 18, 0, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_118984682 {n : ℕ} (hlo : 118984682 ≤ n) (hhi : n ≤ 119115453) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 119115453 [22, 8, 0, 4, 0, 22, 66, 16, 10, 4, 12, 52, 38, 22, 6, 0, 16, 6, 2, 0, 4, 20, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_119115454 {n : ℕ} (hlo : 119115454 ≤ n) (hhi : n ≤ 119246272) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 119246272 [56, 20, 30, 2, 16, 0, 16, 22, 34, 14, 4, 10, 6, 68, 12, 8, 6, 8, 0, 4, 6, 36, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_119246273 {n : ℕ} (hlo : 119246273 ≤ n) (hhi : n ≤ 119377185) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 119377185 [26, 10, 30, 4, 32, 14, 0, 16, 14, 10, 16, 0, 16, 2, 16, 46, 6, 6, 12, 30, 8, 6, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_119377186 {n : ℕ} (hlo : 119377186 ≤ n) (hhi : n ≤ 119508082) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 119508082 [32, 14, 44, 8, 26, 8, 8, 26, 34, 58, 22, 26, 10, 4, 24, 10, 54, 12, 0, 42, 12, 24, 30, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_119508083 {n : ℕ} (hlo : 119508083 ≤ n) (hhi : n ≤ 119639118) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 119639118 [2, 4, 36, 2, 16, 32, 20, 2, 32, 6, 38, 0, 2, 4, 16, 22, 14, 16, 48, 2, 6, 16, 62, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_119639119 {n : ℕ} (hlo : 119639119 ≤ n) (hhi : n ≤ 119770246) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 119770246 [6, 8, 10, 2, 8, 0, 14, 26, 12, 8, 6, 16, 62, 24, 16, 4, 16, 60, 0, 30, 8, 12, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_119770247 {n : ℕ} (hlo : 119770247 ≤ n) (hhi : n ≤ 119901484) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 119901484 [32, 14, 10, 24, 10, 0, 2, 20, 34, 6, 38, 0, 8, 28, 4, 0, 16, 0, 2, 4, 0, 14, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_119901485 {n : ℕ} (hlo : 119901485 ≤ n) (hhi : n ≤ 120032770) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 120032770 [8, 22, 26, 0, 22, 2, 8, 18, 0, 14, 6, 20, 0, 28, 40, 8, 56, 16, 0, 14, 6, 10, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_120032771 {n : ℕ} (hlo : 120032771 ≤ n) (hhi : n ≤ 120164061) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 120164061 [8, 38, 20, 2, 4, 68, 8, 12, 6, 10, 8, 10, 24, 26, 0, 4, 40, 14, 0, 42, 46, 60, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_120164062 {n : ℕ} (hlo : 120164062 ≤ n) (hhi : n ≤ 120295480) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 120295480 [6, 20, 4, 6, 4, 32, 36, 2, 30, 14, 4, 0, 22, 20, 4, 12, 12, 16, 8, 18, 22, 2, 48, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_120295481 {n : ℕ} (hlo : 120295481 ≤ n) (hhi : n ≤ 120426954) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 120426954 [4, 24, 10, 12, 2, 8, 14, 4, 26, 18, 26, 18, 4, 10, 16, 20, 24, 12, 80, 10, 26, 4, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_120426955 {n : ℕ} (hlo : 120426955 ≤ n) (hhi : n ≤ 120558477) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 120558477 [8, 14, 38, 18, 4, 30, 20, 28, 10, 14, 18, 8, 88, 0, 2, 42, 46, 18, 0, 0, 0, 2, 18, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_120558478 {n : ℕ} (hlo : 120558478 ≤ n) (hhi : n ≤ 120690099) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 120690099 [6, 8, 2, 34, 24, 10, 14, 14, 2, 0, 4, 10, 4, 8, 18, 56, 12, 30, 12, 26, 10, 44, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_120690100 {n : ℕ} (hlo : 120690100 ≤ n) (hhi : n ≤ 120821788) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 120821788 [30, 10, 12, 14, 2, 14, 32, 8, 12, 4, 14, 0, 26, 6, 14, 24, 24, 72, 24, 0, 10, 18, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_120821789 {n : ℕ} (hlo : 120821789 ≤ n) (hhi : n ≤ 120953544) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 120953544 [8, 34, 12, 2, 28, 0, 4, 26, 8, 4, 36, 14, 12, 14, 4, 6, 42, 4, 6, 0, 72, 36, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_120953545 {n : ℕ} (hlo : 120953545 ≤ n) (hhi : n ≤ 121008412) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 121008412 [62, 30, 14, 22, 24, 4, 42, 4, 28, 40] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n hlo hhi
  by_cases h116643278 : n ≤ 116772772
  · exact covered_116643278 (by omega) h116643278
  by_cases h116772773 : n ≤ 116902273
  · exact covered_116772773 (by omega) h116772773
  by_cases h116902274 : n ≤ 117031870
  · exact covered_116902274 (by omega) h116902274
  by_cases h117031871 : n ≤ 117161619
  · exact covered_117031871 (by omega) h117031871
  by_cases h117161620 : n ≤ 117291355
  · exact covered_117161620 (by omega) h117161620
  by_cases h117291356 : n ≤ 117421209
  · exact covered_117291356 (by omega) h117291356
  by_cases h117421210 : n ≤ 117551065
  · exact covered_117421210 (by omega) h117421210
  by_cases h117551066 : n ≤ 117681058
  · exact covered_117551066 (by omega) h117551066
  by_cases h117681059 : n ≤ 117811074
  · exact covered_117681059 (by omega) h117681059
  by_cases h117811075 : n ≤ 117941236
  · exact covered_117811075 (by omega) h117811075
  by_cases h117941237 : n ≤ 118071355
  · exact covered_117941237 (by omega) h117941237
  by_cases h118071356 : n ≤ 118201587
  · exact covered_118071356 (by omega) h118071356
  by_cases h118201588 : n ≤ 118331890
  · exact covered_118201588 (by omega) h118201588
  by_cases h118331891 : n ≤ 118462299
  · exact covered_118331891 (by omega) h118331891
  by_cases h118462300 : n ≤ 118592794
  · exact covered_118462300 (by omega) h118462300
  by_cases h118592795 : n ≤ 118723369
  · exact covered_118592795 (by omega) h118592795
  by_cases h118723370 : n ≤ 118854001
  · exact covered_118723370 (by omega) h118723370
  by_cases h118854002 : n ≤ 118984681
  · exact covered_118854002 (by omega) h118854002
  by_cases h118984682 : n ≤ 119115453
  · exact covered_118984682 (by omega) h118984682
  by_cases h119115454 : n ≤ 119246272
  · exact covered_119115454 (by omega) h119115454
  by_cases h119246273 : n ≤ 119377185
  · exact covered_119246273 (by omega) h119246273
  by_cases h119377186 : n ≤ 119508082
  · exact covered_119377186 (by omega) h119377186
  by_cases h119508083 : n ≤ 119639118
  · exact covered_119508083 (by omega) h119508083
  by_cases h119639119 : n ≤ 119770246
  · exact covered_119639119 (by omega) h119639119
  by_cases h119770247 : n ≤ 119901484
  · exact covered_119770247 (by omega) h119770247
  by_cases h119901485 : n ≤ 120032770
  · exact covered_119901485 (by omega) h119901485
  by_cases h120032771 : n ≤ 120164061
  · exact covered_120032771 (by omega) h120032771
  by_cases h120164062 : n ≤ 120295480
  · exact covered_120164062 (by omega) h120164062
  by_cases h120295481 : n ≤ 120426954
  · exact covered_120295481 (by omega) h120295481
  by_cases h120426955 : n ≤ 120558477
  · exact covered_120426955 (by omega) h120426955
  by_cases h120558478 : n ≤ 120690099
  · exact covered_120558478 (by omega) h120558478
  by_cases h120690100 : n ≤ 120821788
  · exact covered_120690100 (by omega) h120690100
  by_cases h120821789 : n ≤ 120953544
  · exact covered_120821789 (by omega) h120821789
  exact covered_120953545 (by omega) hhi
