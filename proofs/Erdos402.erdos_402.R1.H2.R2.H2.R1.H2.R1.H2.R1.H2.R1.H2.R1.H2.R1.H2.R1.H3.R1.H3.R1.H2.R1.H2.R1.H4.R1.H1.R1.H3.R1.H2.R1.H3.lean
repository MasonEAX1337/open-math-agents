import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-!
# Prime windows from 249,765,647 through 256,137,494
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_249765647 {n : ℕ} (hlo : 249765647 ≤ n) (hhi : n ≤ 249955204) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 249955204 [4, 6, 2, 8, 34, 12, 16, 0, 10, 16, 18, 28, 8, 24, 14, 12, 10, 20, 6, 0, 12, 0, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_249955205 {n : ℕ} (hlo : 249955205 ≤ n) (hhi : n ≤ 250144824) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 250144824 [10, 2, 8, 2, 8, 20, 2, 8, 28, 22, 4, 4, 14, 16, 6, 10, 10, 50, 28, 8, 22, 0, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_250144825 {n : ℕ} (hlo : 250144825 ≤ n) (hhi : n ≤ 250334437) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 250334437 [56, 2, 18, 10, 6, 28, 6, 22, 20, 10, 36, 4, 4, 4, 22, 4, 42, 72, 46, 0, 26, 10, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_250334438 {n : ℕ} (hlo : 250334438 ≤ n) (hhi : n ≤ 250524078) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 250524078 [34, 14, 6, 20, 44, 4, 54, 8, 48, 14, 28, 10, 0, 8, 10, 10, 0, 12, 18, 110, 12, 18, 48, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_250524079 {n : ℕ} (hlo : 250524079 ≤ n) (hhi : n ≤ 250713946) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 250713946 [14, 2, 18, 10, 6, 10, 0, 14, 4, 0, 14, 10, 4, 0, 2, 34, 72, 0, 8, 0, 12, 0, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_250713947 {n : ℕ} (hlo : 250713947 ≤ n) (hhi : n ≤ 250903839) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 250903839 [20, 38, 8, 14, 4, 0, 26, 22, 4, 4, 10, 8, 0, 22, 20, 6, 6, 0, 10, 44, 12, 12, 0, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_250903840 {n : ℕ} (hlo : 250903840 ≤ n) (hhi : n ≤ 251093763) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 251093763 [8, 0, 14, 14, 8, 14, 10, 86, 22, 8, 12, 22, 4, 38, 4, 10, 24, 0, 8, 0, 6, 30, 72, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_251093764 {n : ℕ} (hlo : 251093764 ≤ n) (hhi : n ≤ 251283820) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 251283820 [24, 4, 26, 8, 0, 8, 4, 48, 12, 16, 22, 4, 8, 0, 16, 4, 4, 26, 12, 18, 16, 6, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_251283821 {n : ℕ} (hlo : 251283821 ≤ n) (hhi : n ≤ 251473873) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 251473873 [32, 26, 8, 20, 2, 4, 14, 20, 16, 50, 54, 4, 32, 10, 12, 4, 18, 0, 28, 6, 6, 62, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_251473874 {n : ℕ} (hlo : 251473874 ≤ n) (hhi : n ≤ 251664028) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 251664028 [28, 36, 40, 30, 2, 8, 10, 0, 4, 10, 12, 16, 52, 20, 4, 4, 2, 6, 30, 12, 4, 18, 26, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_251664029 {n : ℕ} (hlo : 251664029 ≤ n) (hhi : n ≤ 251854179) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 251854179 [10, 14, 14, 6, 10, 6, 2, 26, 40, 66, 8, 6, 10, 10, 14, 4, 8, 6, 10, 102, 48, 36, 38, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_251854180 {n : ℕ} (hlo : 251854180 ≤ n) (hhi : n ≤ 252044494) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 252044494 [12, 8, 16, 6, 14, 4, 2, 0, 46, 6, 2, 36, 2, 34, 34, 16, 44, 6, 12, 16, 2, 6, 0, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_252044495 {n : ℕ} (hlo : 252044495 ≤ n) (hhi : n ≤ 252234852) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 252234852 [2, 16, 8, 26, 2, 8, 2, 62, 50, 22, 0, 8, 0, 8, 48, 16, 12, 6, 16, 2, 4, 26, 52, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_252234853 {n : ℕ} (hlo : 252234853 ≤ n) (hhi : n ≤ 252425338) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 252425338 [18, 4, 0, 2, 8, 14, 44, 4, 4, 16, 10, 20, 0, 4, 14, 16, 14, 12, 4, 12, 68, 0, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_252425339 {n : ℕ} (hlo : 252425339 ≤ n) (hhi : n ≤ 252615919) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 252615919 [4, 20, 14, 0, 8, 2, 2, 20, 16, 22, 28, 6, 4, 4, 2, 24, 48, 6, 4, 2, 4, 8, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_252615920 {n : ℕ} (hlo : 252615920 ≤ n) (hhi : n ≤ 252806449) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 252806449 [22, 60, 2, 14, 4, 0, 34, 12, 4, 16, 16, 10, 10, 28, 4, 18, 52, 20, 28, 12, 30, 86, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_252806450 {n : ℕ} (hlo : 252806450 ≤ n) (hhi : n ≤ 252997074) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 252997074 [2, 10, 38, 2, 26, 8, 2, 2, 10, 28, 4, 4, 34, 38, 0, 16, 46, 48, 8, 0, 46, 60, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_252997075 {n : ℕ} (hlo : 252997075 ≤ n) (hhi : n ≤ 253187883) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 253187883 [2, 2, 8, 18, 2, 8, 4, 12, 0, 10, 8, 0, 14, 4, 12, 22, 0, 0, 28, 42, 8, 6, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_253187884 {n : ℕ} (hlo : 253187884 ≤ n) (hhi : n ≤ 253378579) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 253378579 [0, 28, 56, 122, 6, 28, 8, 38, 4, 8, 12, 16, 22, 2, 4, 22, 18, 2, 34, 12, 24, 26, 28, 78] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_253378580 {n : ℕ} (hlo : 253378580 ≤ n) (hhi : n ≤ 253569558) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 253569558 [2, 10, 8, 36, 2, 2, 2, 4, 2, 4, 6, 8, 16, 16, 4, 4, 0, 6, 2, 0, 10, 6, 26, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_253569559 {n : ℕ} (hlo : 253569559 ≤ n) (hhi : n ≤ 253760487) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 253760487 [20, 20, 30, 34, 36, 4, 0, 2, 0, 8, 28, 52, 24, 8, 12, 2, 12, 44, 16, 14, 30, 0, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_253760488 {n : ℕ} (hlo : 253760488 ≤ n) (hhi : n ≤ 253951408) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 253951408 [12, 32, 116, 38, 4, 12, 14, 8, 24, 40, 14, 10, 12, 26, 4, 64, 8, 18, 54, 16, 18, 12, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_253951409 {n : ℕ} (hlo : 253951409 ≤ n) (hhi : n ≤ 254142552) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 254142552 [8, 8, 10, 14, 20, 26, 12, 8, 0, 4, 4, 16, 14, 0, 2, 34, 14, 12, 4, 2, 42, 4, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_254142553 {n : ℕ} (hlo : 254142553 ≤ n) (hhi : n ≤ 254333725) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 254333725 [18, 2, 2, 14, 2, 20, 74, 2, 6, 2, 12, 2, 24, 10, 4, 4, 40, 30, 36, 12, 2, 24, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_254333726 {n : ℕ} (hlo : 254333726 ≤ n) (hhi : n ≤ 254525011) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 254525011 [10, 2, 2, 18, 8, 22, 0, 8, 16, 16, 28, 22, 0, 2, 10, 4, 6, 2, 10, 8, 0, 30, 10, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_254525012 {n : ℕ} (hlo : 254525012 ≤ n) (hhi : n ≤ 254716342) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 254716342 [4, 24, 20, 22, 26, 36, 8, 2, 24, 8, 28, 12, 2, 6, 10, 34, 12, 12, 0, 6, 0, 36, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_254716343 {n : ℕ} (hlo : 254716343 ≤ n) (hhi : n ≤ 254907757) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 254907757 [28, 2, 2, 2, 30, 28, 6, 2, 40, 4, 24, 20, 12, 16, 20, 22, 8, 4, 2, 12, 4, 0, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_254907758 {n : ℕ} (hlo : 254907758 ≤ n) (hhi : n ≤ 255099205) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 255099205 [38, 14, 10, 0, 14, 70, 8, 14, 4, 20, 28, 18, 20, 0, 22, 10, 10, 2, 4, 12, 14, 18, 22, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_255099206 {n : ℕ} (hlo : 255099206 ≤ n) (hhi : n ≤ 255290724) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 255290724 [10, 36, 4, 2, 2, 98, 14, 2, 44, 10, 4, 6, 14, 12, 4, 4, 28, 8, 16, 8, 18, 0, 46, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_255290725 {n : ℕ} (hlo : 255290725 ≤ n) (hhi : n ≤ 255482266) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 255482266 [2, 6, 2, 10, 8, 0, 52, 30, 18, 38, 28, 40, 6, 50, 0, 16, 30, 10, 12, 14, 6, 88, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_255482267 {n : ℕ} (hlo : 255482267 ≤ n) (hhi : n ≤ 255673957) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 255673957 [32, 8, 8, 20, 2, 4, 6, 8, 4, 30, 8, 64, 10, 0, 16, 50, 8, 12, 16, 6, 14, 0, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_255673958 {n : ℕ} (hlo : 255673958 ≤ n) (hhi : n ≤ 255865722) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 255865722 [4, 26, 32, 2, 12, 2, 2, 58, 8, 12, 46, 44, 18, 8, 4, 0, 12, 4, 2, 28, 0, 6, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_255865723 {n : ℕ} (hlo : 255865723 ≤ n) (hhi : n ≤ 256057587) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 256057587 [14, 12, 4, 0, 16, 0, 4, 2, 8, 4, 6, 22, 2, 4, 4, 10, 8, 6, 60, 0, 6, 28, 2, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_256057588 {n : ℕ} (hlo : 256057588 ≤ n) (hhi : n ≤ 256137494) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 256137494 [6, 16, 30, 74, 4, 54, 2, 10, 26, 10] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases h249765647 : n ≤ 249955204
  · exact covered_249765647 (by omega) h249765647
  by_cases h249955205 : n ≤ 250144824
  · exact covered_249955205 (by omega) h249955205
  by_cases h250144825 : n ≤ 250334437
  · exact covered_250144825 (by omega) h250144825
  by_cases h250334438 : n ≤ 250524078
  · exact covered_250334438 (by omega) h250334438
  by_cases h250524079 : n ≤ 250713946
  · exact covered_250524079 (by omega) h250524079
  by_cases h250713947 : n ≤ 250903839
  · exact covered_250713947 (by omega) h250713947
  by_cases h250903840 : n ≤ 251093763
  · exact covered_250903840 (by omega) h250903840
  by_cases h251093764 : n ≤ 251283820
  · exact covered_251093764 (by omega) h251093764
  by_cases h251283821 : n ≤ 251473873
  · exact covered_251283821 (by omega) h251283821
  by_cases h251473874 : n ≤ 251664028
  · exact covered_251473874 (by omega) h251473874
  by_cases h251664029 : n ≤ 251854179
  · exact covered_251664029 (by omega) h251664029
  by_cases h251854180 : n ≤ 252044494
  · exact covered_251854180 (by omega) h251854180
  by_cases h252044495 : n ≤ 252234852
  · exact covered_252044495 (by omega) h252044495
  by_cases h252234853 : n ≤ 252425338
  · exact covered_252234853 (by omega) h252234853
  by_cases h252425339 : n ≤ 252615919
  · exact covered_252425339 (by omega) h252425339
  by_cases h252615920 : n ≤ 252806449
  · exact covered_252615920 (by omega) h252615920
  by_cases h252806450 : n ≤ 252997074
  · exact covered_252806450 (by omega) h252806450
  by_cases h252997075 : n ≤ 253187883
  · exact covered_252997075 (by omega) h252997075
  by_cases h253187884 : n ≤ 253378579
  · exact covered_253187884 (by omega) h253187884
  by_cases h253378580 : n ≤ 253569558
  · exact covered_253378580 (by omega) h253378580
  by_cases h253569559 : n ≤ 253760487
  · exact covered_253569559 (by omega) h253569559
  by_cases h253760488 : n ≤ 253951408
  · exact covered_253760488 (by omega) h253760488
  by_cases h253951409 : n ≤ 254142552
  · exact covered_253951409 (by omega) h253951409
  by_cases h254142553 : n ≤ 254333725
  · exact covered_254142553 (by omega) h254142553
  by_cases h254333726 : n ≤ 254525011
  · exact covered_254333726 (by omega) h254333726
  by_cases h254525012 : n ≤ 254716342
  · exact covered_254525012 (by omega) h254525012
  by_cases h254716343 : n ≤ 254907757
  · exact covered_254716343 (by omega) h254716343
  by_cases h254907758 : n ≤ 255099205
  · exact covered_254907758 (by omega) h254907758
  by_cases h255099206 : n ≤ 255290724
  · exact covered_255099206 (by omega) h255099206
  by_cases h255290725 : n ≤ 255482266
  · exact covered_255290725 (by omega) h255290725
  by_cases h255482267 : n ≤ 255673957
  · exact covered_255482267 (by omega) h255482267
  by_cases h255673958 : n ≤ 255865722
  · exact covered_255673958 (by omega) h255673958
  by_cases h255865723 : n ≤ 256057587
  · exact covered_255865723 (by omega) h255865723
  exact covered_256057588 (by omega) hhi
