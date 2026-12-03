import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Prime windows from 384,470,405 through 392,356,990
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_384470405 {n : ℕ} (hlo : 384470405 ≤ n) (hhi : n ≤ 384705576) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 384705576 [16, 12, 14, 10, 0, 28, 2, 24, 6, 44, 22, 12, 8, 30, 4, 10, 10, 0, 32, 0, 42, 0, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_384705577 {n : ℕ} (hlo : 384705577 ≤ n) (hhi : n ≤ 384940860) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 384940860 [24, 16, 8, 2, 6, 16, 0, 10, 22, 4, 4, 4, 10, 28, 34, 8, 0, 6, 0, 0, 50, 0, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_384940861 {n : ℕ} (hlo : 384940861 ≤ n) (hhi : n ≤ 385176168) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 385176168 [2, 2, 8, 6, 2, 22, 30, 4, 20, 6, 2, 4, 0, 10, 62, 28, 36, 8, 12, 0, 34, 6, 48, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_385176169 {n : ℕ} (hlo : 385176169 ≤ n) (hhi : n ≤ 385411561) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 385411561 [30, 2, 8, 40, 6, 14, 28, 42, 0, 2, 28, 4, 6, 10, 4, 26, 2, 4, 6, 2, 28, 30, 18, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_385411562 {n : ℕ} (hlo : 385411562 ≤ n) (hhi : n ≤ 385647028) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 385647028 [16, 24, 2, 2, 62, 16, 48, 8, 0, 2, 0, 38, 0, 10, 28, 10, 30, 16, 0, 0, 6, 12, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_385647029 {n : ℕ} (hlo : 385647029 ≤ n) (hhi : n ≤ 385882609) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 385882609 [8, 2, 4, 6, 4, 2, 2, 0, 40, 0, 8, 12, 38, 22, 0, 16, 6, 24, 4, 2, 6, 10, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_385882610 {n : ℕ} (hlo : 385882610 ≤ n) (hhi : n ≤ 386118190) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 386118190 [2, 20, 2, 4, 18, 4, 12, 32, 16, 10, 16, 24, 8, 40, 18, 28, 10, 14, 28, 18, 20, 18, 34, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_386118191 {n : ℕ} (hlo : 386118191 ≤ n) (hhi : n ≤ 386353815) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 386353815 [22, 14, 8, 6, 10, 0, 4, 0, 36, 32, 22, 10, 4, 10, 84, 56, 6, 6, 56, 22, 2, 10, 30, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_386353816 {n : ℕ} (hlo : 386353816 ≤ n) (hhi : n ≤ 386589523) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 386589523 [0, 76, 2, 6, 28, 0, 20, 28, 4, 16, 14, 46, 6, 8, 54, 2, 0, 12, 8, 22, 24, 2, 22, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_386589524 {n : ℕ} (hlo : 386589524 ≤ n) (hhi : n ≤ 386825329) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 386825329 [16, 6, 4, 14, 6, 28, 8, 42, 10, 10, 10, 12, 16, 26, 10, 24, 0, 4, 44, 16, 0, 48, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_386825330 {n : ℕ} (hlo : 386825330 ≤ n) (hhi : n ≤ 387061122) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 387061122 [8, 10, 48, 80, 4, 6, 4, 0, 54, 10, 8, 22, 36, 4, 10, 20, 84, 26, 6, 0, 16, 54, 14, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_387061123 {n : ℕ} (hlo : 387061123 ≤ n) (hhi : n ≤ 387297090) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 387297090 [2, 20, 2, 0, 26, 4, 8, 14, 20, 18, 8, 10, 34, 36, 8, 40, 20, 0, 4, 18, 2, 18, 22, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_387297091 {n : ℕ} (hlo : 387297091 ≤ n) (hhi : n ≤ 387533098) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 387533098 [8, 18, 8, 10, 6, 58, 2, 32, 46, 2, 16, 18, 14, 22, 0, 14, 48, 0, 20, 22, 6, 20, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_387533099 {n : ℕ} (hlo : 387533099 ≤ n) (hhi : n ≤ 387769143) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 387769143 [8, 28, 0, 22, 8, 0, 2, 2, 6, 20, 60, 26, 22, 36, 16, 4, 12, 16, 14, 46, 62, 34, 30, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_387769144 {n : ℕ} (hlo : 387769144 ≤ n) (hhi : n ≤ 388005241) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 388005241 [8, 24, 10, 26, 42, 4, 18, 16, 34, 28, 4, 26, 24, 4, 2, 46, 36, 48, 0, 14, 60, 18, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_388005242 {n : ℕ} (hlo : 388005242 ≤ n) (hhi : n ≤ 388241472) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 388241472 [2, 2, 58, 0, 4, 6, 4, 26, 4, 20, 12, 2, 0, 14, 34, 4, 14, 10, 18, 48, 60, 32, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_388241473 {n : ℕ} (hlo : 388241473 ≤ n) (hhi : n ≤ 388477741) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 388477741 [44, 26, 0, 26, 26, 14, 2, 10, 8, 24, 8, 4, 18, 44, 28, 42, 0, 0, 84, 4, 0, 12, 14, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_388477742 {n : ℕ} (hlo : 388477742 ≤ n) (hhi : n ≤ 388714047) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 388714047 [2, 34, 0, 14, 20, 16, 6, 4, 4, 28, 10, 16, 22, 134, 28, 22, 18, 74, 42, 0, 12, 10, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_388714048 {n : ℕ} (hlo : 388714048 ≤ n) (hhi : n ≤ 388950462) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 388950462 [18, 2, 8, 8, 2, 46, 2, 54, 10, 28, 30, 56, 4, 12, 8, 4, 12, 38, 12, 28, 60, 12, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_388950463 {n : ℕ} (hlo : 388950463 ≤ n) (hhi : n ≤ 389186875) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 389186875 [2, 110, 8, 0, 38, 34, 20, 12, 48, 16, 70, 40, 2, 6, 2, 4, 24, 2, 28, 6, 38, 28, 48, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_389186876 {n : ℕ} (hlo : 389186876 ≤ n) (hhi : n ≤ 389423443) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 389423443 [28, 0, 4, 8, 20, 8, 32, 2, 4, 32, 30, 34, 2, 6, 34, 2, 2, 0, 18, 30, 22, 20, 34, 66] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_389423444 {n : ℕ} (hlo : 389423444 ≤ n) (hhi : n ≤ 389660029) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 389660029 [10, 54, 14, 26, 40, 12, 10, 0, 30, 2, 16, 36, 10, 26, 48, 16, 6, 0, 0, 36, 42, 46, 54, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_389660030 {n : ℕ} (hlo : 389660030 ≤ n) (hhi : n ≤ 389896840) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 389896840 [8, 20, 2, 2, 8, 16, 6, 2, 4, 0, 34, 4, 16, 22, 8, 0, 48, 6, 6, 4, 6, 2, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_389896841 {n : ℕ} (hlo : 389896841 ≤ n) (hhi : n ≤ 390133615) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 390133615 [20, 22, 36, 8, 8, 10, 18, 52, 14, 10, 6, 74, 22, 30, 10, 16, 0, 18, 16, 18, 6, 38, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_390133616 {n : ℕ} (hlo : 390133616 ≤ n) (hhi : n ≤ 390370516) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 390370516 [4, 2, 42, 32, 8, 16, 8, 0, 6, 34, 16, 4, 4, 2, 0, 16, 12, 6, 12, 46, 18, 50, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_390370517 {n : ℕ} (hlo : 390370517 ≤ n) (hhi : n ≤ 390607519) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 390607519 [4, 30, 16, 14, 20, 2, 30, 10, 20, 4, 10, 4, 0, 4, 26, 28, 24, 0, 2, 0, 0, 16, 2, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_390607520 {n : ℕ} (hlo : 390607520 ≤ n) (hhi : n ≤ 390844464) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 390844464 [8, 8, 38, 56, 10, 26, 18, 40, 26, 28, 34, 30, 8, 28, 12, 76, 10, 18, 0, 24, 8, 36, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_390844465 {n : ℕ} (hlo : 390844465 ≤ n) (hhi : n ≤ 391081579) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 391081579 [2, 0, 2, 20, 14, 2, 28, 12, 34, 18, 4, 4, 14, 4, 12, 16, 42, 6, 12, 24, 34, 14, 28, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_391081580 {n : ℕ} (hlo : 391081580 ≤ n) (hhi : n ≤ 391318681) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 391318681 [28, 12, 74, 82, 18, 16, 36, 20, 6, 4, 16, 2, 30, 20, 0, 4, 22, 6, 18, 2, 16, 2, 72, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_391318682 {n : ℕ} (hlo : 391318682 ≤ n) (hhi : n ≤ 391555869) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 391555869 [52, 14, 38, 14, 2, 24, 10, 8, 68, 16, 10, 10, 36, 4, 40, 10, 18, 22, 56, 12, 16, 6, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_391555870 {n : ℕ} (hlo : 391555870 ≤ n) (hhi : n ≤ 391793098) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 391793098 [8, 0, 4, 0, 8, 28, 2, 0, 0, 20, 72, 4, 92, 24, 52, 14, 12, 24, 72, 8, 24, 28, 6, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_391793099 {n : ℕ} (hlo : 391793099 ≤ n) (hhi : n ≤ 392030475) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 392030475 [28, 14, 0, 14, 28, 0, 26, 2, 24, 26, 12, 14, 54, 4, 10, 4, 22, 42, 12, 18, 26, 6, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_392030476 {n : ℕ} (hlo : 392030476 ≤ n) (hhi : n ≤ 392267928) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 392267928 [8, 24, 44, 64, 20, 60, 2, 16, 8, 6, 22, 8, 6, 2, 4, 6, 6, 10, 30, 8, 36, 4, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_392267929 {n : ℕ} (hlo : 392267929 ≤ n) (hhi : n ≤ 392356990) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 392356990 [80, 6, 26, 16, 14, 6, 4, 0, 0] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h384470405 : n ≤ 384705576
  · exact covered_384470405 (by omega) h384470405
  by_cases h384705577 : n ≤ 384940860
  · exact covered_384705577 (by omega) h384705577
  by_cases h384940861 : n ≤ 385176168
  · exact covered_384940861 (by omega) h384940861
  by_cases h385176169 : n ≤ 385411561
  · exact covered_385176169 (by omega) h385176169
  by_cases h385411562 : n ≤ 385647028
  · exact covered_385411562 (by omega) h385411562
  by_cases h385647029 : n ≤ 385882609
  · exact covered_385647029 (by omega) h385647029
  by_cases h385882610 : n ≤ 386118190
  · exact covered_385882610 (by omega) h385882610
  by_cases h386118191 : n ≤ 386353815
  · exact covered_386118191 (by omega) h386118191
  by_cases h386353816 : n ≤ 386589523
  · exact covered_386353816 (by omega) h386353816
  by_cases h386589524 : n ≤ 386825329
  · exact covered_386589524 (by omega) h386589524
  by_cases h386825330 : n ≤ 387061122
  · exact covered_386825330 (by omega) h386825330
  by_cases h387061123 : n ≤ 387297090
  · exact covered_387061123 (by omega) h387061123
  by_cases h387297091 : n ≤ 387533098
  · exact covered_387297091 (by omega) h387297091
  by_cases h387533099 : n ≤ 387769143
  · exact covered_387533099 (by omega) h387533099
  by_cases h387769144 : n ≤ 388005241
  · exact covered_387769144 (by omega) h387769144
  by_cases h388005242 : n ≤ 388241472
  · exact covered_388005242 (by omega) h388005242
  by_cases h388241473 : n ≤ 388477741
  · exact covered_388241473 (by omega) h388241473
  by_cases h388477742 : n ≤ 388714047
  · exact covered_388477742 (by omega) h388477742
  by_cases h388714048 : n ≤ 388950462
  · exact covered_388714048 (by omega) h388714048
  by_cases h388950463 : n ≤ 389186875
  · exact covered_388950463 (by omega) h388950463
  by_cases h389186876 : n ≤ 389423443
  · exact covered_389186876 (by omega) h389186876
  by_cases h389423444 : n ≤ 389660029
  · exact covered_389423444 (by omega) h389423444
  by_cases h389660030 : n ≤ 389896840
  · exact covered_389660030 (by omega) h389660030
  by_cases h389896841 : n ≤ 390133615
  · exact covered_389896841 (by omega) h389896841
  by_cases h390133616 : n ≤ 390370516
  · exact covered_390133616 (by omega) h390133616
  by_cases h390370517 : n ≤ 390607519
  · exact covered_390370517 (by omega) h390370517
  by_cases h390607520 : n ≤ 390844464
  · exact covered_390607520 (by omega) h390607520
  by_cases h390844465 : n ≤ 391081579
  · exact covered_390844465 (by omega) h390844465
  by_cases h391081580 : n ≤ 391318681
  · exact covered_391081580 (by omega) h391081580
  by_cases h391318682 : n ≤ 391555869
  · exact covered_391318682 (by omega) h391318682
  by_cases h391555870 : n ≤ 391793098
  · exact covered_391555870 (by omega) h391555870
  by_cases h391793099 : n ≤ 392030475
  · exact covered_391793099 (by omega) h391793099
  by_cases h392030476 : n ≤ 392267928
  · exact covered_392030476 (by omega) h392030476
  exact covered_392267929 (by omega) hhi
