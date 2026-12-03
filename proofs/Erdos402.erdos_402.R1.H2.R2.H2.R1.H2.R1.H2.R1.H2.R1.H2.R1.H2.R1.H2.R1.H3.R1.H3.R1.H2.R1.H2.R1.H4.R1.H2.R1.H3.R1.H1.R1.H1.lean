import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-!
# Prime windows from 484,467,035 through 493,316,090
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_484467035 {n : ℕ} (hlo : 484467035 ≤ n) (hhi : n ≤ 484730944) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 484730944 [50, 12, 22, 58, 34, 16, 0, 0, 2, 40, 18, 32, 24, 18, 26, 4, 30, 22, 14, 48, 28, 20, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_484730945 {n : ℕ} (hlo : 484730945 ≤ n) (hhi : n ≤ 484994986) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 484994986 [8, 16, 4, 16, 4, 12, 60, 62, 0, 18, 30, 22, 18, 2, 2, 10, 32, 14, 2, 2, 6, 58, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_484994987 {n : ℕ} (hlo : 484994987 ≤ n) (hhi : n ≤ 485259098) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 485259098 [10, 4, 56, 4, 64, 18, 2, 82, 6, 2, 6, 6, 10, 4, 2, 12, 38, 10, 50, 14, 8, 2, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_485259099 {n : ℕ} (hlo : 485259099 ≤ n) (hhi : n ≤ 485523316) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 485523316 [24, 4, 38, 4, 24, 28, 2, 12, 6, 12, 16, 24, 26, 6, 14, 2, 4, 20, 2, 54, 14, 6, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_485523317 {n : ℕ} (hlo : 485523317 ≤ n) (hhi : n ≤ 485787631) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 485787631 [26, 22, 18, 4, 8, 8, 54, 12, 4, 0, 12, 26, 0, 14, 0, 10, 2, 12, 52, 6, 2, 10, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_485787632 {n : ℕ} (hlo : 485787632 ≤ n) (hhi : n ≤ 486052018) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 486052018 [2, 24, 4, 2, 48, 12, 18, 10, 8, 12, 4, 18, 20, 6, 10, 14, 12, 2, 4, 2, 8, 20, 46, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_486052019 {n : ℕ} (hlo : 486052019 ≤ n) (hhi : n ≤ 486316441) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 486316441 [4, 20, 0, 40, 4, 22, 32, 16, 30, 18, 0, 24, 12, 2, 10, 14, 8, 6, 2, 62, 26, 4, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_486316442 {n : ℕ} (hlo : 486316442 ≤ n) (hhi : n ≤ 486580939) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 486580939 [4, 14, 6, 2, 22, 60, 56, 82, 0, 0, 2, 0, 12, 14, 20, 6, 8, 8, 8, 16, 18, 0, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_486580940 {n : ℕ} (hlo : 486580940 ≤ n) (hhi : n ≤ 486845546) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 486845546 [10, 20, 12, 28, 8, 14, 22, 20, 6, 12, 10, 12, 2, 2, 14, 14, 8, 2, 14, 0, 4, 28, 10, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_486845547 {n : ℕ} (hlo : 486845547 ≤ n) (hhi : n ≤ 487110202) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 487110202 [22, 36, 8, 4, 6, 12, 6, 4, 2, 24, 0, 10, 0, 20, 8, 8, 4, 14, 24, 2, 14, 34, 82, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_487110203 {n : ℕ} (hlo : 487110203 ≤ n) (hhi : n ≤ 487374875) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 487374875 [38, 12, 8, 0, 8, 0, 14, 4, 32, 28, 14, 12, 4, 50, 10, 6, 10, 26, 12, 26, 20, 6, 86, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_487374876 {n : ℕ} (hlo : 487374876 ≤ n) (hhi : n ≤ 487639703) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 487639703 [0, 2, 18, 28, 26, 20, 16, 14, 12, 4, 24, 2, 6, 0, 22, 24, 2, 10, 6, 32, 8, 4, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_487639704 {n : ℕ} (hlo : 487639704 ≤ n) (hhi : n ≤ 487904558) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 487904558 [30, 44, 4, 58, 10, 14, 22, 92, 16, 0, 6, 0, 8, 6, 14, 4, 8, 8, 2, 14, 2, 2, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_487904559 {n : ℕ} (hlo : 487904559 ≤ n) (hhi : n ≤ 488169481) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 488169481 [6, 8, 4, 22, 24, 18, 0, 42, 0, 10, 6, 18, 6, 16, 24, 4, 44, 38, 38, 0, 4, 20, 12, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_488169482 {n : ℕ} (hlo : 488169482 ≤ n) (hhi : n ≤ 488434534) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 488434534 [10, 10, 4, 20, 10, 0, 2, 22, 8, 22, 36, 0, 0, 26, 4, 6, 14, 16, 0, 2, 8, 4, 4, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_488434535 {n : ℕ} (hlo : 488434535 ≤ n) (hhi : n ≤ 488699570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 488699570 [32, 46, 28, 0, 22, 52, 6, 0, 6, 18, 18, 0, 2, 32, 12, 14, 8, 14, 8, 10, 38, 2, 24, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_488699571 {n : ℕ} (hlo : 488699571 ≤ n) (hhi : n ≤ 488964610) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 488964610 [34, 6, 10, 32, 0, 22, 26, 6, 76, 60, 14, 10, 26, 0, 32, 8, 26, 56, 10, 14, 20, 22, 46, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_488964611 {n : ℕ} (hlo : 488964611 ≤ n) (hhi : n ≤ 489229838) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 489229838 [2, 10, 10, 0, 26, 2, 28, 18, 36, 6, 8, 0, 76, 4, 14, 8, 8, 30, 4, 18, 32, 6, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_489229839 {n : ℕ} (hlo : 489229839 ≤ n) (hhi : n ≤ 489494987) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 489494987 [4, 4, 30, 8, 42, 10, 6, 38, 10, 56, 18, 12, 54, 78, 14, 38, 44, 44, 8, 4, 60, 12, 20, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_489494988 {n : ℕ} (hlo : 489494988 ≤ n) (hhi : n ≤ 489760282) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 489760282 [6, 2, 6, 32, 40, 12, 44, 0, 22, 6, 24, 20, 0, 30, 10, 42, 16, 72, 2, 34, 30, 6, 32, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_489760283 {n : ℕ} (hlo : 489760283 ≤ n) (hhi : n ≤ 490025708) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 490025708 [26, 4, 0, 40, 32, 6, 6, 54, 0, 2, 4, 38, 10, 46, 2, 0, 46, 12, 16, 2, 6, 6, 4, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_490025709 {n : ℕ} (hlo : 490025709 ≤ n) (hhi : n ≤ 490291207) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 490291207 [0, 14, 6, 14, 4, 2, 0, 6, 4, 8, 4, 38, 48, 2, 102, 14, 34, 0, 4, 68, 2, 2, 10, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_490291208 {n : ℕ} (hlo : 490291208 ≤ n) (hhi : n ≤ 490556779) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 490556779 [2, 4, 0, 20, 4, 6, 24, 30, 14, 6, 40, 2, 4, 28, 32, 66, 8, 2, 8, 34, 2, 8, 36, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_490556780 {n : ℕ} (hlo : 490556780 ≤ n) (hhi : n ≤ 490822309) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 490822309 [16, 2, 22, 46, 10, 12, 42, 48, 30, 54, 0, 8, 4, 4, 32, 26, 12, 46, 26, 6, 22, 34, 64, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_490822310 {n : ℕ} (hlo : 490822310 ≤ n) (hhi : n ≤ 491088031) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 491088031 [16, 16, 50, 6, 16, 18, 48, 16, 6, 8, 42, 0, 4, 34, 8, 6, 14, 16, 6, 8, 8, 4, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_491088032 {n : ℕ} (hlo : 491088032 ≤ n) (hhi : n ≤ 491353840) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 491353840 [4, 8, 12, 2, 4, 14, 12, 34, 0, 0, 12, 24, 18, 8, 4, 26, 32, 0, 28, 26, 36, 16, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_491353841 {n : ℕ} (hlo : 491353841 ≤ n) (hhi : n ≤ 491619706) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 491619706 [34, 14, 18, 10, 26, 8, 12, 30, 58, 30, 0, 14, 10, 2, 20, 10, 2, 2, 14, 0, 34, 12, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_491619707 {n : ℕ} (hlo : 491619707 ≤ n) (hhi : n ≤ 491885606) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 491885606 [14, 16, 0, 16, 22, 14, 24, 6, 32, 0, 66, 22, 0, 0, 74, 10, 26, 20, 6, 20, 2, 2, 46, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_491885607 {n : ℕ} (hlo : 491885607 ≤ n) (hhi : n ≤ 492151573) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 492151573 [30, 10, 2, 18, 2, 4, 18, 42, 20, 16, 14, 12, 16, 12, 28, 24, 2, 58, 8, 20, 12, 20, 0, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_492151574 {n : ℕ} (hlo : 492151574 ≤ n) (hhi : n ≤ 492417616) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 492417616 [20, 12, 14, 6, 16, 22, 6, 24, 4, 12, 48, 0, 12, 62, 14, 36, 16, 8, 32, 0, 40, 20, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_492417617 {n : ℕ} (hlo : 492417617 ≤ n) (hhi : n ≤ 492683752) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 492683752 [16, 50, 0, 4, 10, 50, 8, 40, 50, 0, 6, 10, 0, 0, 26, 4, 12, 16, 0, 62, 10, 2, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_492683753 {n : ℕ} (hlo : 492683753 ≤ n) (hhi : n ≤ 492949903) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 492949903 [26, 36, 2, 76, 18, 10, 36, 22, 0, 56, 10, 44, 6, 10, 26, 40, 6, 8, 20, 8, 16, 32, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_492949904 {n : ℕ} (hlo : 492949904 ≤ n) (hhi : n ≤ 493216180) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 493216180 [20, 0, 22, 16, 4, 34, 18, 12, 0, 28, 20, 0, 36, 4, 32, 22, 14, 12, 10, 2, 2, 32, 10, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_493216181 {n : ℕ} (hlo : 493216181 ≤ n) (hhi : n ≤ 493316090) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 493316090 [8, 30, 2, 0, 4, 8, 20, 6, 0] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h484467035 : n ≤ 484730944
  · exact covered_484467035 (by omega) h484467035
  by_cases h484730945 : n ≤ 484994986
  · exact covered_484730945 (by omega) h484730945
  by_cases h484994987 : n ≤ 485259098
  · exact covered_484994987 (by omega) h484994987
  by_cases h485259099 : n ≤ 485523316
  · exact covered_485259099 (by omega) h485259099
  by_cases h485523317 : n ≤ 485787631
  · exact covered_485523317 (by omega) h485523317
  by_cases h485787632 : n ≤ 486052018
  · exact covered_485787632 (by omega) h485787632
  by_cases h486052019 : n ≤ 486316441
  · exact covered_486052019 (by omega) h486052019
  by_cases h486316442 : n ≤ 486580939
  · exact covered_486316442 (by omega) h486316442
  by_cases h486580940 : n ≤ 486845546
  · exact covered_486580940 (by omega) h486580940
  by_cases h486845547 : n ≤ 487110202
  · exact covered_486845547 (by omega) h486845547
  by_cases h487110203 : n ≤ 487374875
  · exact covered_487110203 (by omega) h487110203
  by_cases h487374876 : n ≤ 487639703
  · exact covered_487374876 (by omega) h487374876
  by_cases h487639704 : n ≤ 487904558
  · exact covered_487639704 (by omega) h487639704
  by_cases h487904559 : n ≤ 488169481
  · exact covered_487904559 (by omega) h487904559
  by_cases h488169482 : n ≤ 488434534
  · exact covered_488169482 (by omega) h488169482
  by_cases h488434535 : n ≤ 488699570
  · exact covered_488434535 (by omega) h488434535
  by_cases h488699571 : n ≤ 488964610
  · exact covered_488699571 (by omega) h488699571
  by_cases h488964611 : n ≤ 489229838
  · exact covered_488964611 (by omega) h488964611
  by_cases h489229839 : n ≤ 489494987
  · exact covered_489229839 (by omega) h489229839
  by_cases h489494988 : n ≤ 489760282
  · exact covered_489494988 (by omega) h489494988
  by_cases h489760283 : n ≤ 490025708
  · exact covered_489760283 (by omega) h489760283
  by_cases h490025709 : n ≤ 490291207
  · exact covered_490025709 (by omega) h490025709
  by_cases h490291208 : n ≤ 490556779
  · exact covered_490291208 (by omega) h490291208
  by_cases h490556780 : n ≤ 490822309
  · exact covered_490556780 (by omega) h490556780
  by_cases h490822310 : n ≤ 491088031
  · exact covered_490822310 (by omega) h490822310
  by_cases h491088032 : n ≤ 491353840
  · exact covered_491088032 (by omega) h491088032
  by_cases h491353841 : n ≤ 491619706
  · exact covered_491353841 (by omega) h491353841
  by_cases h491619707 : n ≤ 491885606
  · exact covered_491619707 (by omega) h491619707
  by_cases h491885607 : n ≤ 492151573
  · exact covered_491885607 (by omega) h491885607
  by_cases h492151574 : n ≤ 492417616
  · exact covered_492151574 (by omega) h492151574
  by_cases h492417617 : n ≤ 492683752
  · exact covered_492417617 (by omega) h492417617
  by_cases h492683753 : n ≤ 492949903
  · exact covered_492683753 (by omega) h492683753
  by_cases h492949904 : n ≤ 493216180
  · exact covered_492949904 (by omega) h492949904
  exact covered_493216181 (by omega) hhi
