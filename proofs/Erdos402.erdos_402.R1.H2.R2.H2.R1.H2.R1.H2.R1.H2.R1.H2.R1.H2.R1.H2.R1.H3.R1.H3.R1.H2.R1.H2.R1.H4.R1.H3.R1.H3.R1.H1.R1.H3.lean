import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-!
# Prime windows from 877,336,740 through 889,248,135
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_877336740 {n : ℕ} (hlo : 877336740 ≤ n) (hhi : n ≤ 877691955) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 877691955 [10, 14, 0, 58, 6, 12, 14, 6, 36, 8, 4, 50, 102, 20, 8, 10, 22, 26, 66, 8, 4, 16, 16, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_877691956 {n : ℕ} (hlo : 877691956 ≤ n) (hhi : n ≤ 878047313) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 878047313 [44, 16, 24, 0, 2, 28, 18, 56, 2, 6, 4, 6, 10, 8, 26, 6, 16, 6, 16, 8, 42, 22, 32, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_878047314 {n : ℕ} (hlo : 878047314 ≤ n) (hhi : n ≤ 878402696) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 878402696 [46, 18, 8, 30, 10, 66, 0, 26, 14, 0, 8, 26, 10, 38, 26, 14, 58, 28, 4, 26, 6, 16, 14, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_878402697 {n : ℕ} (hlo : 878402697 ≤ n) (hhi : n ≤ 878758211) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 878758211 [6, 40, 26, 0, 4, 26, 28, 12, 4, 14, 8, 24, 28, 2, 6, 4, 10, 2, 46, 6, 22, 22, 44, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_878758212 {n : ℕ} (hlo : 878758212 ≤ n) (hhi : n ≤ 879113762) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 879113762 [10, 42, 2, 4, 8, 4, 0, 2, 44, 66, 38, 20, 2, 2, 28, 18, 0, 10, 40, 58, 22, 16, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_879113763 {n : ℕ} (hlo : 879113763 ≤ n) (hhi : n ≤ 879469413) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 879469413 [4, 14, 0, 4, 0, 6, 6, 18, 2, 2, 2, 8, 2, 8, 130, 14, 16, 8, 64, 4, 48, 10, 4, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_879469414 {n : ℕ} (hlo : 879469414 ≤ n) (hhi : n ≤ 879825203) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 879825203 [20, 22, 12, 0, 2, 0, 12, 12, 6, 8, 8, 14, 4, 12, 4, 30, 10, 12, 14, 10, 18, 4, 22, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_879825204 {n : ℕ} (hlo : 879825204 ≤ n) (hhi : n ≤ 880180970) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 880180970 [16, 18, 14, 4, 32, 6, 18, 4, 8, 8, 32, 2, 20, 8, 46, 24, 0, 22, 128, 12, 4, 16, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_880180971 {n : ℕ} (hlo : 880180971 ≤ n) (hhi : n ≤ 880536797) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 880536797 [12, 6, 46, 14, 6, 30, 4, 0, 32, 26, 10, 60, 2, 16, 0, 22, 16, 10, 38, 10, 58, 24, 4, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_880536798 {n : ℕ} (hlo : 880536798 ≤ n) (hhi : n ≤ 880892700) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 880892700 [16, 6, 36, 14, 16, 50, 12, 0, 8, 66, 14, 20, 16, 14, 18, 14, 10, 52, 18, 8, 30, 20, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_880892701 {n : ℕ} (hlo : 880892701 ≤ n) (hhi : n ≤ 881248745) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 881248745 [18, 2, 4, 2, 0, 4, 6, 2, 30, 2, 26, 8, 50, 82, 6, 14, 16, 6, 10, 10, 8, 10, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_881248746 {n : ℕ} (hlo : 881248746 ≤ n) (hhi : n ≤ 881604882) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 881604882 [10, 2, 6, 18, 28, 6, 20, 4, 2, 2, 10, 18, 2, 16, 24, 76, 14, 0, 2, 4, 4, 12, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_881604883 {n : ℕ} (hlo : 881604883 ≤ n) (hhi : n ≤ 881961029) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 881961029 [6, 0, 14, 16, 14, 16, 24, 26, 2, 24, 2, 14, 16, 54, 34, 0, 36, 20, 28, 16, 0, 26, 0, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_881961030 {n : ℕ} (hlo : 881961030 ≤ n) (hhi : n ≤ 882317264) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 882317264 [22, 6, 0, 18, 20, 6, 6, 18, 24, 2, 34, 2, 0, 32, 14, 10, 34, 46, 2, 6, 46, 28, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_882317265 {n : ℕ} (hlo : 882317265 ≤ n) (hhi : n ≤ 882673481) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 882673481 [76, 8, 18, 42, 12, 6, 6, 6, 32, 0, 22, 6, 28, 26, 36, 10, 14, 24, 64, 28, 32, 0, 16, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_882673482 {n : ℕ} (hlo : 882673482 ≤ n) (hhi : n ≤ 883029765) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 883029765 [10, 92, 12, 4, 32, 30, 18, 48, 38, 30, 4, 18, 38, 16, 12, 14, 10, 42, 10, 26, 12, 20, 6, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_883029766 {n : ℕ} (hlo : 883029766 ≤ n) (hhi : n ≤ 883386153) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 883386153 [14, 4, 6, 0, 2, 16, 74, 12, 80, 12, 14, 14, 8, 4, 20, 86, 44, 4, 10, 4, 10, 10, 36, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_883386154 {n : ℕ} (hlo : 883386154 ≤ n) (hhi : n ≤ 883742688) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 883742688 [8, 4, 20, 58, 14, 4, 42, 8, 2, 0, 14, 32, 8, 8, 4, 6, 6, 14, 12, 20, 12, 22, 20, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_883742689 {n : ℕ} (hlo : 883742689 ≤ n) (hhi : n ≤ 884099307) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 884099307 [24, 44, 0, 0, 12, 6, 0, 0, 14, 0, 2, 32, 16, 6, 2, 2, 4, 18, 16, 40, 26, 40, 6, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_884099308 {n : ℕ} (hlo : 884099308 ≤ n) (hhi : n ≤ 884455965) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 884455965 [12, 18, 18, 6, 44, 4, 6, 38, 0, 28, 6, 50, 16, 2, 14, 6, 0, 10, 4, 40, 70, 2, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_884455966 {n : ℕ} (hlo : 884455966 ≤ n) (hhi : n ≤ 884812674) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 884812674 [12, 8, 6, 10, 20, 18, 40, 20, 48, 2, 26, 8, 26, 8, 8, 4, 10, 4, 26, 10, 16, 64, 22, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_884812675 {n : ℕ} (hlo : 884812675 ≤ n) (hhi : n ≤ 885169496) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 885169496 [12, 8, 16, 14, 10, 6, 2, 30, 24, 16, 0, 20, 4, 6, 10, 54, 12, 22, 4, 16, 22, 2, 22, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_885169497 {n : ℕ} (hlo : 885169497 ≤ n) (hhi : n ≤ 885526250) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 885526250 [40, 18, 12, 14, 112, 0, 0, 2, 48, 74, 32, 34, 8, 20, 0, 4, 28, 22, 26, 64, 40, 6, 20, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_885526251 {n : ℕ} (hlo : 885526251 ≤ n) (hhi : n ≤ 885883203) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 885883203 [4, 6, 14, 10, 18, 0, 12, 8, 0, 10, 2, 8, 56, 6, 34, 18, 42, 4, 16, 28, 28, 40, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_885883204 {n : ℕ} (hlo : 885883204 ≤ n) (hhi : n ≤ 886240260) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 886240260 [0, 20, 16, 6, 0, 12, 32, 16, 4, 18, 2, 44, 10, 6, 16, 12, 22, 0, 20, 10, 30, 10, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_886240261 {n : ℕ} (hlo : 886240261 ≤ n) (hhi : n ≤ 886597347) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 886597347 [2, 0, 16, 36, 2, 18, 18, 16, 40, 6, 4, 14, 14, 74, 0, 4, 50, 4, 10, 0, 52, 2, 16, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_886597348 {n : ℕ} (hlo : 886597348 ≤ n) (hhi : n ≤ 886954541) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 886954541 [2, 0, 16, 38, 18, 10, 8, 6, 2, 32, 8, 18, 44, 8, 4, 26, 26, 28, 16, 6, 4, 10, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_886954542 {n : ℕ} (hlo : 886954542 ≤ n) (hhi : n ≤ 887311776) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 887311776 [0, 4, 18, 32, 4, 18, 12, 42, 14, 20, 26, 2, 28, 18, 32, 22, 4, 8, 22, 12, 22, 10, 2, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_887311777 {n : ℕ} (hlo : 887311777 ≤ n) (hhi : n ≤ 887669148) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 887669148 [0, 6, 6, 0, 24, 18, 50, 6, 8, 0, 8, 58, 6, 4, 14, 8, 4, 14, 4, 10, 12, 2, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_887669149 {n : ℕ} (hlo : 887669149 ≤ n) (hhi : n ≤ 888026550) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 888026550 [24, 12, 6, 26, 10, 62, 30, 12, 2, 32, 0, 22, 2, 6, 10, 6, 12, 8, 0, 14, 34, 10, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_888026551 {n : ℕ} (hlo : 888026551 ≤ n) (hhi : n ≤ 888384008) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 888384008 [2, 4, 12, 18, 6, 72, 0, 8, 24, 56, 4, 72, 14, 4, 8, 12, 10, 4, 6, 8, 4, 22, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_888384009 {n : ℕ} (hlo : 888384009 ≤ n) (hhi : n ≤ 888741593) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 888741593 [16, 2, 6, 28, 14, 4, 24, 8, 8, 2, 20, 0, 4, 0, 4, 12, 24, 34, 8, 24, 10, 2, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_888741594 {n : ℕ} (hlo : 888741594 ≤ n) (hhi : n ≤ 889099104) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 889099104 [6, 42, 6, 54, 46, 12, 56, 24, 8, 6, 20, 28, 30, 2, 8, 26, 40, 18, 14, 40, 4, 64, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_889099105 {n : ℕ} (hlo : 889099105 ≤ n) (hhi : n ≤ 889248135) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 889248135 [6, 14, 0, 18, 52, 2, 18, 10, 10, 14] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro n hlo hhi
  by_cases h877336740 : n ≤ 877691955
  · exact covered_877336740 (by omega) h877336740
  by_cases h877691956 : n ≤ 878047313
  · exact covered_877691956 (by omega) h877691956
  by_cases h878047314 : n ≤ 878402696
  · exact covered_878047314 (by omega) h878047314
  by_cases h878402697 : n ≤ 878758211
  · exact covered_878402697 (by omega) h878402697
  by_cases h878758212 : n ≤ 879113762
  · exact covered_878758212 (by omega) h878758212
  by_cases h879113763 : n ≤ 879469413
  · exact covered_879113763 (by omega) h879113763
  by_cases h879469414 : n ≤ 879825203
  · exact covered_879469414 (by omega) h879469414
  by_cases h879825204 : n ≤ 880180970
  · exact covered_879825204 (by omega) h879825204
  by_cases h880180971 : n ≤ 880536797
  · exact covered_880180971 (by omega) h880180971
  by_cases h880536798 : n ≤ 880892700
  · exact covered_880536798 (by omega) h880536798
  by_cases h880892701 : n ≤ 881248745
  · exact covered_880892701 (by omega) h880892701
  by_cases h881248746 : n ≤ 881604882
  · exact covered_881248746 (by omega) h881248746
  by_cases h881604883 : n ≤ 881961029
  · exact covered_881604883 (by omega) h881604883
  by_cases h881961030 : n ≤ 882317264
  · exact covered_881961030 (by omega) h881961030
  by_cases h882317265 : n ≤ 882673481
  · exact covered_882317265 (by omega) h882317265
  by_cases h882673482 : n ≤ 883029765
  · exact covered_882673482 (by omega) h882673482
  by_cases h883029766 : n ≤ 883386153
  · exact covered_883029766 (by omega) h883029766
  by_cases h883386154 : n ≤ 883742688
  · exact covered_883386154 (by omega) h883386154
  by_cases h883742689 : n ≤ 884099307
  · exact covered_883742689 (by omega) h883742689
  by_cases h884099308 : n ≤ 884455965
  · exact covered_884099308 (by omega) h884099308
  by_cases h884455966 : n ≤ 884812674
  · exact covered_884455966 (by omega) h884455966
  by_cases h884812675 : n ≤ 885169496
  · exact covered_884812675 (by omega) h884812675
  by_cases h885169497 : n ≤ 885526250
  · exact covered_885169497 (by omega) h885169497
  by_cases h885526251 : n ≤ 885883203
  · exact covered_885526251 (by omega) h885526251
  by_cases h885883204 : n ≤ 886240260
  · exact covered_885883204 (by omega) h885883204
  by_cases h886240261 : n ≤ 886597347
  · exact covered_886240261 (by omega) h886240261
  by_cases h886597348 : n ≤ 886954541
  · exact covered_886597348 (by omega) h886597348
  by_cases h886954542 : n ≤ 887311776
  · exact covered_886954542 (by omega) h886954542
  by_cases h887311777 : n ≤ 887669148
  · exact covered_887311777 (by omega) h887311777
  by_cases h887669149 : n ≤ 888026550
  · exact covered_887669149 (by omega) h887669149
  by_cases h888026551 : n ≤ 888384008
  · exact covered_888026551 (by omega) h888026551
  by_cases h888384009 : n ≤ 888741593
  · exact covered_888384009 (by omega) h888384009
  by_cases h888741594 : n ≤ 889099104
  · exact covered_888741594 (by omega) h888741594
  exact covered_889099105 (by omega) hhi
