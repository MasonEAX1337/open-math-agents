import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1

/-!
# Prime windows from 666,418,718 through 676,791,609
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_666418718 {n : ℕ} (hlo : 666418718 ≤ n) (hhi : n ≤ 666728365) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 666728365 [26, 42, 16, 28, 32, 30, 6, 0, 46, 0, 8, 8, 2, 6, 2, 2, 20, 20, 4, 26, 4, 22, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_666728366 {n : ℕ} (hlo : 666728366 ≤ n) (hhi : n ≤ 667038023) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 667038023 [20, 66, 10, 12, 4, 68, 0, 34, 6, 24, 2, 24, 8, 16, 18, 44, 10, 0, 80, 4, 0, 10, 20, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_667038024 {n : ℕ} (hlo : 667038024 ≤ n) (hhi : n ≤ 667347835) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 667347835 [28, 30, 2, 20, 0, 0, 72, 0, 24, 6, 22, 4, 0, 4, 8, 0, 38, 16, 2, 8, 10, 16, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_667347836 {n : ℕ} (hlo : 667347836 ≤ n) (hhi : n ≤ 667657724) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 667657724 [4, 4, 14, 26, 10, 42, 6, 20, 0, 6, 24, 6, 14, 14, 8, 2, 32, 22, 30, 4, 6, 8, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_667657725 {n : ℕ} (hlo : 667657725 ≤ n) (hhi : n ≤ 667967569) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 667967569 [30, 16, 10, 4, 120, 12, 2, 84, 36, 18, 10, 20, 20, 8, 4, 2, 12, 32, 20, 6, 32, 10, 12, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_667967570 {n : ℕ} (hlo : 667967570 ≤ n) (hhi : n ≤ 668277565) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 668277565 [8, 4, 40, 0, 14, 10, 48, 24, 18, 18, 38, 0, 4, 0, 10, 36, 2, 2, 56, 28, 10, 10, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_668277566 {n : ℕ} (hlo : 668277566 ≤ n) (hhi : n ≤ 668587667) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 668587667 [22, 20, 6, 0, 24, 34, 2, 6, 4, 14, 6, 36, 56, 4, 26, 6, 20, 10, 0, 0, 8, 18, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_668587668 {n : ℕ} (hlo : 668587668 ≤ n) (hhi : n ≤ 668897792) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 668897792 [18, 38, 4, 20, 4, 0, 20, 76, 2, 10, 6, 26, 32, 22, 20, 6, 16, 2, 24, 6, 14, 10, 28, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_668897793 {n : ℕ} (hlo : 668897793 ≤ n) (hhi : n ≤ 669208006) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 669208006 [54, 4, 14, 24, 0, 2, 12, 6, 4, 2, 16, 22, 0, 14, 10, 0, 28, 8, 78, 30, 26, 4, 4, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_669208007 {n : ℕ} (hlo : 669208007 ≤ n) (hhi : n ≤ 669518311) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 669518311 [26, 6, 20, 20, 6, 0, 10, 14, 12, 34, 18, 16, 24, 28, 0, 86, 2, 8, 4, 4, 4, 4, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_669518312 {n : ℕ} (hlo : 669518312 ≤ n) (hhi : n ≤ 669828637) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 669828637 [40, 32, 6, 34, 32, 34, 6, 12, 26, 10, 8, 2, 14, 30, 10, 12, 2, 28, 20, 50, 4, 10, 22, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_669828638 {n : ℕ} (hlo : 669828638 ≤ n) (hhi : n ≤ 670139072) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 670139072 [64, 10, 2, 18, 6, 2, 4, 2, 42, 0, 18, 0, 26, 2, 22, 0, 32, 14, 14, 18, 2, 36, 44, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_670139073 {n : ℕ} (hlo : 670139073 ≤ n) (hhi : n ≤ 670449476) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 670449476 [16, 4, 4, 0, 84, 36, 24, 24, 8, 30, 28, 58, 6, 28, 6, 64, 24, 4, 2, 62, 6, 8, 4, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_670449477 {n : ℕ} (hlo : 670449477 ≤ n) (hhi : n ≤ 670760005) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 670760005 [12, 2, 24, 10, 48, 14, 36, 28, 36, 2, 34, 52, 8, 20, 14, 20, 26, 0, 14, 12, 22, 20, 16, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_670760006 {n : ℕ} (hlo : 670760006 ≤ n) (hhi : n ≤ 671070662) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 671070662 [8, 4, 6, 78, 10, 30, 6, 2, 10, 14, 10, 22, 18, 2, 4, 20, 8, 12, 2, 0, 14, 48, 28, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_671070663 {n : ℕ} (hlo : 671070663 ≤ n) (hhi : n ≤ 671381281) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 671381281 [48, 4, 14, 8, 16, 18, 50, 22, 38, 42, 22, 8, 10, 12, 46, 12, 28, 20, 12, 22, 0, 44, 60, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_671381282 {n : ℕ} (hlo : 671381282 ≤ n) (hhi : n ≤ 671692048) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 671692048 [4, 32, 64, 74, 4, 48, 26, 6, 10, 8, 4, 8, 2, 16, 24, 2, 22, 38, 6, 4, 18, 10, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_671692049 {n : ℕ} (hlo : 671692049 ≤ n) (hhi : n ≤ 672002896) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 672002896 [38, 4, 24, 46, 2, 28, 12, 18, 0, 60, 0, 4, 2, 8, 14, 0, 28, 0, 4, 58, 40, 14, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_672002897 {n : ℕ} (hlo : 672002897 ≤ n) (hhi : n ≤ 672313816) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 672313816 [14, 64, 34, 24, 0, 20, 16, 12, 2, 16, 0, 26, 8, 20, 8, 14, 16, 14, 24, 10, 0, 4, 64, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_672313817 {n : ℕ} (hlo : 672313817 ≤ n) (hhi : n ≤ 672624851) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 672624851 [16, 10, 4, 42, 6, 24, 0, 28, 6, 8, 12, 14, 14, 6, 22, 8, 0, 8, 34, 2, 36, 8, 18, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_672624852 {n : ℕ} (hlo : 672624852 ≤ n) (hhi : n ≤ 672936019) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 672936019 [24, 4, 4, 40, 0, 0, 8, 4, 0, 0, 8, 8, 2, 6, 2, 20, 28, 18, 4, 8, 6, 10, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_672936020 {n : ℕ} (hlo : 672936020 ≤ n) (hhi : n ≤ 673247179) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 673247179 [10, 38, 42, 24, 6, 24, 6, 6, 22, 2, 4, 20, 20, 10, 6, 4, 6, 14, 10, 44, 12, 8, 24, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_673247180 {n : ℕ} (hlo : 673247180 ≤ n) (hhi : n ≤ 673558511) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 673558511 [8, 0, 8, 0, 0, 32, 0, 6, 0, 10, 14, 2, 36, 2, 2, 2, 4, 14, 0, 4, 24, 2, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_673558512 {n : ℕ} (hlo : 673558512 ≤ n) (hhi : n ≤ 673869814) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 673869814 [12, 2, 0, 12, 0, 0, 18, 16, 36, 20, 16, 2, 2, 8, 10, 26, 36, 20, 4, 20, 6, 28, 80, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_673869815 {n : ℕ} (hlo : 673869815 ≤ n) (hhi : n ≤ 674181184) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 674181184 [20, 6, 44, 2, 40, 26, 6, 24, 10, 8, 12, 0, 14, 32, 28, 20, 0, 4, 0, 2, 0, 26, 54, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_674181185 {n : ℕ} (hlo : 674181185 ≤ n) (hhi : n ≤ 674492630) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 674492630 [38, 0, 26, 24, 16, 0, 14, 4, 24, 6, 2, 0, 44, 14, 20, 0, 2, 4, 24, 26, 6, 32, 24, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_674492631 {n : ℕ} (hlo : 674492631 ≤ n) (hhi : n ≤ 674804153) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 674804153 [10, 4, 0, 16, 4, 18, 26, 28, 2, 22, 6, 56, 50, 6, 2, 26, 44, 2, 2, 10, 4, 2, 0, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_674804154 {n : ℕ} (hlo : 674804154 ≤ n) (hhi : n ≤ 675115720) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 675115720 [48, 8, 6, 20, 2, 10, 18, 2, 16, 0, 20, 24, 50, 2, 0, 16, 38, 24, 32, 32, 0, 46, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_675115721 {n : ℕ} (hlo : 675115721 ≤ n) (hhi : n ≤ 675427291) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 675427291 [10, 2, 66, 28, 72, 36, 30, 0, 30, 28, 2, 0, 6, 40, 42, 22, 18, 4, 18, 8, 10, 36, 14, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_675427292 {n : ℕ} (hlo : 675427292 ≤ n) (hhi : n ≤ 675739051) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 675739051 [10, 22, 4, 14, 14, 16, 18, 6, 2, 0, 10, 20, 26, 62, 6, 14, 28, 2, 0, 10, 20, 0, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_675739052 {n : ℕ} (hlo : 675739052 ≤ n) (hhi : n ≤ 676050847) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 676050847 [4, 22, 2, 6, 24, 22, 6, 8, 30, 18, 6, 4, 14, 16, 2, 14, 0, 10, 66, 10, 10, 76, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_676050848 {n : ℕ} (hlo : 676050848 ≤ n) (hhi : n ≤ 676362733) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 676362733 [4, 10, 2, 4, 8, 30, 76, 30, 6, 8, 4, 2, 36, 26, 2, 2, 2, 8, 34, 8, 10, 4, 26, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_676362734 {n : ℕ} (hlo : 676362734 ≤ n) (hhi : n ≤ 676674610) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 676674610 [10, 14, 58, 18, 4, 6, 18, 2, 10, 0, 50, 12, 0, 16, 26, 72, 14, 16, 38, 6, 12, 32, 6, 76] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_676674611 {n : ℕ} (hlo : 676674611 ≤ n) (hhi : n ≤ 676791609) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 676791609 [8, 0, 40, 4, 40, 2, 4, 26, 16] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro n hlo hhi
  by_cases h666418718 : n ≤ 666728365
  · exact covered_666418718 (by omega) h666418718
  by_cases h666728366 : n ≤ 667038023
  · exact covered_666728366 (by omega) h666728366
  by_cases h667038024 : n ≤ 667347835
  · exact covered_667038024 (by omega) h667038024
  by_cases h667347836 : n ≤ 667657724
  · exact covered_667347836 (by omega) h667347836
  by_cases h667657725 : n ≤ 667967569
  · exact covered_667657725 (by omega) h667657725
  by_cases h667967570 : n ≤ 668277565
  · exact covered_667967570 (by omega) h667967570
  by_cases h668277566 : n ≤ 668587667
  · exact covered_668277566 (by omega) h668277566
  by_cases h668587668 : n ≤ 668897792
  · exact covered_668587668 (by omega) h668587668
  by_cases h668897793 : n ≤ 669208006
  · exact covered_668897793 (by omega) h668897793
  by_cases h669208007 : n ≤ 669518311
  · exact covered_669208007 (by omega) h669208007
  by_cases h669518312 : n ≤ 669828637
  · exact covered_669518312 (by omega) h669518312
  by_cases h669828638 : n ≤ 670139072
  · exact covered_669828638 (by omega) h669828638
  by_cases h670139073 : n ≤ 670449476
  · exact covered_670139073 (by omega) h670139073
  by_cases h670449477 : n ≤ 670760005
  · exact covered_670449477 (by omega) h670449477
  by_cases h670760006 : n ≤ 671070662
  · exact covered_670760006 (by omega) h670760006
  by_cases h671070663 : n ≤ 671381281
  · exact covered_671070663 (by omega) h671070663
  by_cases h671381282 : n ≤ 671692048
  · exact covered_671381282 (by omega) h671381282
  by_cases h671692049 : n ≤ 672002896
  · exact covered_671692049 (by omega) h671692049
  by_cases h672002897 : n ≤ 672313816
  · exact covered_672002897 (by omega) h672002897
  by_cases h672313817 : n ≤ 672624851
  · exact covered_672313817 (by omega) h672313817
  by_cases h672624852 : n ≤ 672936019
  · exact covered_672624852 (by omega) h672624852
  by_cases h672936020 : n ≤ 673247179
  · exact covered_672936020 (by omega) h672936020
  by_cases h673247180 : n ≤ 673558511
  · exact covered_673247180 (by omega) h673247180
  by_cases h673558512 : n ≤ 673869814
  · exact covered_673558512 (by omega) h673558512
  by_cases h673869815 : n ≤ 674181184
  · exact covered_673869815 (by omega) h673869815
  by_cases h674181185 : n ≤ 674492630
  · exact covered_674181185 (by omega) h674181185
  by_cases h674492631 : n ≤ 674804153
  · exact covered_674492631 (by omega) h674492631
  by_cases h674804154 : n ≤ 675115720
  · exact covered_674804154 (by omega) h674804154
  by_cases h675115721 : n ≤ 675427291
  · exact covered_675115721 (by omega) h675115721
  by_cases h675427292 : n ≤ 675739051
  · exact covered_675427292 (by omega) h675427292
  by_cases h675739052 : n ≤ 676050847
  · exact covered_675739052 (by omega) h675739052
  by_cases h676050848 : n ≤ 676362733
  · exact covered_676050848 (by omega) h676050848
  by_cases h676362734 : n ≤ 676674610
  · exact covered_676362734 (by omega) h676362734
  exact covered_676674611 (by omega) hhi
