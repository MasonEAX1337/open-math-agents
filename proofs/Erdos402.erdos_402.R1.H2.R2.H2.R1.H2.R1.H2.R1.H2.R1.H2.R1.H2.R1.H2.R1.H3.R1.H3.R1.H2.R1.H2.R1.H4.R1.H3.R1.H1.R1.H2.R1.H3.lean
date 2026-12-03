import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-!
# Prime windows from 645,901,675 through 656,126,718
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_645901675 {n : ℕ} (hlo : 645901675 ≤ n) (hhi : n ≤ 646206527) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 646206527 [42, 6, 6, 36, 20, 14, 54, 2, 4, 6, 22, 8, 6, 12, 8, 24, 10, 4, 14, 10, 0, 40, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_646206528 {n : ℕ} (hlo : 646206528 ≤ n) (hhi : n ≤ 646511477) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 646511477 [4, 6, 8, 36, 12, 0, 8, 10, 12, 38, 14, 14, 2, 16, 4, 16, 28, 48, 16, 2, 0, 6, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_646511478 {n : ℕ} (hlo : 646511478 ≤ n) (hhi : n ≤ 646816490) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 646816490 [36, 16, 0, 8, 28, 2, 28, 2, 38, 2, 0, 4, 0, 18, 8, 0, 22, 38, 0, 20, 6, 0, 28, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_646816491 {n : ℕ} (hlo : 646816491 ≤ n) (hhi : n ≤ 647121581) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 647121581 [0, 12, 10, 18, 0, 4, 12, 20, 8, 4, 26, 32, 26, 14, 16, 0, 2, 0, 16, 22, 4, 12, 34, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_647121582 {n : ℕ} (hlo : 647121582 ≤ n) (hhi : n ≤ 647426669) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 647426669 [16, 96, 20, 34, 8, 8, 14, 6, 10, 0, 2, 32, 34, 20, 4, 60, 10, 2, 6, 2, 6, 0, 24, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_647426670 {n : ℕ} (hlo : 647426670 ≤ n) (hhi : n ≤ 647731805) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 647731805 [22, 14, 12, 22, 6, 8, 38, 2, 10, 32, 36, 40, 8, 8, 36, 26, 48, 8, 12, 2, 6, 34, 60, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_647731806 {n : ℕ} (hlo : 647731806 ≤ n) (hhi : n ≤ 648036965) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 648036965 [70, 14, 28, 6, 12, 16, 72, 16, 8, 8, 6, 10, 56, 8, 84, 2, 28, 96, 20, 4, 4, 20, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_648036966 {n : ℕ} (hlo : 648036966 ≤ n) (hhi : n ≤ 648342323) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 648342323 [18, 30, 0, 16, 2, 0, 8, 10, 2, 6, 38, 40, 6, 6, 32, 6, 8, 18, 16, 16, 8, 50, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_648342324 {n : ℕ} (hlo : 648342324 ≤ n) (hhi : n ≤ 648647673) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 648647673 [4, 20, 18, 10, 18, 22, 20, 8, 24, 52, 14, 2, 20, 58, 50, 24, 22, 22, 38, 12, 44, 0, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_648647674 {n : ℕ} (hlo : 648647674 ≤ n) (hhi : n ≤ 648953148) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 648953148 [20, 0, 4, 12, 54, 8, 2, 10, 98, 6, 14, 14, 8, 10, 4, 10, 12, 14, 10, 24, 20, 0, 26, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_648953149 {n : ℕ} (hlo : 648953149 ≤ n) (hhi : n ≤ 649258616) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 649258616 [8, 12, 6, 10, 18, 88, 18, 62, 2, 86, 2, 14, 56, 4, 0, 28, 50, 22, 12, 26, 4, 2, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_649258617 {n : ℕ} (hlo : 649258617 ≤ n) (hhi : n ≤ 649564319) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 649564319 [4, 0, 2, 12, 4, 14, 22, 6, 4, 2, 2, 14, 0, 4, 4, 10, 16, 6, 4, 32, 22, 8, 4, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_649564320 {n : ℕ} (hlo : 649564320 ≤ n) (hhi : n ≤ 649870050) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 649870050 [58, 30, 6, 6, 8, 12, 10, 24, 4, 2, 8, 0, 16, 16, 2, 16, 18, 2, 42, 8, 0, 10, 24, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_649870051 {n : ℕ} (hlo : 649870051 ≤ n) (hhi : n ≤ 650175855) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 650175855 [8, 46, 12, 0, 44, 12, 14, 2, 34, 12, 2, 10, 12, 16, 10, 4, 12, 2, 12, 8, 6, 4, 24, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_650175856 {n : ℕ} (hlo : 650175856 ≤ n) (hhi : n ≤ 650481716) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 650481716 [0, 8, 30, 4, 38, 32, 0, 16, 12, 4, 0, 4, 38, 8, 10, 12, 26, 6, 16, 2, 16, 2, 18, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_650481717 {n : ℕ} (hlo : 650481717 ≤ n) (hhi : n ≤ 650787659) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 650787659 [4, 24, 6, 20, 6, 8, 24, 10, 6, 8, 10, 14, 2, 8, 12, 2, 10, 16, 30, 8, 6, 66, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_650787660 {n : ℕ} (hlo : 650787660 ≤ n) (hhi : n ≤ 651093609) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 651093609 [28, 12, 30, 24, 54, 14, 70, 6, 16, 2, 2, 0, 40, 4, 22, 10, 52, 2, 0, 40, 8, 18, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_651093610 {n : ℕ} (hlo : 651093610 ≤ n) (hhi : n ≤ 651399570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 651399570 [12, 6, 0, 8, 22, 40, 12, 32, 22, 18, 16, 6, 20, 0, 2, 12, 8, 18, 106, 2, 148, 2, 64, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_651399571 {n : ℕ} (hlo : 651399571 ≤ n) (hhi : n ≤ 651705666) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 651705666 [8, 10, 24, 2, 12, 20, 12, 8, 32, 58, 50, 0, 2, 6, 44, 18, 32, 34, 22, 0, 22, 24, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_651705667 {n : ℕ} (hlo : 651705667 ≤ n) (hhi : n ≤ 652011921) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 652011921 [6, 18, 38, 12, 16, 4, 26, 8, 24, 4, 12, 2, 8, 22, 10, 0, 4, 4, 2, 16, 6, 24, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_652011922 {n : ℕ} (hlo : 652011922 ≤ n) (hhi : n ≤ 652318257) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 652318257 [30, 6, 12, 2, 18, 20, 14, 8, 2, 12, 4, 6, 10, 4, 16, 4, 20, 4, 0, 26, 12, 10, 6, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_652318258 {n : ℕ} (hlo : 652318258 ≤ n) (hhi : n ≤ 652624619) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 652624619 [2, 24, 6, 10, 2, 0, 14, 58, 12, 8, 44, 2, 2, 0, 16, 22, 8, 12, 10, 16, 38, 26, 4, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_652624620 {n : ℕ} (hlo : 652624620 ≤ n) (hhi : n ≤ 652930985) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 652930985 [6, 28, 12, 0, 12, 20, 22, 24, 40, 36, 8, 4, 48, 16, 30, 8, 18, 26, 16, 22, 28, 18, 2, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_652930986 {n : ℕ} (hlo : 652930986 ≤ n) (hhi : n ≤ 653237366) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 653237366 [42, 16, 18, 8, 30, 12, 10, 12, 56, 16, 26, 56, 20, 22, 4, 2, 100, 22, 24, 22, 22, 18, 12, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_653237367 {n : ℕ} (hlo : 653237367 ≤ n) (hhi : n ≤ 653543934) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 653543934 [10, 12, 12, 2, 24, 18, 10, 18, 8, 22, 0, 38, 38, 18, 10, 2, 36, 4, 2, 16, 0, 46, 26, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_653543935 {n : ℕ} (hlo : 653543935 ≤ n) (hhi : n ≤ 653850486) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 653850486 [0, 8, 36, 36, 6, 18, 44, 2, 76, 0, 52, 14, 8, 10, 34, 16, 28, 20, 18, 10, 38, 18, 8, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_653850487 {n : ℕ} (hlo : 653850487 ≤ n) (hhi : n ≤ 654157118) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 654157118 [36, 36, 44, 12, 46, 2, 38, 44, 0, 10, 12, 4, 18, 10, 38, 4, 0, 32, 12, 14, 22, 22, 32, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_654157119 {n : ℕ} (hlo : 654157119 ≤ n) (hhi : n ≤ 654463883) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 654463883 [18, 10, 72, 0, 20, 24, 30, 20, 2, 10, 12, 50, 20, 26, 4, 0, 2, 36, 4, 20, 12, 8, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_654463884 {n : ℕ} (hlo : 654463884 ≤ n) (hhi : n ≤ 654770718) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 654770718 [6, 12, 0, 22, 50, 30, 24, 22, 20, 32, 26, 0, 22, 0, 4, 0, 2, 6, 10, 2, 24, 32, 62, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_654770719 {n : ℕ} (hlo : 654770719 ≤ n) (hhi : n ≤ 655077636) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 655077636 [14, 10, 14, 16, 6, 0, 28, 14, 24, 2, 2, 10, 8, 42, 36, 16, 4, 10, 8, 6, 2, 40, 30, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_655077637 {n : ℕ} (hlo : 655077637 ≤ n) (hhi : n ≤ 655384634) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 655384634 [44, 6, 18, 6, 6, 0, 32, 6, 22, 12, 8, 10, 2, 14, 34, 26, 12, 26, 12, 10, 22, 2, 26, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_655384635 {n : ℕ} (hlo : 655384635 ≤ n) (hhi : n ≤ 655691604) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 655691604 [16, 68, 58, 2, 40, 42, 4, 18, 26, 2, 4, 2, 24, 8, 0, 52, 22, 4, 22, 74, 22, 16, 38, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_655691605 {n : ℕ} (hlo : 655691605 ≤ n) (hhi : n ≤ 655998752) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 655998752 [12, 2, 4, 2, 10, 38, 14, 8, 2, 36, 20, 14, 20, 4, 8, 12, 38, 10, 46, 18, 8, 18, 18, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_655998753 {n : ℕ} (hlo : 655998753 ≤ n) (hhi : n ≤ 656126718) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 656126718 [22, 6, 26, 22, 36, 60, 20, 16, 6, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases h645901675 : n ≤ 646206527
  · exact covered_645901675 (by omega) h645901675
  by_cases h646206528 : n ≤ 646511477
  · exact covered_646206528 (by omega) h646206528
  by_cases h646511478 : n ≤ 646816490
  · exact covered_646511478 (by omega) h646511478
  by_cases h646816491 : n ≤ 647121581
  · exact covered_646816491 (by omega) h646816491
  by_cases h647121582 : n ≤ 647426669
  · exact covered_647121582 (by omega) h647121582
  by_cases h647426670 : n ≤ 647731805
  · exact covered_647426670 (by omega) h647426670
  by_cases h647731806 : n ≤ 648036965
  · exact covered_647731806 (by omega) h647731806
  by_cases h648036966 : n ≤ 648342323
  · exact covered_648036966 (by omega) h648036966
  by_cases h648342324 : n ≤ 648647673
  · exact covered_648342324 (by omega) h648342324
  by_cases h648647674 : n ≤ 648953148
  · exact covered_648647674 (by omega) h648647674
  by_cases h648953149 : n ≤ 649258616
  · exact covered_648953149 (by omega) h648953149
  by_cases h649258617 : n ≤ 649564319
  · exact covered_649258617 (by omega) h649258617
  by_cases h649564320 : n ≤ 649870050
  · exact covered_649564320 (by omega) h649564320
  by_cases h649870051 : n ≤ 650175855
  · exact covered_649870051 (by omega) h649870051
  by_cases h650175856 : n ≤ 650481716
  · exact covered_650175856 (by omega) h650175856
  by_cases h650481717 : n ≤ 650787659
  · exact covered_650481717 (by omega) h650481717
  by_cases h650787660 : n ≤ 651093609
  · exact covered_650787660 (by omega) h650787660
  by_cases h651093610 : n ≤ 651399570
  · exact covered_651093610 (by omega) h651093610
  by_cases h651399571 : n ≤ 651705666
  · exact covered_651399571 (by omega) h651399571
  by_cases h651705667 : n ≤ 652011921
  · exact covered_651705667 (by omega) h651705667
  by_cases h652011922 : n ≤ 652318257
  · exact covered_652011922 (by omega) h652011922
  by_cases h652318258 : n ≤ 652624619
  · exact covered_652318258 (by omega) h652318258
  by_cases h652624620 : n ≤ 652930985
  · exact covered_652624620 (by omega) h652624620
  by_cases h652930986 : n ≤ 653237366
  · exact covered_652930986 (by omega) h652930986
  by_cases h653237367 : n ≤ 653543934
  · exact covered_653237367 (by omega) h653237367
  by_cases h653543935 : n ≤ 653850486
  · exact covered_653543935 (by omega) h653543935
  by_cases h653850487 : n ≤ 654157118
  · exact covered_653850487 (by omega) h653850487
  by_cases h654157119 : n ≤ 654463883
  · exact covered_654157119 (by omega) h654157119
  by_cases h654463884 : n ≤ 654770718
  · exact covered_654463884 (by omega) h654463884
  by_cases h654770719 : n ≤ 655077636
  · exact covered_654770719 (by omega) h654770719
  by_cases h655077637 : n ≤ 655384634
  · exact covered_655077637 (by omega) h655077637
  by_cases h655384635 : n ≤ 655691604
  · exact covered_655384635 (by omega) h655384635
  by_cases h655691605 : n ≤ 655998752
  · exact covered_655691605 (by omega) h655691605
  exact covered_655998753 (by omega) hhi
