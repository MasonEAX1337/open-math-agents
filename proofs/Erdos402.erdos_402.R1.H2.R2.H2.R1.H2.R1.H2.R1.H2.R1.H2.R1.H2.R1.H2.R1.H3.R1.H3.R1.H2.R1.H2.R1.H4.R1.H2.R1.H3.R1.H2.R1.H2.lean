import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
# Prime windows from 520,355,193 through 529,536,289
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_520355193 {n : ℕ} (hlo : 520355193 ≤ n) (hhi : n ≤ 520628783) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 520628783 [6, 48, 8, 6, 8, 14, 16, 6, 10, 0, 16, 12, 4, 10, 22, 26, 10, 18, 6, 46, 50, 6, 12, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_520628784 {n : ℕ} (hlo : 520628784 ≤ n) (hhi : n ≤ 520902500) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 520902500 [18, 30, 0, 14, 14, 8, 2, 2, 26, 20, 4, 10, 16, 22, 0, 4, 8, 0, 76, 2, 4, 0, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_520902501 {n : ℕ} (hlo : 520902501 ≤ n) (hhi : n ≤ 521176289) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 521176289 [18, 18, 24, 14, 26, 20, 14, 4, 2, 14, 4, 2, 0, 32, 0, 10, 40, 22, 0, 12, 4, 6, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_521176290 {n : ℕ} (hlo : 521176290 ≤ n) (hhi : n ≤ 521450093) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 521450093 [6, 24, 12, 38, 26, 2, 4, 8, 20, 36, 6, 8, 4, 10, 4, 22, 16, 4, 12, 38, 12, 10, 74, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_521450094 {n : ℕ} (hlo : 521450094 ≤ n) (hhi : n ≤ 521723967) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 521723967 [18, 4, 10, 8, 8, 18, 8, 20, 46, 14, 4, 58, 10, 2, 30, 2, 16, 10, 6, 12, 32, 0, 34, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_521723968 {n : ℕ} (hlo : 521723968 ≤ n) (hhi : n ≤ 521997900) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 521997900 [14, 0, 14, 6, 22, 20, 30, 28, 30, 8, 34, 28, 6, 16, 32, 6, 8, 12, 18, 48, 4, 38, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_521997901 {n : ℕ} (hlo : 521997901 ≤ n) (hhi : n ≤ 522271970) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 522271970 [20, 6, 14, 0, 22, 0, 14, 10, 6, 14, 12, 4, 2, 10, 18, 40, 4, 10, 40, 6, 14, 6, 30, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_522271971 {n : ℕ} (hlo : 522271971 ≤ n) (hhi : n ≤ 522546051) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 522546051 [40, 18, 2, 20, 40, 18, 8, 28, 2, 24, 18, 4, 16, 44, 4, 28, 6, 14, 20, 52, 0, 14, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_522546052 {n : ℕ} (hlo : 522546052 ≤ n) (hhi : n ≤ 522820202) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 522820202 [36, 8, 8, 32, 2, 32, 6, 28, 2, 6, 10, 60, 14, 10, 18, 20, 16, 22, 14, 0, 12, 48, 18, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_522820203 {n : ℕ} (hlo : 522820203 ≤ n) (hhi : n ≤ 523094442) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 523094442 [24, 4, 10, 50, 0, 28, 12, 4, 44, 20, 8, 22, 0, 2, 10, 18, 8, 22, 38, 4, 0, 14, 52, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_523094443 {n : ℕ} (hlo : 523094443 ≤ n) (hhi : n ≤ 523368767) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 523368767 [2, 18, 0, 2, 16, 32, 20, 2, 26, 20, 28, 16, 46, 14, 30, 32, 0, 2, 18, 6, 12, 8, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_523368768 {n : ℕ} (hlo : 523368768 ≤ n) (hhi : n ≤ 523643145) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 523643145 [6, 36, 12, 28, 8, 14, 60, 22, 14, 2, 16, 8, 10, 4, 0, 22, 26, 4, 14, 60, 6, 22, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_523643146 {n : ℕ} (hlo : 523643146 ≤ n) (hhi : n ≤ 523917581) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 523917581 [0, 8, 0, 10, 6, 2, 10, 18, 2, 40, 30, 12, 38, 28, 24, 28, 20, 52, 18, 0, 40, 24, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_523917582 {n : ℕ} (hlo : 523917582 ≤ n) (hhi : n ≤ 524192141) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 524192141 [16, 56, 40, 2, 4, 2, 20, 12, 2, 2, 22, 4, 4, 2, 6, 34, 2, 24, 4, 48, 0, 6, 0, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_524192142 {n : ℕ} (hlo : 524192142 ≤ n) (hhi : n ≤ 524466771) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 524466771 [64, 38, 0, 0, 2, 2, 8, 14, 16, 30, 34, 4, 4, 2, 4, 28, 10, 10, 16, 14, 6, 6, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_524466772 {n : ℕ} (hlo : 524466772 ≤ n) (hhi : n ≤ 524741427) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 524741427 [6, 2, 22, 52, 20, 0, 10, 14, 6, 16, 0, 10, 16, 4, 4, 16, 54, 8, 118, 18, 6, 6, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_524741428 {n : ℕ} (hlo : 524741428 ≤ n) (hhi : n ≤ 525016176) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 525016176 [2, 12, 28, 2, 4, 36, 4, 20, 26, 0, 4, 16, 92, 48, 8, 6, 4, 10, 32, 6, 2, 4, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_525016177 {n : ℕ} (hlo : 525016177 ≤ n) (hhi : n ≤ 525290921) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 525290921 [26, 10, 24, 64, 6, 8, 10, 26, 0, 28, 38, 14, 12, 4, 70, 68, 10, 30, 16, 6, 4, 2, 24, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_525290922 {n : ℕ} (hlo : 525290922 ≤ n) (hhi : n ≤ 525565778) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 525565778 [0, 6, 4, 2, 14, 20, 8, 46, 128, 0, 2, 10, 4, 6, 32, 24, 4, 50, 12, 36, 12, 10, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_525565779 {n : ℕ} (hlo : 525565779 ≤ n) (hhi : n ≤ 525840686) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 525840686 [4, 42, 20, 12, 4, 30, 26, 14, 52, 38, 20, 2, 12, 28, 26, 24, 8, 22, 52, 20, 18, 16, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_525840687 {n : ℕ} (hlo : 525840687 ≤ n) (hhi : n ≤ 526115639) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 526115639 [96, 0, 22, 10, 36, 28, 12, 4, 24, 16, 62, 34, 4, 26, 10, 12, 8, 10, 30, 12, 16, 6, 30, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_526115640 {n : ℕ} (hlo : 526115640 ≤ n) (hhi : n ≤ 526390785) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 526390785 [16, 0, 0, 2, 28, 0, 10, 12, 8, 16, 50, 44, 0, 8, 22, 0, 2, 10, 4, 26, 18, 0, 22, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_526390786 {n : ℕ} (hlo : 526390786 ≤ n) (hhi : n ≤ 526665968) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 526665968 [14, 18, 6, 0, 10, 30, 14, 44, 32, 20, 16, 4, 8, 36, 4, 34, 34, 8, 6, 10, 2, 24, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_526665969 {n : ℕ} (hlo : 526665969 ≤ n) (hhi : n ≤ 526941179) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 526941179 [4, 26, 30, 48, 34, 18, 44, 10, 14, 2, 2, 26, 4, 4, 22, 24, 14, 72, 40, 6, 6, 0, 6, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_526941180 {n : ℕ} (hlo : 526941180 ≤ n) (hhi : n ≤ 527216487) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 527216487 [18, 0, 30, 14, 54, 2, 2, 4, 6, 50, 38, 10, 4, 10, 0, 4, 26, 12, 2, 8, 54, 34, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_527216488 {n : ℕ} (hlo : 527216488 ≤ n) (hhi : n ≤ 527491785) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 527491785 [12, 86, 0, 6, 16, 42, 4, 36, 20, 52, 60, 16, 4, 28, 4, 4, 10, 12, 20, 12, 60, 42, 6, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_527491786 {n : ℕ} (hlo : 527491786 ≤ n) (hhi : n ≤ 527767227) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 527767227 [42, 0, 2, 2, 0, 20, 32, 10, 12, 46, 14, 22, 22, 26, 34, 12, 4, 40, 14, 26, 12, 4, 26, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_527767228 {n : ℕ} (hlo : 527767228 ≤ n) (hhi : n ≤ 528042716) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 528042716 [2, 16, 32, 2, 24, 14, 14, 38, 50, 2, 16, 20, 24, 32, 34, 18, 10, 40, 4, 12, 0, 54, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_528042717 {n : ℕ} (hlo : 528042717 ≤ n) (hhi : n ≤ 528318294) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 528318294 [36, 28, 18, 14, 28, 6, 22, 18, 16, 2, 14, 32, 0, 46, 2, 36, 2, 10, 28, 12, 54, 2, 22, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_528318295 {n : ℕ} (hlo : 528318295 ≤ n) (hhi : n ≤ 528593976) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 528593976 [0, 12, 2, 8, 12, 2, 56, 20, 50, 2, 20, 34, 4, 6, 38, 6, 2, 4, 0, 10, 68, 24, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_528593977 {n : ℕ} (hlo : 528593977 ≤ n) (hhi : n ≤ 528869633) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 528869633 [32, 16, 2, 20, 6, 26, 20, 46, 32, 8, 14, 10, 28, 8, 46, 64, 18, 26, 4, 72, 32, 12, 10, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_528869634 {n : ℕ} (hlo : 528869634 ≤ n) (hhi : n ≤ 529145450) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 529145450 [10, 24, 0, 28, 32, 2, 24, 10, 0, 52, 12, 22, 0, 10, 22, 2, 28, 12, 28, 18, 10, 8, 30, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_529145451 {n : ℕ} (hlo : 529145451 ≤ n) (hhi : n ≤ 529421328) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 529421328 [12, 46, 2, 2, 8, 38, 66, 2, 8, 14, 26, 0, 10, 10, 32, 4, 52, 4, 6, 0, 30, 0, 12, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_529421329 {n : ℕ} (hlo : 529421329 ≤ n) (hhi : n ≤ 529536289) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 529536289 [30, 8, 30, 2, 2, 48, 22, 8, 0, 44] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro n hlo hhi
  by_cases h520355193 : n ≤ 520628783
  · exact covered_520355193 (by omega) h520355193
  by_cases h520628784 : n ≤ 520902500
  · exact covered_520628784 (by omega) h520628784
  by_cases h520902501 : n ≤ 521176289
  · exact covered_520902501 (by omega) h520902501
  by_cases h521176290 : n ≤ 521450093
  · exact covered_521176290 (by omega) h521176290
  by_cases h521450094 : n ≤ 521723967
  · exact covered_521450094 (by omega) h521450094
  by_cases h521723968 : n ≤ 521997900
  · exact covered_521723968 (by omega) h521723968
  by_cases h521997901 : n ≤ 522271970
  · exact covered_521997901 (by omega) h521997901
  by_cases h522271971 : n ≤ 522546051
  · exact covered_522271971 (by omega) h522271971
  by_cases h522546052 : n ≤ 522820202
  · exact covered_522546052 (by omega) h522546052
  by_cases h522820203 : n ≤ 523094442
  · exact covered_522820203 (by omega) h522820203
  by_cases h523094443 : n ≤ 523368767
  · exact covered_523094443 (by omega) h523094443
  by_cases h523368768 : n ≤ 523643145
  · exact covered_523368768 (by omega) h523368768
  by_cases h523643146 : n ≤ 523917581
  · exact covered_523643146 (by omega) h523643146
  by_cases h523917582 : n ≤ 524192141
  · exact covered_523917582 (by omega) h523917582
  by_cases h524192142 : n ≤ 524466771
  · exact covered_524192142 (by omega) h524192142
  by_cases h524466772 : n ≤ 524741427
  · exact covered_524466772 (by omega) h524466772
  by_cases h524741428 : n ≤ 525016176
  · exact covered_524741428 (by omega) h524741428
  by_cases h525016177 : n ≤ 525290921
  · exact covered_525016177 (by omega) h525016177
  by_cases h525290922 : n ≤ 525565778
  · exact covered_525290922 (by omega) h525290922
  by_cases h525565779 : n ≤ 525840686
  · exact covered_525565779 (by omega) h525565779
  by_cases h525840687 : n ≤ 526115639
  · exact covered_525840687 (by omega) h525840687
  by_cases h526115640 : n ≤ 526390785
  · exact covered_526115640 (by omega) h526115640
  by_cases h526390786 : n ≤ 526665968
  · exact covered_526390786 (by omega) h526390786
  by_cases h526665969 : n ≤ 526941179
  · exact covered_526665969 (by omega) h526665969
  by_cases h526941180 : n ≤ 527216487
  · exact covered_526941180 (by omega) h526941180
  by_cases h527216488 : n ≤ 527491785
  · exact covered_527216488 (by omega) h527216488
  by_cases h527491786 : n ≤ 527767227
  · exact covered_527491786 (by omega) h527491786
  by_cases h527767228 : n ≤ 528042716
  · exact covered_527767228 (by omega) h527767228
  by_cases h528042717 : n ≤ 528318294
  · exact covered_528042717 (by omega) h528042717
  by_cases h528318295 : n ≤ 528593976
  · exact covered_528318295 (by omega) h528318295
  by_cases h528593977 : n ≤ 528869633
  · exact covered_528593977 (by omega) h528593977
  by_cases h528869634 : n ≤ 529145450
  · exact covered_528869634 (by omega) h528869634
  by_cases h529145451 : n ≤ 529421328
  · exact covered_529145451 (by omega) h529145451
  exact covered_529421329 (by omega) hhi
