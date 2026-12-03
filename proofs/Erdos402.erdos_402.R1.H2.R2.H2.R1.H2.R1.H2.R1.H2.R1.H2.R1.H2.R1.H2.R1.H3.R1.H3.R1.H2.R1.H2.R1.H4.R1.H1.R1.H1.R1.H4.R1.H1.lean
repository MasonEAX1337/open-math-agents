import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1

/-!
# Prime windows from 139,259,475 through 144,020,026
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_139259475 {n : ℕ} (hlo : 139259475 ≤ n) (hhi : n ≤ 139400940) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 139400940 [0, 28, 32, 16, 46, 0, 2, 8, 2, 4, 38, 8, 2, 12, 20, 16, 16, 0, 26, 10, 20, 28, 36, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_139400941 {n : ℕ} (hlo : 139400941 ≤ n) (hhi : n ≤ 139542513) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 139542513 [12, 48, 6, 0, 2, 10, 18, 16, 20, 0, 64, 8, 10, 4, 2, 0, 14, 16, 6, 4, 36, 0, 0, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_139542514 {n : ℕ} (hlo : 139542514 ≤ n) (hhi : n ≤ 139684131) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 139684131 [6, 8, 10, 8, 0, 10, 2, 0, 2, 32, 2, 34, 2, 10, 52, 22, 0, 46, 16, 22, 40, 0, 54, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_139684132 {n : ℕ} (hlo : 139684132 ≤ n) (hhi : n ≤ 139825892) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 139825892 [0, 0, 6, 0, 8, 4, 20, 6, 2, 10, 24, 8, 18, 44, 12, 4, 2, 18, 14, 30, 0, 6, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_139825893 {n : ℕ} (hlo : 139825893 ≤ n) (hhi : n ≤ 139967607) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 139967607 [18, 36, 12, 30, 12, 20, 28, 2, 18, 26, 8, 34, 26, 30, 4, 10, 4, 8, 58, 0, 22, 6, 30, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_139967608 {n : ℕ} (hlo : 139967608 ≤ n) (hhi : n ≤ 140109423) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 140109423 [8, 12, 0, 24, 14, 8, 6, 46, 14, 36, 82, 2, 20, 10, 10, 28, 16, 40, 6, 2, 24, 0, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_140109424 {n : ℕ} (hlo : 140109424 ≤ n) (hhi : n ≤ 140251257) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 140251257 [8, 24, 0, 6, 14, 72, 8, 20, 8, 4, 30, 8, 0, 40, 116, 28, 18, 8, 10, 16, 30, 8, 0, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_140251258 {n : ℕ} (hlo : 140251258 ≤ n) (hhi : n ≤ 140393241) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 140393241 [8, 10, 8, 4, 4, 26, 2, 2, 12, 38, 14, 14, 12, 10, 22, 40, 8, 10, 18, 8, 18, 50, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_140393242 {n : ℕ} (hlo : 140393242 ≤ n) (hhi : n ≤ 140535351) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 140535351 [0, 20, 6, 30, 2, 12, 10, 12, 4, 0, 10, 0, 18, 34, 20, 6, 14, 4, 6, 4, 28, 6, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_140535352 {n : ℕ} (hlo : 140535352 ≤ n) (hhi : n ≤ 140677460) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 140677460 [2, 24, 0, 16, 38, 4, 24, 26, 28, 30, 4, 38, 10, 22, 8, 28, 30, 20, 0, 10, 36, 0, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_140677461 {n : ℕ} (hlo : 140677461 ≤ n) (hhi : n ≤ 140819622) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 140819622 [40, 12, 24, 2, 2, 12, 14, 14, 20, 32, 40, 104, 0, 6, 4, 2, 10, 34, 0, 32, 6, 0, 10, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_140819623 {n : ℕ} (hlo : 140819623 ≤ n) (hhi : n ≤ 140961882) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 140961882 [12, 0, 2, 34, 2, 0, 14, 16, 18, 26, 2, 34, 0, 16, 12, 2, 24, 46, 38, 6, 2, 50, 18, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_140961883 {n : ℕ} (hlo : 140961883 ≤ n) (hhi : n ≤ 141104255) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 141104255 [38, 18, 4, 60, 2, 12, 16, 20, 8, 2, 6, 10, 0, 24, 14, 6, 14, 28, 6, 4, 2, 0, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_141104256 {n : ℕ} (hlo : 141104256 ≤ n) (hhi : n ≤ 141246686) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 141246686 [34, 18, 2, 4, 0, 14, 20, 28, 8, 6, 2, 2, 2, 0, 8, 30, 16, 22, 52, 26, 6, 6, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_141246687 {n : ℕ} (hlo : 141246687 ≤ n) (hhi : n ≤ 141389169) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 141389169 [10, 20, 4, 0, 6, 2, 2, 28, 20, 6, 40, 14, 0, 10, 16, 0, 62, 18, 20, 10, 10, 38, 10, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_141389170 {n : ℕ} (hlo : 141389170 ≤ n) (hhi : n ≤ 141531684) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 141531684 [2, 28, 6, 36, 2, 0, 4, 32, 12, 14, 22, 6, 32, 36, 10, 2, 48, 8, 16, 58, 24, 6, 42, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_141531685 {n : ℕ} (hlo : 141531685 ≤ n) (hhi : n ≤ 141674310) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 141674310 [48, 6, 42, 0, 6, 2, 4, 6, 8, 8, 4, 14, 0, 18, 38, 0, 68, 0, 4, 22, 10, 4, 50, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_141674311 {n : ℕ} (hlo : 141674311 ≤ n) (hhi : n ≤ 141817041) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 141817041 [2, 24, 4, 2, 12, 8, 20, 2, 6, 10, 32, 6, 10, 16, 50, 4, 12, 4, 28, 10, 10, 4, 0, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_141817042 {n : ℕ} (hlo : 141817042 ≤ n) (hhi : n ≤ 141959834) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 141959834 [0, 90, 2, 24, 10, 2, 2, 20, 4, 8, 2, 6, 16, 14, 16, 4, 36, 2, 4, 16, 6, 36, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_141959835 {n : ℕ} (hlo : 141959835 ≤ n) (hhi : n ≤ 142102680) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 142102680 [16, 2, 0, 6, 12, 68, 24, 46, 18, 4, 8, 14, 0, 0, 20, 12, 44, 0, 10, 32, 4, 18, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_142102681 {n : ℕ} (hlo : 142102681 ≤ n) (hhi : n ≤ 142245620) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 142245620 [32, 4, 2, 10, 0, 4, 2, 6, 14, 16, 0, 44, 58, 4, 4, 16, 16, 22, 4, 2, 0, 6, 40, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_142245621 {n : ℕ} (hlo : 142245621 ≤ n) (hhi : n ≤ 142388640) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 142388640 [0, 10, 8, 0, 4, 4, 0, 16, 8, 2, 18, 2, 2, 48, 16, 4, 52, 22, 8, 16, 0, 22, 32, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_142388641 {n : ℕ} (hlo : 142388641 ≤ n) (hhi : n ≤ 142531640) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 142531640 [24, 0, 18, 8, 4, 8, 8, 38, 14, 16, 8, 6, 70, 4, 16, 74, 22, 28, 6, 16, 8, 26, 54, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_142531641 {n : ℕ} (hlo : 142531641 ≤ n) (hhi : n ≤ 142674692) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 142674692 [12, 0, 0, 6, 30, 18, 8, 26, 20, 80, 10, 42, 44, 16, 34, 12, 34, 14, 16, 6, 28, 16, 20, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_142674693 {n : ℕ} (hlo : 142674693 ≤ n) (hhi : n ≤ 142817910) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 142817910 [12, 0, 4, 14, 12, 12, 32, 4, 0, 8, 8, 8, 38, 4, 30, 10, 20, 4, 4, 22, 30, 30, 22, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_142817911 {n : ℕ} (hlo : 142817911 ≤ n) (hhi : n ≤ 142961162) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 142961162 [12, 18, 12, 8, 18, 24, 32, 14, 10, 0, 16, 0, 28, 32, 22, 6, 16, 26, 22, 6, 4, 4, 24, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_142961163 {n : ℕ} (hlo : 142961163 ≤ n) (hhi : n ≤ 143104400) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 143104400 [4, 6, 2, 0, 16, 76, 2, 0, 8, 40, 24, 62, 8, 30, 110, 24, 64, 34, 2, 6, 22, 16, 18, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_143104401 {n : ℕ} (hlo : 143104401 ≤ n) (hhi : n ≤ 143247815) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 143247815 [22, 14, 24, 22, 6, 2, 16, 6, 10, 12, 20, 4, 6, 28, 12, 8, 12, 10, 2, 46, 64, 26, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_143247816 {n : ℕ} (hlo : 143247816 ≤ n) (hhi : n ≤ 143391348) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 143391348 [12, 0, 0, 0, 58, 20, 4, 6, 26, 8, 8, 2, 20, 0, 4, 8, 28, 40, 4, 10, 0, 4, 2, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_143391349 {n : ℕ} (hlo : 143391349 ≤ n) (hhi : n ≤ 143534877) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 143534877 [48, 2, 18, 6, 0, 24, 28, 0, 10, 2, 8, 54, 2, 4, 52, 0, 58, 52, 8, 22, 16, 12, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_143534878 {n : ℕ} (hlo : 143534878 ≤ n) (hhi : n ≤ 143678489) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 143678489 [18, 38, 36, 16, 14, 8, 0, 32, 50, 2, 46, 0, 2, 10, 12, 2, 10, 22, 24, 8, 12, 16, 14, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_143678490 {n : ℕ} (hlo : 143678490 ≤ n) (hhi : n ≤ 143822228) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 143822228 [6, 18, 18, 10, 12, 8, 2, 20, 14, 4, 30, 62, 4, 34, 2, 6, 2, 12, 8, 0, 14, 2, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_143822229 {n : ℕ} (hlo : 143822229 ≤ n) (hhi : n ≤ 143966058) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 143966058 [0, 52, 30, 0, 14, 30, 32, 2, 4, 0, 4, 6, 8, 4, 28, 4, 6, 8, 10, 4, 0, 16, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_143966059 {n : ℕ} (hlo : 143966059 ≤ n) (hhi : n ≤ 144020026) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 144020026 [14, 4, 0, 2, 0, 0, 2, 8, 44] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro n hlo hhi
  by_cases h139259475 : n ≤ 139400940
  · exact covered_139259475 (by omega) h139259475
  by_cases h139400941 : n ≤ 139542513
  · exact covered_139400941 (by omega) h139400941
  by_cases h139542514 : n ≤ 139684131
  · exact covered_139542514 (by omega) h139542514
  by_cases h139684132 : n ≤ 139825892
  · exact covered_139684132 (by omega) h139684132
  by_cases h139825893 : n ≤ 139967607
  · exact covered_139825893 (by omega) h139825893
  by_cases h139967608 : n ≤ 140109423
  · exact covered_139967608 (by omega) h139967608
  by_cases h140109424 : n ≤ 140251257
  · exact covered_140109424 (by omega) h140109424
  by_cases h140251258 : n ≤ 140393241
  · exact covered_140251258 (by omega) h140251258
  by_cases h140393242 : n ≤ 140535351
  · exact covered_140393242 (by omega) h140393242
  by_cases h140535352 : n ≤ 140677460
  · exact covered_140535352 (by omega) h140535352
  by_cases h140677461 : n ≤ 140819622
  · exact covered_140677461 (by omega) h140677461
  by_cases h140819623 : n ≤ 140961882
  · exact covered_140819623 (by omega) h140819623
  by_cases h140961883 : n ≤ 141104255
  · exact covered_140961883 (by omega) h140961883
  by_cases h141104256 : n ≤ 141246686
  · exact covered_141104256 (by omega) h141104256
  by_cases h141246687 : n ≤ 141389169
  · exact covered_141246687 (by omega) h141246687
  by_cases h141389170 : n ≤ 141531684
  · exact covered_141389170 (by omega) h141389170
  by_cases h141531685 : n ≤ 141674310
  · exact covered_141531685 (by omega) h141531685
  by_cases h141674311 : n ≤ 141817041
  · exact covered_141674311 (by omega) h141674311
  by_cases h141817042 : n ≤ 141959834
  · exact covered_141817042 (by omega) h141817042
  by_cases h141959835 : n ≤ 142102680
  · exact covered_141959835 (by omega) h141959835
  by_cases h142102681 : n ≤ 142245620
  · exact covered_142102681 (by omega) h142102681
  by_cases h142245621 : n ≤ 142388640
  · exact covered_142245621 (by omega) h142245621
  by_cases h142388641 : n ≤ 142531640
  · exact covered_142388641 (by omega) h142388641
  by_cases h142531641 : n ≤ 142674692
  · exact covered_142531641 (by omega) h142531641
  by_cases h142674693 : n ≤ 142817910
  · exact covered_142674693 (by omega) h142674693
  by_cases h142817911 : n ≤ 142961162
  · exact covered_142817911 (by omega) h142817911
  by_cases h142961163 : n ≤ 143104400
  · exact covered_142961163 (by omega) h142961163
  by_cases h143104401 : n ≤ 143247815
  · exact covered_143104401 (by omega) h143104401
  by_cases h143247816 : n ≤ 143391348
  · exact covered_143247816 (by omega) h143247816
  by_cases h143391349 : n ≤ 143534877
  · exact covered_143391349 (by omega) h143391349
  by_cases h143534878 : n ≤ 143678489
  · exact covered_143534878 (by omega) h143534878
  by_cases h143678490 : n ≤ 143822228
  · exact covered_143678490 (by omega) h143678490
  by_cases h143822229 : n ≤ 143966058
  · exact covered_143822229 (by omega) h143822229
  exact covered_143966059 (by omega) hhi
