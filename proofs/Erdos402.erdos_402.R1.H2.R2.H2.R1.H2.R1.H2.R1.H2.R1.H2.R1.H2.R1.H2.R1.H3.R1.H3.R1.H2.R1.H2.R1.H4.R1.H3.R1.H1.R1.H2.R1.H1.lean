import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-!
# Prime windows from 625,705,138 through 635,757,131
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_625705138 {n : ℕ} (hlo : 625705138 ≤ n) (hhi : n ≤ 626005071) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 626005071 [8, 2, 18, 28, 42, 44, 20, 40, 4, 18, 16, 4, 32, 28, 18, 12, 22, 6, 12, 18, 42, 48, 74, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_626005072 {n : ℕ} (hlo : 626005072 ≤ n) (hhi : n ≤ 626305165) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 626305165 [0, 14, 4, 24, 28, 6, 2, 10, 18, 2, 64, 6, 2, 70, 0, 6, 4, 8, 4, 32, 36, 16, 42, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_626305166 {n : ℕ} (hlo : 626305166 ≤ n) (hhi : n ≤ 626605306) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 626605306 [4, 8, 48, 8, 16, 0, 8, 16, 10, 24, 10, 16, 4, 10, 8, 18, 2, 52, 2, 6, 24, 28, 56, 72] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_626605307 {n : ℕ} (hlo : 626605307 ≤ n) (hhi : n ≤ 626905486) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 626905486 [10, 14, 6, 32, 58, 2, 24, 10, 34, 64, 6, 8, 18, 14, 4, 48, 48, 0, 30, 8, 6, 30, 16, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_626905487 {n : ℕ} (hlo : 626905487 ≤ n) (hhi : n ≤ 627205824) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 627205824 [14, 40, 12, 34, 20, 0, 2, 12, 14, 22, 22, 0, 20, 52, 18, 10, 6, 0, 0, 12, 2, 24, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_627205825 {n : ℕ} (hlo : 627205825 ≤ n) (hhi : n ≤ 627506289) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 627506289 [12, 4, 32, 8, 0, 2, 8, 6, 26, 10, 0, 10, 8, 12, 10, 4, 14, 12, 12, 16, 6, 0, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_627506290 {n : ℕ} (hlo : 627506290 ≤ n) (hhi : n ≤ 627806785) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 627806785 [0, 2, 22, 2, 8, 48, 16, 10, 34, 50, 6, 40, 10, 10, 2, 8, 0, 12, 0, 0, 0, 16, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_627806786 {n : ℕ} (hlo : 627806786 ≤ n) (hhi : n ≤ 628107183) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 628107183 [38, 8, 4, 6, 10, 18, 58, 8, 46, 12, 8, 22, 10, 12, 2, 0, 120, 14, 60, 22, 24, 92, 58, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_628107184 {n : ℕ} (hlo : 628107184 ≤ n) (hhi : n ≤ 628407855) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 628407855 [0, 28, 6, 2, 4, 0, 10, 26, 16, 0, 26, 6, 2, 18, 16, 4, 14, 12, 4, 2, 0, 0, 24, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_628407856 {n : ℕ} (hlo : 628407856 ≤ n) (hhi : n ≤ 628708498) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 628708498 [2, 0, 16, 14, 62, 26, 8, 14, 4, 48, 56, 4, 30, 8, 4, 24, 12, 0, 32, 36, 4, 2, 22, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_628708499 {n : ℕ} (hlo : 628708499 ≤ n) (hhi : n ≤ 629009286) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 629009286 [8, 2, 2, 14, 4, 8, 2, 44, 6, 20, 4, 0, 28, 4, 40, 0, 12, 28, 24, 14, 10, 0, 0, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_629009287 {n : ℕ} (hlo : 629009287 ≤ n) (hhi : n ≤ 629310088) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 629310088 [2, 0, 2, 28, 26, 26, 42, 12, 26, 22, 12, 14, 16, 6, 32, 6, 18, 8, 40, 2, 76, 0, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_629310089 {n : ℕ} (hlo : 629310089 ≤ n) (hhi : n ≤ 629610985) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 629610985 [8, 10, 36, 8, 10, 14, 32, 4, 16, 44, 16, 28, 22, 4, 6, 16, 2, 12, 18, 16, 6, 14, 18, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_629610986 {n : ℕ} (hlo : 629610986 ≤ n) (hhi : n ≤ 629911989) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 629911989 [22, 0, 14, 4, 6, 2, 64, 8, 6, 10, 14, 4, 40, 34, 28, 12, 8, 10, 6, 0, 0, 6, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_629911990 {n : ℕ} (hlo : 629911990 ≤ n) (hhi : n ≤ 630213007) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 630213007 [30, 38, 8, 34, 0, 10, 8, 2, 24, 14, 28, 4, 10, 0, 8, 8, 118, 0, 6, 12, 18, 20, 24, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_630213008 {n : ℕ} (hlo : 630213008 ≤ n) (hhi : n ≤ 630514086) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 630514086 [74, 14, 2, 10, 8, 8, 38, 34, 10, 50, 6, 20, 24, 20, 16, 24, 6, 30, 0, 20, 12, 16, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_630514087 {n : ℕ} (hlo : 630514087 ≤ n) (hhi : n ≤ 630815284) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 630815284 [12, 2, 50, 16, 12, 14, 8, 24, 2, 6, 34, 28, 8, 6, 14, 0, 6, 0, 20, 22, 6, 20, 36, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_630815285 {n : ℕ} (hlo : 630815285 ≤ n) (hhi : n ≤ 631116453) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 631116453 [20, 14, 28, 54, 2, 8, 40, 38, 10, 6, 8, 28, 54, 14, 4, 0, 0, 14, 10, 78, 48, 26, 30, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_631116454 {n : ℕ} (hlo : 631116454 ≤ n) (hhi : n ≤ 631417764) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 631417764 [6, 22, 36, 52, 0, 8, 4, 2, 0, 62, 12, 10, 16, 4, 8, 6, 26, 58, 2, 18, 18, 4, 20, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_631417765 {n : ℕ} (hlo : 631417765 ≤ n) (hhi : n ≤ 631719141) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 631719141 [0, 22, 50, 8, 0, 2, 4, 2, 24, 20, 66, 4, 20, 4, 40, 32, 6, 10, 0, 14, 4, 62, 6, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_631719142 {n : ℕ} (hlo : 631719142 ≤ n) (hhi : n ≤ 632020639) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 632020639 [12, 4, 20, 6, 8, 4, 2, 8, 24, 14, 16, 4, 4, 28, 0, 12, 6, 0, 24, 46, 12, 26, 12, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_632020640 {n : ℕ} (hlo : 632020640 ≤ n) (hhi : n ≤ 632322189) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 632322189 [16, 2, 26, 0, 16, 0, 4, 2, 6, 8, 16, 18, 34, 2, 12, 18, 16, 2, 18, 30, 12, 34, 68, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_632322190 {n : ℕ} (hlo : 632322190 ≤ n) (hhi : n ≤ 632623801) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 632623801 [2, 26, 26, 2, 26, 0, 14, 12, 32, 16, 0, 10, 10, 34, 4, 16, 42, 0, 44, 24, 10, 32, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_632623802 {n : ℕ} (hlo : 632623802 ≤ n) (hhi : n ≤ 632925483) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 632925483 [16, 14, 14, 12, 4, 12, 8, 0, 40, 2, 22, 4, 12, 8, 16, 78, 6, 48, 0, 20, 4, 24, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_632925484 {n : ℕ} (hlo : 632925484 ≤ n) (hhi : n ≤ 633227149) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 633227149 [0, 38, 38, 64, 20, 26, 0, 10, 28, 60, 2, 34, 52, 6, 8, 2, 22, 18, 8, 34, 8, 64, 20, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_633227150 {n : ℕ} (hlo : 633227150 ≤ n) (hhi : n ≤ 633528940) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 633528940 [28, 30, 16, 6, 40, 8, 0, 16, 0, 34, 46, 32, 6, 2, 78, 16, 14, 4, 32, 10, 8, 0, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_633528941 {n : ℕ} (hlo : 633528941 ≤ n) (hhi : n ≤ 633830769) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 633830769 [4, 2, 2, 26, 68, 6, 4, 14, 16, 50, 16, 40, 36, 2, 36, 4, 4, 18, 20, 36, 16, 12, 54, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_633830770 {n : ℕ} (hlo : 633830770 ≤ n) (hhi : n ≤ 634132740) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 634132740 [6, 8, 4, 6, 8, 14, 14, 16, 2, 18, 20, 90, 32, 6, 14, 4, 8, 10, 24, 2, 12, 0, 52, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_634132741 {n : ℕ} (hlo : 634132741 ≤ n) (hhi : n ≤ 634434819) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 634434819 [8, 0, 50, 2, 20, 4, 18, 28, 14, 0, 16, 4, 8, 4, 66, 4, 0, 18, 0, 4, 6, 14, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_634434820 {n : ℕ} (hlo : 634434820 ≤ n) (hhi : n ≤ 634736956) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 634736956 [8, 30, 8, 4, 0, 8, 2, 16, 14, 12, 76, 8, 10, 4, 10, 12, 6, 52, 14, 18, 24, 4, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_634736957 {n : ℕ} (hlo : 634736957 ≤ n) (hhi : n ≤ 635039149) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 635039149 [14, 14, 26, 16, 0, 20, 28, 20, 44, 6, 2, 0, 8, 4, 0, 38, 8, 12, 42, 0, 0, 18, 52, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_635039150 {n : ℕ} (hlo : 635039150 ≤ n) (hhi : n ≤ 635341465) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 635341465 [8, 14, 22, 24, 16, 2, 2, 6, 6, 22, 4, 10, 34, 28, 4, 2, 0, 6, 6, 0, 18, 6, 24, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_635341466 {n : ℕ} (hlo : 635341466 ≤ n) (hhi : n ≤ 635643750) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 635643750 [8, 32, 10, 32, 14, 8, 68, 6, 6, 2, 60, 8, 10, 30, 20, 30, 6, 0, 10, 32, 4, 6, 8, 66] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_635643751 {n : ℕ} (hlo : 635643751 ≤ n) (hhi : n ≤ 635757131) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 635757131 [2, 50, 14, 18, 14, 4, 0, 20, 46] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h625705138 : n ≤ 626005071
  · exact covered_625705138 (by omega) h625705138
  by_cases h626005072 : n ≤ 626305165
  · exact covered_626005072 (by omega) h626005072
  by_cases h626305166 : n ≤ 626605306
  · exact covered_626305166 (by omega) h626305166
  by_cases h626605307 : n ≤ 626905486
  · exact covered_626605307 (by omega) h626605307
  by_cases h626905487 : n ≤ 627205824
  · exact covered_626905487 (by omega) h626905487
  by_cases h627205825 : n ≤ 627506289
  · exact covered_627205825 (by omega) h627205825
  by_cases h627506290 : n ≤ 627806785
  · exact covered_627506290 (by omega) h627506290
  by_cases h627806786 : n ≤ 628107183
  · exact covered_627806786 (by omega) h627806786
  by_cases h628107184 : n ≤ 628407855
  · exact covered_628107184 (by omega) h628107184
  by_cases h628407856 : n ≤ 628708498
  · exact covered_628407856 (by omega) h628407856
  by_cases h628708499 : n ≤ 629009286
  · exact covered_628708499 (by omega) h628708499
  by_cases h629009287 : n ≤ 629310088
  · exact covered_629009287 (by omega) h629009287
  by_cases h629310089 : n ≤ 629610985
  · exact covered_629310089 (by omega) h629310089
  by_cases h629610986 : n ≤ 629911989
  · exact covered_629610986 (by omega) h629610986
  by_cases h629911990 : n ≤ 630213007
  · exact covered_629911990 (by omega) h629911990
  by_cases h630213008 : n ≤ 630514086
  · exact covered_630213008 (by omega) h630213008
  by_cases h630514087 : n ≤ 630815284
  · exact covered_630514087 (by omega) h630514087
  by_cases h630815285 : n ≤ 631116453
  · exact covered_630815285 (by omega) h630815285
  by_cases h631116454 : n ≤ 631417764
  · exact covered_631116454 (by omega) h631116454
  by_cases h631417765 : n ≤ 631719141
  · exact covered_631417765 (by omega) h631417765
  by_cases h631719142 : n ≤ 632020639
  · exact covered_631719142 (by omega) h631719142
  by_cases h632020640 : n ≤ 632322189
  · exact covered_632020640 (by omega) h632020640
  by_cases h632322190 : n ≤ 632623801
  · exact covered_632322190 (by omega) h632322190
  by_cases h632623802 : n ≤ 632925483
  · exact covered_632623802 (by omega) h632623802
  by_cases h632925484 : n ≤ 633227149
  · exact covered_632925484 (by omega) h632925484
  by_cases h633227150 : n ≤ 633528940
  · exact covered_633227150 (by omega) h633227150
  by_cases h633528941 : n ≤ 633830769
  · exact covered_633528941 (by omega) h633528941
  by_cases h633830770 : n ≤ 634132740
  · exact covered_633830770 (by omega) h633830770
  by_cases h634132741 : n ≤ 634434819
  · exact covered_634132741 (by omega) h634132741
  by_cases h634434820 : n ≤ 634736956
  · exact covered_634434820 (by omega) h634434820
  by_cases h634736957 : n ≤ 635039149
  · exact covered_634736957 (by omega) h634736957
  by_cases h635039150 : n ≤ 635341465
  · exact covered_635039150 (by omega) h635039150
  by_cases h635341466 : n ≤ 635643750
  · exact covered_635341466 (by omega) h635341466
  exact covered_635643751 (by omega) hhi
