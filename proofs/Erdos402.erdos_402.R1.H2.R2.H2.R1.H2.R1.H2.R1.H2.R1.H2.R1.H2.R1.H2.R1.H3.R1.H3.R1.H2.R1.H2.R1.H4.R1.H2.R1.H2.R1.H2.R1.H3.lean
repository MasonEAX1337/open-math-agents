import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Prime windows from 424,725,840 through 433,024,078
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_424725840 {n : ℕ} (hlo : 424725840 ≤ n) (hhi : n ≤ 424973007) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 424973007 [28, 18, 12, 2, 8, 26, 2, 8, 24, 14, 2, 4, 38, 6, 4, 2, 18, 56, 0, 22, 10, 48, 12, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_424973008 {n : ℕ} (hlo : 424973008 ≤ n) (hhi : n ≤ 425220210) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 425220210 [32, 10, 14, 6, 36, 52, 0, 16, 30, 32, 14, 26, 48, 8, 6, 10, 10, 4, 10, 16, 22, 8, 22, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_425220211 {n : ℕ} (hlo : 425220211 ≤ n) (hhi : n ≤ 425467484) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 425467484 [0, 0, 2, 12, 6, 34, 38, 24, 14, 2, 14, 40, 22, 44, 16, 4, 4, 10, 4, 10, 26, 6, 106, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_425467485 {n : ℕ} (hlo : 425467485 ≤ n) (hhi : n ≤ 425714852) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 425714852 [22, 6, 14, 4, 16, 12, 2, 14, 46, 26, 12, 26, 16, 0, 14, 22, 12, 10, 2, 30, 54, 16, 18, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_425714853 {n : ℕ} (hlo : 425714853 ≤ n) (hhi : n ≤ 425962274) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 425962274 [36, 6, 18, 28, 2, 10, 8, 0, 8, 38, 14, 16, 38, 30, 10, 28, 14, 6, 10, 16, 54, 12, 46, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_425962275 {n : ℕ} (hlo : 425962275 ≤ n) (hhi : n ≤ 426209786) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 426209786 [88, 30, 24, 20, 18, 14, 10, 2, 30, 16, 20, 14, 2, 6, 20, 24, 4, 10, 4, 8, 0, 24, 6, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_426209787 {n : ℕ} (hlo : 426209787 ≤ n) (hhi : n ≤ 426457449) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 426457449 [4, 6, 14, 6, 0, 26, 2, 28, 14, 12, 8, 16, 32, 6, 22, 16, 2, 0, 2, 0, 18, 4, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_426457450 {n : ℕ} (hlo : 426457450 ≤ n) (hhi : n ≤ 426705095) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 426705095 [20, 40, 12, 0, 16, 44, 6, 10, 26, 8, 18, 8, 46, 4, 16, 4, 0, 22, 86, 10, 6, 8, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_426705096 {n : ℕ} (hlo : 426705096 ≤ n) (hhi : n ≤ 426952827) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 426952827 [22, 0, 44, 30, 20, 0, 2, 16, 18, 2, 20, 34, 32, 10, 0, 40, 8, 12, 10, 2, 6, 12, 0, 66] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_426952828 {n : ℕ} (hlo : 426952828 ≤ n) (hhi : n ≤ 427200615) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 427200615 [48, 12, 26, 22, 2, 26, 2, 22, 60, 2, 16, 8, 14, 4, 4, 0, 20, 22, 12, 44, 0, 12, 48, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_427200616 {n : ℕ} (hlo : 427200616 ≤ n) (hhi : n ≤ 427448547) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 427448547 [18, 20, 4, 12, 22, 8, 0, 22, 12, 8, 40, 0, 4, 4, 28, 10, 52, 0, 8, 10, 0, 2, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_427448548 {n : ℕ} (hlo : 427448548 ≤ n) (hhi : n ≤ 427696482) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 427696482 [6, 24, 0, 60, 10, 66, 8, 4, 14, 20, 6, 32, 4, 24, 8, 12, 22, 8, 10, 42, 10, 8, 16, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_427696483 {n : ℕ} (hlo : 427696483 ≤ n) (hhi : n ≤ 427944534) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 427944534 [6, 24, 0, 0, 4, 38, 2, 50, 14, 14, 24, 4, 10, 4, 10, 20, 22, 4, 16, 24, 10, 0, 18, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_427944535 {n : ℕ} (hlo : 427944535 ≤ n) (hhi : n ≤ 428192660) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 428192660 [12, 48, 26, 4, 4, 20, 0, 2, 40, 0, 40, 6, 34, 22, 0, 4, 20, 4, 28, 4, 18, 2, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_428192661 {n : ℕ} (hlo : 428192661 ≤ n) (hhi : n ≤ 428440778) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 428440778 [10, 32, 36, 4, 8, 82, 66, 8, 86, 20, 32, 10, 32, 4, 18, 4, 8, 6, 2, 24, 0, 0, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_428440779 {n : ℕ} (hlo : 428440779 ≤ n) (hhi : n ≤ 428689074) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 428689074 [10, 8, 0, 0, 54, 10, 44, 2, 6, 14, 14, 8, 4, 28, 4, 0, 8, 12, 2, 36, 10, 2, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_428689075 {n : ℕ} (hlo : 428689075 ≤ n) (hhi : n ≤ 428937434) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 428937434 [86, 22, 36, 2, 2, 6, 10, 6, 26, 8, 2, 14, 4, 16, 0, 2, 0, 2, 4, 6, 10, 0, 20, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_428937435 {n : ℕ} (hlo : 428937435 ≤ n) (hhi : n ≤ 429185784) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 429185784 [28, 92, 12, 12, 8, 0, 32, 14, 20, 40, 6, 16, 2, 4, 18, 20, 6, 4, 2, 12, 42, 12, 6, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_429185785 {n : ℕ} (hlo : 429185785 ≤ n) (hhi : n ≤ 429434268) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 429434268 [8, 28, 20, 30, 0, 46, 42, 20, 22, 0, 4, 14, 4, 8, 10, 6, 22, 4, 2, 22, 8, 0, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_429434269 {n : ℕ} (hlo : 429434269 ≤ n) (hhi : n ≤ 429682808) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 429682808 [8, 6, 4, 42, 26, 8, 46, 30, 2, 16, 6, 2, 16, 0, 50, 4, 12, 10, 14, 10, 2, 46, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_429682809 {n : ℕ} (hlo : 429682809 ≤ n) (hhi : n ≤ 429931454) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 429931454 [24, 6, 10, 6, 14, 2, 10, 14, 48, 14, 2, 10, 28, 16, 22, 4, 10, 28, 14, 16, 2, 0, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_429931455 {n : ℕ} (hlo : 429931455 ≤ n) (hhi : n ≤ 430180077) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 430180077 [12, 10, 110, 4, 8, 2, 14, 8, 20, 4, 50, 18, 0, 14, 10, 18, 10, 16, 32, 82, 14, 0, 30, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_430180078 {n : ℕ} (hlo : 430180078 ≤ n) (hhi : n ≤ 430428837) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 430428837 [14, 4, 20, 6, 12, 10, 8, 6, 8, 20, 2, 2, 28, 18, 16, 26, 30, 2, 46, 34, 8, 6, 40, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_430428838 {n : ℕ} (hlo : 430428838 ≤ n) (hhi : n ≤ 430677653) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 430677653 [8, 28, 6, 8, 12, 8, 2, 4, 6, 14, 4, 12, 10, 82, 4, 16, 6, 94, 28, 2, 18, 0, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_430677654 {n : ℕ} (hlo : 430677654 ≤ n) (hhi : n ≤ 430926576) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 430926576 [0, 4, 14, 4, 4, 32, 32, 36, 20, 8, 8, 2, 22, 6, 16, 2, 34, 24, 2, 18, 4, 8, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_430926577 {n : ℕ} (hlo : 430926577 ≤ n) (hhi : n ≤ 431175542) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 431175542 [86, 28, 2, 6, 0, 32, 4, 0, 52, 14, 20, 8, 22, 22, 4, 2, 0, 2, 30, 28, 6, 12, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_431175543 {n : ℕ} (hlo : 431175543 ≤ n) (hhi : n ≤ 431424489) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 431424489 [18, 6, 4, 38, 74, 6, 14, 8, 34, 12, 34, 20, 26, 10, 4, 6, 16, 4, 10, 46, 10, 68, 52, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_431424490 {n : ℕ} (hlo : 431424490 ≤ n) (hhi : n ≤ 431673599) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 431673599 [12, 38, 40, 8, 24, 2, 20, 40, 12, 2, 4, 36, 12, 2, 16, 0, 10, 4, 28, 14, 2, 58, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_431673600 {n : ℕ} (hlo : 431673600 ≤ n) (hhi : n ≤ 431922816) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 431922816 [10, 24, 38, 0, 0, 8, 4, 8, 18, 22, 2, 32, 8, 0, 4, 10, 38, 16, 34, 10, 0, 18, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_431922817 {n : ℕ} (hlo : 431922817 ≤ n) (hhi : n ≤ 432171971) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 432171971 [26, 4, 2, 0, 18, 20, 4, 36, 16, 18, 40, 6, 22, 16, 0, 118, 26, 16, 18, 8, 24, 16, 114, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_432171972 {n : ℕ} (hlo : 432171972 ≤ n) (hhi : n ≤ 432421241) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 432421241 [0, 30, 24, 16, 6, 52, 2, 72, 28, 14, 32, 18, 32, 4, 48, 10, 4, 26, 46, 0, 10, 6, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_432421242 {n : ℕ} (hlo : 432421242 ≤ n) (hhi : n ≤ 432670650) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 432670650 [0, 30, 16, 2, 36, 44, 2, 12, 16, 8, 0, 8, 10, 26, 30, 14, 18, 10, 20, 30, 2, 20, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_432670651 {n : ℕ} (hlo : 432670651 ≤ n) (hhi : n ≤ 432920109) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 432920109 [24, 0, 2, 70, 20, 26, 2, 26, 26, 0, 10, 14, 0, 24, 16, 20, 12, 8, 30, 14, 12, 0, 6, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_432920110 {n : ℕ} (hlo : 432920110 ≤ n) (hhi : n ≤ 433024078) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 433024078 [12, 62, 0, 22, 6, 40, 0, 2, 8, 2] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases h424725840 : n ≤ 424973007
  · exact covered_424725840 (by omega) h424725840
  by_cases h424973008 : n ≤ 425220210
  · exact covered_424973008 (by omega) h424973008
  by_cases h425220211 : n ≤ 425467484
  · exact covered_425220211 (by omega) h425220211
  by_cases h425467485 : n ≤ 425714852
  · exact covered_425467485 (by omega) h425467485
  by_cases h425714853 : n ≤ 425962274
  · exact covered_425714853 (by omega) h425714853
  by_cases h425962275 : n ≤ 426209786
  · exact covered_425962275 (by omega) h425962275
  by_cases h426209787 : n ≤ 426457449
  · exact covered_426209787 (by omega) h426209787
  by_cases h426457450 : n ≤ 426705095
  · exact covered_426457450 (by omega) h426457450
  by_cases h426705096 : n ≤ 426952827
  · exact covered_426705096 (by omega) h426705096
  by_cases h426952828 : n ≤ 427200615
  · exact covered_426952828 (by omega) h426952828
  by_cases h427200616 : n ≤ 427448547
  · exact covered_427200616 (by omega) h427200616
  by_cases h427448548 : n ≤ 427696482
  · exact covered_427448548 (by omega) h427448548
  by_cases h427696483 : n ≤ 427944534
  · exact covered_427696483 (by omega) h427696483
  by_cases h427944535 : n ≤ 428192660
  · exact covered_427944535 (by omega) h427944535
  by_cases h428192661 : n ≤ 428440778
  · exact covered_428192661 (by omega) h428192661
  by_cases h428440779 : n ≤ 428689074
  · exact covered_428440779 (by omega) h428440779
  by_cases h428689075 : n ≤ 428937434
  · exact covered_428689075 (by omega) h428689075
  by_cases h428937435 : n ≤ 429185784
  · exact covered_428937435 (by omega) h428937435
  by_cases h429185785 : n ≤ 429434268
  · exact covered_429185785 (by omega) h429185785
  by_cases h429434269 : n ≤ 429682808
  · exact covered_429434269 (by omega) h429434269
  by_cases h429682809 : n ≤ 429931454
  · exact covered_429682809 (by omega) h429682809
  by_cases h429931455 : n ≤ 430180077
  · exact covered_429931455 (by omega) h429931455
  by_cases h430180078 : n ≤ 430428837
  · exact covered_430180078 (by omega) h430180078
  by_cases h430428838 : n ≤ 430677653
  · exact covered_430428838 (by omega) h430428838
  by_cases h430677654 : n ≤ 430926576
  · exact covered_430677654 (by omega) h430677654
  by_cases h430926577 : n ≤ 431175542
  · exact covered_430926577 (by omega) h430926577
  by_cases h431175543 : n ≤ 431424489
  · exact covered_431175543 (by omega) h431175543
  by_cases h431424490 : n ≤ 431673599
  · exact covered_431424490 (by omega) h431424490
  by_cases h431673600 : n ≤ 431922816
  · exact covered_431673600 (by omega) h431673600
  by_cases h431922817 : n ≤ 432171971
  · exact covered_431922817 (by omega) h431922817
  by_cases h432171972 : n ≤ 432421241
  · exact covered_432171972 (by omega) h432171972
  by_cases h432421242 : n ≤ 432670650
  · exact covered_432421242 (by omega) h432421242
  by_cases h432670651 : n ≤ 432920109
  · exact covered_432670651 (by omega) h432670651
  exact covered_432920110 (by omega) hhi
