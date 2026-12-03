import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
# Prime windows from 740,750,549 through 751,698,358
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_740750549 {n : ℕ} (hlo : 740750549 ≤ n) (hhi : n ≤ 741076983) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 741076983 [8, 26, 16, 30, 22, 26, 10, 10, 0, 4, 28, 8, 28, 14, 30, 16, 14, 12, 22, 50, 4, 22, 14, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_741076984 {n : ℕ} (hlo : 741076984 ≤ n) (hhi : n ≤ 741403450) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 741403450 [36, 2, 16, 32, 24, 6, 8, 46, 6, 10, 56, 4, 18, 36, 6, 6, 0, 10, 6, 6, 24, 16, 0, 140] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_741403451 {n : ℕ} (hlo : 741403451 ≤ n) (hhi : n ≤ 741729997) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 741729997 [10, 8, 32, 20, 32, 2, 10, 10, 22, 16, 18, 44, 0, 16, 2, 6, 102, 16, 24, 8, 34, 32, 16, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_741729998 {n : ℕ} (hlo : 741729998 ≤ n) (hhi : n ≤ 742056706) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 742056706 [2, 2, 26, 14, 2, 18, 8, 12, 4, 20, 12, 2, 22, 8, 4, 18, 26, 10, 2, 4, 6, 40, 18, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_742056707 {n : ℕ} (hlo : 742056707 ≤ n) (hhi : n ≤ 742383387) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 742383387 [14, 92, 4, 8, 2, 14, 34, 4, 24, 16, 4, 2, 12, 0, 36, 22, 0, 144, 18, 12, 8, 36, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_742383388 {n : ℕ} (hlo : 742383388 ≤ n) (hhi : n ≤ 742710148) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 742710148 [6, 8, 8, 56, 26, 12, 8, 16, 18, 40, 58, 10, 20, 0, 26, 4, 30, 18, 36, 8, 24, 38, 32, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_742710149 {n : ℕ} (hlo : 742710149 ≤ n) (hhi : n ≤ 743037009) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 743037009 [34, 6, 32, 10, 12, 6, 4, 20, 16, 4, 12, 20, 22, 38, 28, 24, 14, 10, 18, 36, 32, 6, 40, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_743037010 {n : ℕ} (hlo : 743037010 ≤ n) (hhi : n ≤ 743363953) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 743363953 [2, 6, 64, 8, 0, 18, 4, 4, 22, 68, 16, 28, 22, 14, 4, 6, 8, 4, 30, 32, 36, 8, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_743363954 {n : ℕ} (hlo : 743363954 ≤ n) (hhi : n ≤ 743690970) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 743690970 [20, 14, 28, 6, 14, 0, 38, 22, 4, 36, 16, 10, 34, 16, 24, 0, 24, 0, 20, 0, 28, 20, 22, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_743690971 {n : ℕ} (hlo : 743690971 ≤ n) (hhi : n ≤ 744018124) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 744018124 [0, 2, 2, 4, 8, 20, 12, 22, 8, 10, 12, 20, 42, 12, 18, 6, 18, 22, 26, 6, 6, 8, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_744018125 {n : ℕ} (hlo : 744018125 ≤ n) (hhi : n ≤ 744345360) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 744345360 [32, 4, 6, 8, 10, 2, 12, 34, 2, 0, 8, 10, 4, 14, 6, 4, 2, 24, 34, 0, 2, 6, 20, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_744345361 {n : ℕ} (hlo : 744345361 ≤ n) (hhi : n ≤ 744672648) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 744672648 [8, 38, 0, 14, 10, 4, 4, 4, 2, 12, 16, 4, 22, 4, 26, 10, 6, 32, 10, 54, 2, 8, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_744672649 {n : ℕ} (hlo : 744672649 ≤ n) (hhi : n ≤ 744999937) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 744999937 [60, 40, 20, 36, 8, 36, 14, 0, 20, 16, 0, 32, 22, 20, 34, 8, 0, 28, 14, 30, 0, 6, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_744999938 {n : ℕ} (hlo : 744999938 ≤ n) (hhi : n ≤ 745327380) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 745327380 [2, 10, 12, 28, 50, 4, 2, 4, 10, 30, 4, 8, 10, 36, 12, 0, 2, 0, 16, 0, 12, 10, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_745327381 {n : ℕ} (hlo : 745327381 ≤ n) (hhi : n ≤ 745654848) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 745654848 [30, 14, 8, 8, 10, 4, 4, 14, 30, 4, 28, 4, 20, 8, 4, 0, 14, 16, 8, 12, 16, 14, 62, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_745654849 {n : ℕ} (hlo : 745654849 ≤ n) (hhi : n ≤ 745982326) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 745982326 [6, 8, 10, 50, 8, 4, 50, 22, 10, 10, 52, 72, 8, 0, 6, 26, 22, 8, 0, 10, 36, 40, 2, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_745982327 {n : ℕ} (hlo : 745982327 ≤ n) (hhi : n ≤ 746309895) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 746309895 [16, 0, 4, 14, 104, 14, 12, 10, 2, 10, 6, 26, 6, 0, 16, 0, 110, 6, 48, 6, 10, 20, 20, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_746309896 {n : ℕ} (hlo : 746309896 ≤ n) (hhi : n ≤ 746637588) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 746637588 [2, 26, 20, 6, 20, 16, 6, 4, 8, 54, 2, 10, 46, 24, 0, 18, 8, 0, 34, 12, 6, 2, 38, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_746637589 {n : ℕ} (hlo : 746637589 ≤ n) (hhi : n ≤ 746965314) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 746965314 [24, 38, 40, 30, 32, 18, 2, 24, 46, 10, 28, 4, 32, 0, 14, 6, 10, 8, 10, 18, 14, 8, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_746965315 {n : ℕ} (hlo : 746965315 ≤ n) (hhi : n ≤ 747293109) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 747293109 [0, 38, 46, 20, 6, 4, 18, 8, 10, 18, 2, 42, 4, 28, 30, 42, 0, 12, 20, 42, 28, 10, 12, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_747293110 {n : ℕ} (hlo : 747293110 ≤ n) (hhi : n ≤ 747620973) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 747620973 [32, 8, 14, 8, 0, 30, 20, 16, 36, 14, 22, 10, 18, 4, 12, 0, 8, 118, 6, 8, 10, 28, 24, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_747620974 {n : ℕ} (hlo : 747620974 ≤ n) (hhi : n ≤ 747948876) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 747948876 [0, 50, 52, 0, 68, 12, 2, 34, 30, 4, 26, 0, 2, 2, 22, 12, 50, 16, 20, 16, 60, 14, 22, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_747948877 {n : ℕ} (hlo : 747948877 ≤ n) (hhi : n ≤ 748276894) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 748276894 [30, 4, 48, 10, 0, 36, 40, 38, 12, 16, 8, 4, 0, 16, 18, 14, 12, 30, 4, 0, 2, 18, 40, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_748276895 {n : ℕ} (hlo : 748276895 ≤ n) (hhi : n ≤ 748605022) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 748605022 [20, 2, 8, 20, 20, 0, 20, 16, 36, 2, 0, 26, 16, 38, 4, 8, 22, 0, 18, 8, 10, 26, 4, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_748605023 {n : ℕ} (hlo : 748605023 ≤ n) (hhi : n ≤ 748933270) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 748933270 [8, 2, 22, 0, 28, 10, 2, 4, 16, 42, 2, 4, 4, 14, 18, 10, 6, 6, 0, 0, 24, 32, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_748933271 {n : ℕ} (hlo : 748933271 ≤ n) (hhi : n ≤ 749261551) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 749261551 [8, 52, 24, 20, 46, 2, 0, 8, 12, 28, 20, 0, 26, 2, 0, 30, 4, 0, 0, 2, 24, 12, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_749261552 {n : ℕ} (hlo : 749261552 ≤ n) (hhi : n ≤ 749589889) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 749589889 [10, 14, 8, 26, 12, 12, 26, 16, 90, 22, 10, 14, 10, 2, 48, 4, 14, 16, 8, 0, 0, 2, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_749589890 {n : ℕ} (hlo : 749589890 ≤ n) (hhi : n ≤ 749918338) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 749918338 [2, 10, 8, 8, 20, 46, 8, 6, 8, 24, 4, 26, 18, 0, 12, 0, 30, 12, 0, 10, 26, 2, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_749918339 {n : ℕ} (hlo : 749918339 ≤ n) (hhi : n ≤ 750246759) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 750246759 [4, 32, 32, 14, 2, 4, 16, 14, 52, 24, 22, 2, 4, 0, 0, 2, 40, 44, 34, 56, 16, 34, 42, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_750246760 {n : ℕ} (hlo : 750246760 ≤ n) (hhi : n ≤ 750575289) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 750575289 [36, 2, 2, 22, 2, 14, 60, 20, 4, 52, 16, 4, 36, 12, 6, 10, 6, 18, 0, 18, 26, 30, 4, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_750575290 {n : ℕ} (hlo : 750575290 ≤ n) (hhi : n ≤ 750903928) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 750903928 [18, 20, 20, 2, 28, 4, 32, 4, 10, 22, 10, 22, 6, 6, 4, 2, 52, 0, 24, 18, 0, 10, 2, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_750903929 {n : ℕ} (hlo : 750903929 ≤ n) (hhi : n ≤ 751232550) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 751232550 [14, 74, 4, 6, 26, 6, 62, 36, 10, 14, 46, 4, 6, 30, 0, 28, 14, 60, 10, 24, 18, 16, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_751232551 {n : ℕ} (hlo : 751232551 ≤ n) (hhi : n ≤ 751561372) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 751561372 [0, 10, 0, 4, 0, 6, 2, 4, 6, 38, 0, 64, 20, 18, 20, 4, 0, 12, 0, 0, 24, 2, 28, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_751561373 {n : ℕ} (hlo : 751561373 ≤ n) (hhi : n ≤ 751698358) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 751698358 [4, 20, 30, 10, 72, 22, 6, 2, 4, 30] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro n hlo hhi
  by_cases h740750549 : n ≤ 741076983
  · exact covered_740750549 (by omega) h740750549
  by_cases h741076984 : n ≤ 741403450
  · exact covered_741076984 (by omega) h741076984
  by_cases h741403451 : n ≤ 741729997
  · exact covered_741403451 (by omega) h741403451
  by_cases h741729998 : n ≤ 742056706
  · exact covered_741729998 (by omega) h741729998
  by_cases h742056707 : n ≤ 742383387
  · exact covered_742056707 (by omega) h742056707
  by_cases h742383388 : n ≤ 742710148
  · exact covered_742383388 (by omega) h742383388
  by_cases h742710149 : n ≤ 743037009
  · exact covered_742710149 (by omega) h742710149
  by_cases h743037010 : n ≤ 743363953
  · exact covered_743037010 (by omega) h743037010
  by_cases h743363954 : n ≤ 743690970
  · exact covered_743363954 (by omega) h743363954
  by_cases h743690971 : n ≤ 744018124
  · exact covered_743690971 (by omega) h743690971
  by_cases h744018125 : n ≤ 744345360
  · exact covered_744018125 (by omega) h744018125
  by_cases h744345361 : n ≤ 744672648
  · exact covered_744345361 (by omega) h744345361
  by_cases h744672649 : n ≤ 744999937
  · exact covered_744672649 (by omega) h744672649
  by_cases h744999938 : n ≤ 745327380
  · exact covered_744999938 (by omega) h744999938
  by_cases h745327381 : n ≤ 745654848
  · exact covered_745327381 (by omega) h745327381
  by_cases h745654849 : n ≤ 745982326
  · exact covered_745654849 (by omega) h745654849
  by_cases h745982327 : n ≤ 746309895
  · exact covered_745982327 (by omega) h745982327
  by_cases h746309896 : n ≤ 746637588
  · exact covered_746309896 (by omega) h746309896
  by_cases h746637589 : n ≤ 746965314
  · exact covered_746637589 (by omega) h746637589
  by_cases h746965315 : n ≤ 747293109
  · exact covered_746965315 (by omega) h746965315
  by_cases h747293110 : n ≤ 747620973
  · exact covered_747293110 (by omega) h747293110
  by_cases h747620974 : n ≤ 747948876
  · exact covered_747620974 (by omega) h747620974
  by_cases h747948877 : n ≤ 748276894
  · exact covered_747948877 (by omega) h747948877
  by_cases h748276895 : n ≤ 748605022
  · exact covered_748276895 (by omega) h748276895
  by_cases h748605023 : n ≤ 748933270
  · exact covered_748605023 (by omega) h748605023
  by_cases h748933271 : n ≤ 749261551
  · exact covered_748933271 (by omega) h748933271
  by_cases h749261552 : n ≤ 749589889
  · exact covered_749261552 (by omega) h749261552
  by_cases h749589890 : n ≤ 749918338
  · exact covered_749589890 (by omega) h749589890
  by_cases h749918339 : n ≤ 750246759
  · exact covered_749918339 (by omega) h749918339
  by_cases h750246760 : n ≤ 750575289
  · exact covered_750246760 (by omega) h750246760
  by_cases h750575290 : n ≤ 750903928
  · exact covered_750575290 (by omega) h750575290
  by_cases h750903929 : n ≤ 751232550
  · exact covered_750903929 (by omega) h750903929
  by_cases h751232551 : n ≤ 751561372
  · exact covered_751232551 (by omega) h751232551
  exact covered_751561373 (by omega) hhi
