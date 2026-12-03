import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1

/-!
# Prime windows from 656,126,719 through 666,418,717
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_656126719 {n : ℕ} (hlo : 656126719 ≤ n) (hhi : n ≤ 656433846) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 656433846 [20, 6, 32, 14, 0, 40, 26, 46, 12, 70, 64, 70, 0, 10, 48, 20, 0, 4, 8, 0, 68, 38, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_656433847 {n : ℕ} (hlo : 656433847 ≤ n) (hhi : n ≤ 656741112) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 656741112 [30, 16, 8, 72, 10, 4, 42, 2, 4, 58, 4, 0, 0, 4, 32, 6, 40, 24, 14, 10, 50, 8, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_656741113 {n : ℕ} (hlo : 656741113 ≤ n) (hhi : n ≤ 657048466) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 657048466 [78, 2, 2, 8, 10, 0, 8, 0, 44, 16, 0, 14, 42, 0, 0, 0, 48, 66, 54, 26, 0, 2, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_657048467 {n : ℕ} (hlo : 657048467 ≤ n) (hhi : n ≤ 657355903) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 657355903 [26, 10, 24, 8, 30, 2, 0, 10, 22, 20, 48, 62, 2, 6, 4, 8, 10, 8, 18, 18, 18, 32, 8, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_657355904 {n : ℕ} (hlo : 657355904 ≤ n) (hhi : n ≤ 657663457) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 657663457 [14, 4, 8, 20, 14, 10, 4, 18, 16, 8, 36, 8, 56, 18, 10, 26, 0, 18, 10, 6, 4, 2, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_657663458 {n : ℕ} (hlo : 657663458 ≤ n) (hhi : n ≤ 657971007) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 657971007 [4, 66, 20, 4, 56, 0, 14, 10, 28, 12, 8, 102, 6, 6, 54, 0, 0, 10, 6, 18, 22, 8, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_657971008 {n : ℕ} (hlo : 657971008 ≤ n) (hhi : n ≤ 658278723) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 658278723 [18, 2, 28, 6, 22, 12, 16, 10, 10, 20, 6, 20, 0, 2, 12, 54, 6, 4, 0, 0, 28, 8, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_658278724 {n : ℕ} (hlo : 658278724 ≤ n) (hhi : n ≤ 658586470) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 658586470 [8, 0, 2, 2, 28, 4, 30, 44, 34, 10, 36, 16, 0, 4, 6, 24, 42, 14, 22, 0, 2, 34, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_658586471 {n : ℕ} (hlo : 658586471 ≤ n) (hhi : n ≤ 658894309) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 658894309 [8, 20, 10, 2, 8, 30, 4, 8, 0, 2, 4, 18, 6, 10, 14, 0, 46, 0, 20, 24, 30, 2, 2, 68] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_658894310 {n : ℕ} (hlo : 658894310 ≤ n) (hhi : n ≤ 659202186) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 659202186 [32, 14, 10, 0, 16, 18, 4, 2, 4, 70, 34, 18, 10, 12, 0, 30, 0, 12, 38, 22, 10, 14, 14, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_659202187 {n : ℕ} (hlo : 659202187 ≤ n) (hhi : n ≤ 659510100) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 659510100 [2, 14, 0, 8, 84, 10, 40, 8, 22, 22, 16, 0, 12, 40, 0, 0, 26, 40, 24, 6, 4, 44, 26, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_659510101 {n : ℕ} (hlo : 659510101 ≤ n) (hhi : n ≤ 659818053) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 659818053 [0, 14, 2, 22, 2, 12, 64, 14, 4, 54, 46, 64, 4, 48, 6, 14, 0, 18, 6, 4, 20, 58, 26, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_659818054 {n : ℕ} (hlo : 659818054 ≤ n) (hhi : n ≤ 660126127) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 660126127 [0, 14, 26, 8, 0, 10, 2, 28, 40, 0, 16, 14, 18, 0, 62, 52, 2, 52, 24, 20, 30, 4, 6, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_660126128 {n : ℕ} (hlo : 660126128 ≤ n) (hhi : n ≤ 660434274) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 660434274 [26, 10, 24, 16, 44, 6, 22, 2, 6, 64, 22, 2, 0, 18, 20, 12, 34, 36, 14, 0, 30, 14, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_660434275 {n : ℕ} (hlo : 660434275 ≤ n) (hhi : n ≤ 660742483) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 660742483 [18, 2, 8, 4, 16, 2, 22, 18, 10, 4, 26, 54, 4, 54, 2, 28, 42, 32, 0, 10, 4, 20, 26, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_660742484 {n : ℕ} (hlo : 660742484 ≤ n) (hhi : n ≤ 661050717) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 661050717 [16, 30, 14, 8, 4, 16, 28, 12, 4, 38, 24, 34, 28, 0, 24, 20, 40, 56, 24, 12, 0, 20, 64, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_661050718 {n : ℕ} (hlo : 661050718 ≤ n) (hhi : n ≤ 661359069) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 661359069 [14, 0, 8, 52, 10, 2, 36, 8, 0, 8, 10, 22, 30, 6, 12, 26, 28, 14, 70, 18, 2, 22, 50, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_661359070 {n : ℕ} (hlo : 661359070 ≤ n) (hhi : n ≤ 661667610) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 661667610 [0, 16, 0, 4, 16, 14, 0, 2, 0, 2, 0, 46, 16, 20, 10, 8, 6, 4, 12, 12, 8, 8, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_661667611 {n : ℕ} (hlo : 661667611 ≤ n) (hhi : n ≤ 661976136) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 661976136 [2, 0, 34, 66, 4, 12, 2, 0, 2, 18, 64, 8, 14, 4, 36, 14, 10, 2, 16, 0, 20, 50, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_661976137 {n : ℕ} (hlo : 661976137 ≤ n) (hhi : n ≤ 662284668) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 662284668 [12, 4, 26, 14, 16, 8, 10, 0, 4, 34, 80, 18, 0, 12, 12, 58, 20, 12, 48, 52, 70, 14, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_662284669 {n : ℕ} (hlo : 662284669 ≤ n) (hhi : n ≤ 662593126) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 662593126 [60, 2, 154, 12, 24, 16, 32, 48, 70, 2, 24, 46, 6, 10, 32, 10, 8, 96, 30, 60, 2, 78, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_662593127 {n : ℕ} (hlo : 662593127 ≤ n) (hhi : n ≤ 662901835) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 662901835 [10, 26, 2, 2, 16, 2, 12, 34, 8, 40, 6, 14, 48, 14, 34, 8, 36, 4, 6, 26, 2, 14, 32, 72] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_662901836 {n : ℕ} (hlo : 662901836 ≤ n) (hhi : n ≤ 663210673) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 663210673 [34, 2, 8, 2, 10, 28, 2, 12, 28, 10, 26, 10, 12, 12, 8, 18, 0, 12, 6, 12, 36, 32, 14, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_663210674 {n : ℕ} (hlo : 663210674 ≤ n) (hhi : n ≤ 663519550) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 663519550 [10, 0, 4, 18, 12, 16, 64, 26, 6, 8, 0, 34, 0, 42, 24, 28, 6, 14, 10, 20, 8, 44, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_663519551 {n : ℕ} (hlo : 663519551 ≤ n) (hhi : n ≤ 663828573) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 663828573 [2, 62, 20, 8, 10, 6, 22, 2, 16, 6, 4, 10, 4, 0, 0, 8, 4, 44, 4, 0, 2, 16, 14, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_663828574 {n : ℕ} (hlo : 663828574 ≤ n) (hhi : n ≤ 664137502) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 664137502 [0, 152, 20, 14, 10, 28, 46, 106, 6, 14, 22, 34, 6, 18, 0, 20, 10, 6, 0, 30, 20, 20, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_664137503 {n : ℕ} (hlo : 664137503 ≤ n) (hhi : n ≤ 664446573) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 664446573 [16, 2, 68, 6, 0, 16, 8, 28, 4, 4, 24, 10, 4, 24, 38, 36, 6, 16, 12, 62, 12, 2, 16, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_664446574 {n : ℕ} (hlo : 664446574 ≤ n) (hhi : n ≤ 664755766) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 664755766 [14, 24, 2, 2, 10, 0, 40, 20, 10, 6, 10, 10, 4, 6, 0, 2, 28, 56, 18, 22, 8, 2, 44, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_664755767 {n : ℕ} (hlo : 664755767 ≤ n) (hhi : n ≤ 665065060) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 665065060 [10, 18, 2, 4, 28, 4, 20, 10, 10, 6, 8, 0, 12, 40, 2, 4, 24, 18, 8, 0, 18, 8, 50, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_665065061 {n : ℕ} (hlo : 665065061 ≤ n) (hhi : n ≤ 665374357) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 665374357 [10, 14, 24, 10, 26, 30, 20, 4, 24, 8, 24, 26, 68, 6, 22, 0, 18, 20, 22, 0, 2, 46, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_665374358 {n : ℕ} (hlo : 665374358 ≤ n) (hhi : n ≤ 665683669) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 665683669 [14, 28, 6, 22, 44, 6, 10, 52, 8, 18, 58, 14, 36, 0, 18, 14, 60, 10, 2, 30, 50, 48, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_665683670 {n : ℕ} (hlo : 665683670 ≤ n) (hhi : n ≤ 665993128) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 665993128 [20, 4, 8, 0, 4, 36, 4, 14, 34, 12, 14, 16, 6, 20, 46, 0, 18, 14, 18, 0, 48, 22, 14, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_665993129 {n : ℕ} (hlo : 665993129 ≤ n) (hhi : n ≤ 666302622) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 666302622 [20, 32, 38, 4, 10, 4, 20, 24, 26, 24, 8, 18, 24, 64, 0, 0, 42, 2, 52, 14, 18, 4, 8, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_666302623 {n : ℕ} (hlo : 666302623 ≤ n) (hhi : n ≤ 666418717) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 666418717 [2, 6, 26, 2, 0, 16, 34, 38, 24] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro n hlo hhi
  by_cases h656126719 : n ≤ 656433846
  · exact covered_656126719 (by omega) h656126719
  by_cases h656433847 : n ≤ 656741112
  · exact covered_656433847 (by omega) h656433847
  by_cases h656741113 : n ≤ 657048466
  · exact covered_656741113 (by omega) h656741113
  by_cases h657048467 : n ≤ 657355903
  · exact covered_657048467 (by omega) h657048467
  by_cases h657355904 : n ≤ 657663457
  · exact covered_657355904 (by omega) h657355904
  by_cases h657663458 : n ≤ 657971007
  · exact covered_657663458 (by omega) h657663458
  by_cases h657971008 : n ≤ 658278723
  · exact covered_657971008 (by omega) h657971008
  by_cases h658278724 : n ≤ 658586470
  · exact covered_658278724 (by omega) h658278724
  by_cases h658586471 : n ≤ 658894309
  · exact covered_658586471 (by omega) h658586471
  by_cases h658894310 : n ≤ 659202186
  · exact covered_658894310 (by omega) h658894310
  by_cases h659202187 : n ≤ 659510100
  · exact covered_659202187 (by omega) h659202187
  by_cases h659510101 : n ≤ 659818053
  · exact covered_659510101 (by omega) h659510101
  by_cases h659818054 : n ≤ 660126127
  · exact covered_659818054 (by omega) h659818054
  by_cases h660126128 : n ≤ 660434274
  · exact covered_660126128 (by omega) h660126128
  by_cases h660434275 : n ≤ 660742483
  · exact covered_660434275 (by omega) h660434275
  by_cases h660742484 : n ≤ 661050717
  · exact covered_660742484 (by omega) h660742484
  by_cases h661050718 : n ≤ 661359069
  · exact covered_661050718 (by omega) h661050718
  by_cases h661359070 : n ≤ 661667610
  · exact covered_661359070 (by omega) h661359070
  by_cases h661667611 : n ≤ 661976136
  · exact covered_661667611 (by omega) h661667611
  by_cases h661976137 : n ≤ 662284668
  · exact covered_661976137 (by omega) h661976137
  by_cases h662284669 : n ≤ 662593126
  · exact covered_662284669 (by omega) h662284669
  by_cases h662593127 : n ≤ 662901835
  · exact covered_662593127 (by omega) h662593127
  by_cases h662901836 : n ≤ 663210673
  · exact covered_662901836 (by omega) h662901836
  by_cases h663210674 : n ≤ 663519550
  · exact covered_663210674 (by omega) h663210674
  by_cases h663519551 : n ≤ 663828573
  · exact covered_663519551 (by omega) h663519551
  by_cases h663828574 : n ≤ 664137502
  · exact covered_663828574 (by omega) h663828574
  by_cases h664137503 : n ≤ 664446573
  · exact covered_664137503 (by omega) h664137503
  by_cases h664446574 : n ≤ 664755766
  · exact covered_664446574 (by omega) h664446574
  by_cases h664755767 : n ≤ 665065060
  · exact covered_664755767 (by omega) h664755767
  by_cases h665065061 : n ≤ 665374357
  · exact covered_665065061 (by omega) h665065061
  by_cases h665374358 : n ≤ 665683669
  · exact covered_665374358 (by omega) h665374358
  by_cases h665683670 : n ≤ 665993128
  · exact covered_665683670 (by omega) h665683670
  by_cases h665993129 : n ≤ 666302622
  · exact covered_665993129 (by omega) h665993129
  exact covered_666302623 (by omega) hhi
