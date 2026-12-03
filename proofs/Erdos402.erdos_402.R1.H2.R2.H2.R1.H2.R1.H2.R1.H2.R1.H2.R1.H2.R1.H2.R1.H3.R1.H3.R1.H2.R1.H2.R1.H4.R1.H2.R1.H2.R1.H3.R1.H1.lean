import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-!
# Prime windows from 433,024,079 through 441,392,326
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_433024079 {n : ℕ} (hlo : 433024079 ≤ n) (hhi : n ≤ 433273653) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 433273653 [34, 20, 0, 36, 8, 16, 34, 22, 12, 2, 46, 0, 2, 22, 6, 0, 0, 8, 6, 6, 16, 36, 8, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_433273654 {n : ℕ} (hlo : 433273654 ≤ n) (hhi : n ≤ 433523296) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 433523296 [8, 44, 26, 10, 4, 2, 0, 2, 0, 40, 8, 0, 2, 70, 48, 6, 6, 14, 34, 4, 8, 14, 8, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_433523297 {n : ℕ} (hlo : 433523297 ≤ n) (hhi : n ≤ 433772997) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 433772997 [2, 20, 34, 16, 20, 16, 12, 8, 10, 0, 40, 70, 14, 16, 38, 0, 16, 2, 12, 0, 16, 6, 28, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_433772998 {n : ℕ} (hlo : 433772998 ≤ n) (hhi : n ≤ 434022793) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 434022793 [26, 8, 18, 42, 16, 4, 16, 4, 26, 0, 32, 8, 4, 2, 0, 22, 6, 0, 6, 28, 36, 26, 32, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_434022794 {n : ℕ} (hlo : 434022794 ≤ n) (hhi : n ≤ 434272596) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 434272596 [14, 8, 70, 2, 6, 32, 6, 14, 42, 50, 18, 6, 10, 12, 2, 4, 2, 24, 48, 8, 32, 26, 48, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_434272597 {n : ℕ} (hlo : 434272597 ≤ n) (hhi : n ≤ 434522536) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 434522536 [0, 22, 12, 24, 56, 4, 4, 0, 2, 6, 8, 12, 60, 2, 16, 12, 26, 18, 0, 0, 2, 10, 68, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_434522537 {n : ℕ} (hlo : 434522537 ≤ n) (hhi : n ≤ 434772511) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 434772511 [4, 8, 12, 16, 22, 0, 22, 20, 6, 22, 28, 18, 82, 6, 36, 54, 12, 32, 18, 0, 2, 8, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_434772512 {n : ℕ} (hlo : 434772512 ≤ n) (hhi : n ≤ 435022552) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 435022552 [16, 20, 2, 74, 0, 28, 40, 4, 4, 14, 10, 0, 48, 0, 36, 0, 20, 28, 30, 34, 2, 2, 14, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_435022553 {n : ℕ} (hlo : 435022553 ≤ n) (hhi : n ≤ 435272743) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 435272743 [2, 4, 14, 8, 24, 2, 0, 10, 28, 10, 2, 0, 20, 6, 16, 2, 4, 6, 50, 30, 8, 2, 22, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_435272744 {n : ℕ} (hlo : 435272744 ≤ n) (hhi : n ≤ 435522933) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 435522933 [8, 16, 14, 2, 10, 10, 10, 12, 8, 18, 56, 56, 22, 24, 26, 10, 0, 24, 2, 62, 36, 8, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_435522934 {n : ℕ} (hlo : 435522934 ≤ n) (hhi : n ≤ 435773266) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 435773266 [0, 28, 2, 20, 10, 6, 2, 10, 22, 18, 8, 20, 24, 16, 0, 0, 12, 24, 2, 24, 40, 6, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_435773267 {n : ℕ} (hlo : 435773267 ≤ n) (hhi : n ≤ 436023640) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 436023640 [10, 0, 4, 2, 4, 10, 16, 36, 8, 4, 24, 18, 52, 32, 0, 0, 16, 32, 10, 52, 24, 2, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_436023641 {n : ℕ} (hlo : 436023641 ≤ n) (hhi : n ≤ 436274047) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 436274047 [2, 10, 14, 64, 10, 4, 14, 40, 0, 22, 8, 42, 8, 40, 0, 2, 30, 12, 30, 42, 14, 28, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_436274048 {n : ℕ} (hlo : 436274048 ≤ n) (hhi : n ≤ 436524483) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 436524483 [22, 74, 26, 20, 0, 16, 26, 10, 28, 52, 4, 6, 0, 0, 18, 26, 46, 0, 6, 4, 54, 28, 26, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_436524484 {n : ℕ} (hlo : 436524484 ≤ n) (hhi : n ≤ 436775043) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 436775043 [20, 2, 12, 18, 52, 20, 6, 4, 20, 4, 12, 30, 0, 16, 60, 8, 24, 4, 18, 14, 20, 14, 2, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_436775044 {n : ℕ} (hlo : 436775044 ≤ n) (hhi : n ≤ 437025723) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 437025723 [24, 14, 10, 4, 20, 22, 10, 4, 10, 0, 82, 6, 6, 16, 0, 18, 2, 6, 12, 8, 0, 10, 12, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_437025724 {n : ℕ} (hlo : 437025724 ≤ n) (hhi : n ≤ 437276377) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 437276377 [8, 8, 20, 4, 68, 22, 22, 10, 48, 8, 12, 24, 16, 24, 6, 14, 12, 16, 38, 8, 12, 2, 110, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_437276378 {n : ℕ} (hlo : 437276378 ≤ n) (hhi : n ≤ 437527117) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 437527117 [28, 6, 26, 12, 4, 2, 16, 18, 4, 14, 0, 24, 12, 30, 18, 4, 12, 86, 36, 26, 60, 34, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_437527118 {n : ℕ} (hlo : 437527118 ≤ n) (hhi : n ≤ 437777877) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 437777877 [2, 4, 56, 20, 10, 10, 12, 38, 0, 92, 28, 8, 22, 72, 36, 24, 6, 12, 42, 14, 26, 8, 44, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_437777878 {n : ℕ} (hlo : 437777878 ≤ n) (hhi : n ≤ 438028749) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 438028749 [6, 14, 34, 64, 46, 10, 20, 40, 34, 24, 10, 4, 12, 48, 0, 2, 12, 30, 16, 2, 4, 6, 46, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_438028750 {n : ℕ} (hlo : 438028750 ≤ n) (hhi : n ≤ 438279787) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 438279787 [0, 10, 0, 0, 16, 2, 0, 28, 8, 6, 34, 6, 72, 28, 12, 0, 6, 6, 24, 2, 8, 20, 16, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_438279788 {n : ℕ} (hlo : 438279788 ≤ n) (hhi : n ≤ 438530887) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 438530887 [2, 16, 36, 30, 20, 0, 4, 16, 8, 4, 22, 0, 0, 32, 22, 20, 18, 10, 2, 2, 18, 14, 34, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_438530888 {n : ℕ} (hlo : 438530888 ≤ n) (hhi : n ≤ 438782049) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 438782049 [22, 18, 46, 26, 18, 14, 0, 4, 14, 24, 2, 0, 2, 16, 0, 18, 6, 2, 10, 16, 20, 24, 56, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_438782050 {n : ℕ} (hlo : 438782050 ≤ n) (hhi : n ≤ 439033318) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 439033318 [30, 28, 8, 40, 8, 18, 10, 4, 8, 12, 20, 0, 30, 14, 16, 2, 0, 0, 0, 24, 8, 10, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_439033319 {n : ℕ} (hlo : 439033319 ≤ n) (hhi : n ≤ 439284678) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 439284678 [4, 8, 6, 12, 20, 10, 0, 4, 4, 2, 30, 10, 8, 58, 6, 0, 0, 20, 6, 6, 14, 2, 28, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_439284679 {n : ℕ} (hlo : 439284679 ≤ n) (hhi : n ≤ 439536066) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 439536066 [30, 4, 14, 4, 20, 0, 14, 18, 4, 26, 18, 42, 34, 20, 10, 38, 0, 16, 2, 8, 2, 6, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_439536067 {n : ℕ} (hlo : 439536067 ≤ n) (hhi : n ≤ 439787511) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 439787511 [14, 12, 2, 58, 12, 44, 4, 0, 4, 14, 16, 2, 0, 0, 0, 0, 4, 26, 0, 92, 18, 32, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_439787512 {n : ℕ} (hlo : 439787512 ≤ n) (hhi : n ≤ 440039068) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 440039068 [0, 2, 2, 0, 20, 6, 10, 14, 24, 26, 6, 54, 0, 4, 14, 0, 40, 8, 10, 4, 18, 16, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_440039069 {n : ℕ} (hlo : 440039069 ≤ n) (hhi : n ≤ 440290677) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 440290677 [80, 22, 38, 4, 8, 0, 14, 10, 0, 4, 14, 2, 24, 10, 2, 12, 4, 6, 12, 26, 2, 14, 8, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_440290678 {n : ℕ} (hlo : 440290678 ≤ n) (hhi : n ≤ 440542299) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 440542299 [6, 14, 82, 8, 18, 26, 40, 0, 4, 26, 16, 32, 16, 38, 0, 6, 24, 52, 0, 8, 10, 2, 14, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_440542300 {n : ℕ} (hlo : 440542300 ≤ n) (hhi : n ≤ 440794111) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 440794111 [6, 2, 20, 6, 22, 10, 2, 4, 6, 2, 4, 6, 14, 6, 10, 6, 20, 28, 0, 10, 6, 4, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_440794112 {n : ℕ} (hlo : 440794112 ≤ n) (hhi : n ≤ 441045915) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 441045915 [2, 4, 62, 2, 52, 64, 0, 2, 16, 0, 2, 2, 12, 0, 16, 24, 12, 0, 14, 24, 40, 2, 2, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_441045916 {n : ℕ} (hlo : 441045916 ≤ n) (hhi : n ≤ 441297859) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 441297859 [8, 2, 8, 14, 28, 0, 8, 16, 6, 32, 34, 0, 0, 0, 2, 42, 4, 2, 6, 2, 8, 6, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_441297860 {n : ℕ} (hlo : 441297860 ≤ n) (hhi : n ≤ 441392326) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 441392326 [2, 44, 20, 16, 6, 10, 14, 12, 28] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hlo hhi
  by_cases h433024079 : n ≤ 433273653
  · exact covered_433024079 (by omega) h433024079
  by_cases h433273654 : n ≤ 433523296
  · exact covered_433273654 (by omega) h433273654
  by_cases h433523297 : n ≤ 433772997
  · exact covered_433523297 (by omega) h433523297
  by_cases h433772998 : n ≤ 434022793
  · exact covered_433772998 (by omega) h433772998
  by_cases h434022794 : n ≤ 434272596
  · exact covered_434022794 (by omega) h434022794
  by_cases h434272597 : n ≤ 434522536
  · exact covered_434272597 (by omega) h434272597
  by_cases h434522537 : n ≤ 434772511
  · exact covered_434522537 (by omega) h434522537
  by_cases h434772512 : n ≤ 435022552
  · exact covered_434772512 (by omega) h434772512
  by_cases h435022553 : n ≤ 435272743
  · exact covered_435022553 (by omega) h435022553
  by_cases h435272744 : n ≤ 435522933
  · exact covered_435272744 (by omega) h435272744
  by_cases h435522934 : n ≤ 435773266
  · exact covered_435522934 (by omega) h435522934
  by_cases h435773267 : n ≤ 436023640
  · exact covered_435773267 (by omega) h435773267
  by_cases h436023641 : n ≤ 436274047
  · exact covered_436023641 (by omega) h436023641
  by_cases h436274048 : n ≤ 436524483
  · exact covered_436274048 (by omega) h436274048
  by_cases h436524484 : n ≤ 436775043
  · exact covered_436524484 (by omega) h436524484
  by_cases h436775044 : n ≤ 437025723
  · exact covered_436775044 (by omega) h436775044
  by_cases h437025724 : n ≤ 437276377
  · exact covered_437025724 (by omega) h437025724
  by_cases h437276378 : n ≤ 437527117
  · exact covered_437276378 (by omega) h437276378
  by_cases h437527118 : n ≤ 437777877
  · exact covered_437527118 (by omega) h437527118
  by_cases h437777878 : n ≤ 438028749
  · exact covered_437777878 (by omega) h437777878
  by_cases h438028750 : n ≤ 438279787
  · exact covered_438028750 (by omega) h438028750
  by_cases h438279788 : n ≤ 438530887
  · exact covered_438279788 (by omega) h438279788
  by_cases h438530888 : n ≤ 438782049
  · exact covered_438530888 (by omega) h438530888
  by_cases h438782050 : n ≤ 439033318
  · exact covered_438782050 (by omega) h438782050
  by_cases h439033319 : n ≤ 439284678
  · exact covered_439033319 (by omega) h439033319
  by_cases h439284679 : n ≤ 439536066
  · exact covered_439284679 (by omega) h439284679
  by_cases h439536067 : n ≤ 439787511
  · exact covered_439536067 (by omega) h439536067
  by_cases h439787512 : n ≤ 440039068
  · exact covered_439787512 (by omega) h439787512
  by_cases h440039069 : n ≤ 440290677
  · exact covered_440039069 (by omega) h440039069
  by_cases h440290678 : n ≤ 440542299
  · exact covered_440290678 (by omega) h440290678
  by_cases h440542300 : n ≤ 440794111
  · exact covered_440542300 (by omega) h440542300
  by_cases h440794112 : n ≤ 441045915
  · exact covered_440794112 (by omega) h440794112
  by_cases h441045916 : n ≤ 441297859
  · exact covered_441045916 (by omega) h441045916
  exact covered_441297860 (by omega) hhi
