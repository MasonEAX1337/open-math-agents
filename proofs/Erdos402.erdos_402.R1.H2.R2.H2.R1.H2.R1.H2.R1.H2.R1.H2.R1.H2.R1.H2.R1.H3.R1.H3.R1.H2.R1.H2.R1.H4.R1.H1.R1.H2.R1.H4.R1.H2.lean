import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

/-!
# Prime windows from 207,436,313 through 213,245,538
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_207436313 {n : ℕ} (hlo : 207436313 ≤ n) (hhi : n ≤ 207608984) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 207608984 [4, 34, 16, 4, 4, 12, 10, 6, 12, 2, 16, 20, 16, 80, 16, 48, 22, 26, 6, 10, 8, 2, 28, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_207608985 {n : ℕ} (hlo : 207608985 ≤ n) (hhi : n ≤ 207781763) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 207781763 [42, 46, 4, 4, 20, 6, 0, 12, 6, 20, 4, 0, 32, 24, 20, 10, 0, 16, 2, 2, 14, 28, 10, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_207781764 {n : ℕ} (hlo : 207781764 ≤ n) (hhi : n ≤ 207954535) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 207954535 [24, 26, 10, 16, 18, 6, 96, 12, 12, 40, 72, 2, 18, 6, 34, 12, 38, 4, 18, 10, 2, 10, 14, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_207954536 {n : ℕ} (hlo : 207954536 ≤ n) (hhi : n ≤ 208127309) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 208127309 [52, 22, 40, 4, 28, 40, 0, 18, 0, 18, 42, 50, 48, 12, 20, 22, 0, 14, 38, 16, 2, 94, 16, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_208127310 {n : ℕ} (hlo : 208127310 ≤ n) (hhi : n ≤ 208300213) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 208300213 [72, 26, 24, 22, 26, 20, 12, 10, 0, 8, 0, 0, 4, 10, 38, 36, 58, 8, 2, 66, 26, 12, 38, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_208300214 {n : ℕ} (hlo : 208300214 ≤ n) (hhi : n ≤ 208473280) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 208473280 [38, 10, 0, 2, 10, 32, 4, 8, 16, 2, 16, 38, 16, 4, 38, 24, 8, 22, 0, 32, 14, 0, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_208473281 {n : ℕ} (hlo : 208473281 ≤ n) (hhi : n ≤ 208646336) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 208646336 [62, 46, 0, 34, 28, 36, 10, 50, 12, 16, 20, 4, 20, 14, 14, 6, 10, 66, 2, 22, 24, 0, 4, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_208646337 {n : ℕ} (hlo : 208646337 ≤ n) (hhi : n ≤ 208819570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 208819570 [12, 4, 2, 16, 24, 70, 6, 6, 12, 18, 14, 0, 24, 2, 2, 20, 0, 10, 20, 6, 10, 22, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_208819571 {n : ℕ} (hlo : 208819571 ≤ n) (hhi : n ≤ 208992910) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 208992910 [2, 10, 4, 0, 22, 12, 10, 18, 18, 6, 14, 34, 0, 4, 2, 2, 0, 46, 14, 14, 0, 4, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_208992911 {n : ℕ} (hlo : 208992911 ≤ n) (hhi : n ≤ 209166302) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 209166302 [10, 10, 38, 0, 26, 0, 0, 2, 0, 16, 0, 20, 12, 0, 16, 30, 8, 14, 4, 18, 34, 8, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_209166303 {n : ℕ} (hlo : 209166303 ≤ n) (hhi : n ≤ 209339698) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 209339698 [4, 12, 16, 38, 40, 20, 12, 6, 10, 24, 6, 8, 0, 38, 48, 10, 18, 2, 32, 28, 30, 10, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_209339699 {n : ℕ} (hlo : 209339699 ≤ n) (hhi : n ≤ 209513134) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 209513134 [64, 14, 12, 64, 10, 22, 14, 0, 46, 2, 18, 22, 36, 44, 4, 26, 0, 4, 32, 8, 2, 4, 2, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_209513135 {n : ℕ} (hlo : 209513135 ≤ n) (hhi : n ≤ 209686646) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 209686646 [58, 34, 26, 0, 22, 12, 0, 4, 2, 54, 16, 32, 28, 10, 12, 8, 38, 8, 20, 4, 8, 10, 62, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_209686647 {n : ℕ} (hlo : 209686647 ≤ n) (hhi : n ≤ 209860174) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 209860174 [0, 32, 24, 40, 34, 22, 98, 10, 20, 34, 2, 10, 6, 20, 2, 44, 8, 20, 2, 50, 32, 18, 16, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_209860175 {n : ℕ} (hlo : 209860175 ≤ n) (hhi : n ≤ 210033872) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 210033872 [16, 8, 0, 22, 14, 14, 16, 14, 10, 14, 4, 2, 0, 30, 64, 2, 6, 4, 56, 36, 8, 30, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_210033873 {n : ℕ} (hlo : 210033873 ≤ n) (hhi : n ≤ 210207605) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 210207605 [12, 10, 40, 16, 16, 12, 24, 60, 12, 16, 0, 18, 0, 2, 8, 64, 14, 44, 32, 2, 0, 10, 34, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_210207606 {n : ℕ} (hlo : 210207606 ≤ n) (hhi : n ≤ 210381401) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 210381401 [12, 16, 2, 22, 6, 34, 24, 0, 30, 24, 14, 4, 8, 6, 26, 8, 16, 6, 86, 2, 4, 8, 120, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_210381402 {n : ℕ} (hlo : 210381402 ≤ n) (hhi : n ≤ 210555370) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 210555370 [0, 2, 4, 4, 34, 14, 36, 4, 8, 28, 8, 18, 10, 4, 6, 2, 20, 22, 6, 4, 8, 20, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_210555371 {n : ℕ} (hlo : 210555371 ≤ n) (hhi : n ≤ 210729329) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 210729329 [8, 22, 22, 18, 2, 38, 24, 6, 6, 6, 0, 46, 12, 8, 2, 40, 8, 0, 26, 40, 32, 8, 22, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_210729330 {n : ℕ} (hlo : 210729330 ≤ n) (hhi : n ≤ 210903400) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 210903400 [16, 12, 38, 4, 0, 0, 0, 0, 4, 8, 30, 22, 20, 2, 2, 38, 0, 26, 4, 12, 46, 44, 34, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_210903401 {n : ℕ} (hlo : 210903401 ≤ n) (hhi : n ≤ 211077560) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 211077560 [2, 4, 34, 12, 22, 0, 16, 36, 32, 10, 48, 6, 0, 10, 2, 2, 20, 8, 36, 10, 2, 8, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_211077561 {n : ℕ} (hlo : 211077561 ≤ n) (hhi : n ≤ 211251743) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 211251743 [12, 2, 10, 6, 20, 26, 0, 12, 10, 0, 32, 16, 8, 36, 44, 22, 18, 10, 6, 4, 2, 22, 40, 68] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_211251744 {n : ℕ} (hlo : 211251744 ≤ n) (hhi : n ≤ 211426024) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 211426024 [18, 16, 62, 10, 6, 0, 18, 4, 26, 10, 18, 8, 12, 12, 20, 24, 70, 0, 10, 8, 0, 2, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_211426025 {n : ℕ} (hlo : 211426025 ≤ n) (hhi : n ≤ 211600325) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 211600325 [8, 10, 4, 16, 0, 20, 12, 24, 8, 4, 14, 0, 0, 4, 2, 44, 40, 44, 30, 40, 38, 66, 12, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_211600326 {n : ℕ} (hlo : 211600326 ≤ n) (hhi : n ≤ 211774778) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 211774778 [10, 10, 16, 6, 8, 4, 24, 24, 48, 14, 34, 0, 20, 4, 22, 2, 12, 14, 22, 12, 2, 2, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_211774779 {n : ℕ} (hlo : 211774779 ≤ n) (hhi : n ≤ 211949138) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 211949138 [66, 46, 26, 0, 14, 22, 30, 92, 10, 12, 2, 84, 28, 26, 8, 12, 34, 6, 14, 10, 12, 62, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_211949139 {n : ℕ} (hlo : 211949139 ≤ n) (hhi : n ≤ 212123696) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 212123696 [24, 10, 4, 10, 10, 2, 0, 2, 10, 6, 26, 28, 18, 44, 0, 16, 14, 18, 4, 60, 26, 14, 34, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_212123697 {n : ℕ} (hlo : 212123697 ≤ n) (hhi : n ≤ 212298376) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 212298376 [6, 22, 14, 22, 4, 18, 16, 14, 10, 18, 0, 6, 20, 6, 18, 4, 26, 6, 10, 6, 2, 32, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_212298377 {n : ℕ} (hlo : 212298377 ≤ n) (hhi : n ≤ 212473138) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 212473138 [2, 16, 12, 8, 22, 6, 10, 6, 0, 0, 8, 18, 4, 0, 2, 32, 34, 18, 14, 8, 10, 20, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_212473139 {n : ℕ} (hlo : 212473139 ≤ n) (hhi : n ≤ 212647913) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 212647913 [4, 4, 2, 22, 30, 86, 2, 0, 6, 12, 6, 60, 6, 0, 0, 22, 14, 50, 30, 16, 6, 4, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_212647914 {n : ℕ} (hlo : 212647914 ≤ n) (hhi : n ≤ 212822725) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 212822725 [28, 16, 10, 4, 24, 2, 0, 26, 28, 26, 12, 24, 12, 10, 4, 8, 32, 30, 52, 44, 0, 40, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_212822726 {n : ℕ} (hlo : 212822726 ≤ n) (hhi : n ≤ 212997593) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 212997593 [58, 10, 10, 4, 20, 30, 30, 6, 28, 0, 26, 12, 22, 8, 0, 32, 4, 90, 28, 30, 4, 20, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_212997594 {n : ℕ} (hlo : 212997594 ≤ n) (hhi : n ≤ 213172589) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 213172589 [0, 20, 0, 2, 18, 8, 6, 6, 92, 24, 12, 10, 14, 28, 2, 32, 8, 2, 16, 0, 14, 26, 10, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_213172590 {n : ℕ} (hlo : 213172590 ≤ n) (hhi : n ≤ 213245538) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 213245538 [16, 28, 0, 2, 22, 18, 4, 18, 20, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro n hlo hhi
  by_cases h207436313 : n ≤ 207608984
  · exact covered_207436313 (by omega) h207436313
  by_cases h207608985 : n ≤ 207781763
  · exact covered_207608985 (by omega) h207608985
  by_cases h207781764 : n ≤ 207954535
  · exact covered_207781764 (by omega) h207781764
  by_cases h207954536 : n ≤ 208127309
  · exact covered_207954536 (by omega) h207954536
  by_cases h208127310 : n ≤ 208300213
  · exact covered_208127310 (by omega) h208127310
  by_cases h208300214 : n ≤ 208473280
  · exact covered_208300214 (by omega) h208300214
  by_cases h208473281 : n ≤ 208646336
  · exact covered_208473281 (by omega) h208473281
  by_cases h208646337 : n ≤ 208819570
  · exact covered_208646337 (by omega) h208646337
  by_cases h208819571 : n ≤ 208992910
  · exact covered_208819571 (by omega) h208819571
  by_cases h208992911 : n ≤ 209166302
  · exact covered_208992911 (by omega) h208992911
  by_cases h209166303 : n ≤ 209339698
  · exact covered_209166303 (by omega) h209166303
  by_cases h209339699 : n ≤ 209513134
  · exact covered_209339699 (by omega) h209339699
  by_cases h209513135 : n ≤ 209686646
  · exact covered_209513135 (by omega) h209513135
  by_cases h209686647 : n ≤ 209860174
  · exact covered_209686647 (by omega) h209686647
  by_cases h209860175 : n ≤ 210033872
  · exact covered_209860175 (by omega) h209860175
  by_cases h210033873 : n ≤ 210207605
  · exact covered_210033873 (by omega) h210033873
  by_cases h210207606 : n ≤ 210381401
  · exact covered_210207606 (by omega) h210207606
  by_cases h210381402 : n ≤ 210555370
  · exact covered_210381402 (by omega) h210381402
  by_cases h210555371 : n ≤ 210729329
  · exact covered_210555371 (by omega) h210555371
  by_cases h210729330 : n ≤ 210903400
  · exact covered_210729330 (by omega) h210729330
  by_cases h210903401 : n ≤ 211077560
  · exact covered_210903401 (by omega) h210903401
  by_cases h211077561 : n ≤ 211251743
  · exact covered_211077561 (by omega) h211077561
  by_cases h211251744 : n ≤ 211426024
  · exact covered_211251744 (by omega) h211251744
  by_cases h211426025 : n ≤ 211600325
  · exact covered_211426025 (by omega) h211426025
  by_cases h211600326 : n ≤ 211774778
  · exact covered_211600326 (by omega) h211600326
  by_cases h211774779 : n ≤ 211949138
  · exact covered_211774779 (by omega) h211774779
  by_cases h211949139 : n ≤ 212123696
  · exact covered_211949139 (by omega) h211949139
  by_cases h212123697 : n ≤ 212298376
  · exact covered_212123697 (by omega) h212123697
  by_cases h212298377 : n ≤ 212473138
  · exact covered_212298377 (by omega) h212298377
  by_cases h212473139 : n ≤ 212647913
  · exact covered_212473139 (by omega) h212473139
  by_cases h212647914 : n ≤ 212822725
  · exact covered_212647914 (by omega) h212647914
  by_cases h212822726 : n ≤ 212997593
  · exact covered_212822726 (by omega) h212822726
  by_cases h212997594 : n ≤ 213172589
  · exact covered_212997594 (by omega) h212997594
  exact covered_213172590 (by omega) hhi
