import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

/-!
# Prime windows from 262,580,778 through 269,104,498
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_262580778 {n : ℕ} (hlo : 262580778 ≤ n) (hhi : n ≤ 262775052) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 262775052 [12, 0, 24, 6, 28, 68, 2, 2, 6, 50, 4, 8, 12, 10, 40, 40, 16, 22, 20, 10, 48, 2, 20, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_262775053 {n : ℕ} (hlo : 262775053 ≤ n) (hhi : n ≤ 262969389) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 262969389 [48, 0, 0, 6, 36, 38, 18, 26, 2, 8, 40, 18, 10, 8, 4, 8, 24, 34, 10, 16, 52, 20, 50, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_262969390 {n : ℕ} (hlo : 262969390 ≤ n) (hhi : n ≤ 263163873) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 263163873 [0, 14, 4, 12, 12, 26, 48, 14, 20, 20, 2, 26, 4, 0, 0, 4, 52, 2, 42, 2, 0, 4, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_263163874 {n : ℕ} (hlo : 263163874 ≤ n) (hhi : n ≤ 263358461) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 263358461 [6, 2, 18, 6, 22, 2, 18, 2, 22, 14, 8, 0, 2, 4, 16, 8, 28, 0, 4, 14, 28, 24, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_263358462 {n : ℕ} (hlo : 263358462 ≤ n) (hhi : n ≤ 263553017) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 263553017 [22, 0, 0, 42, 86, 0, 24, 76, 8, 12, 4, 0, 4, 44, 2, 30, 4, 10, 14, 28, 10, 10, 26, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_263553018 {n : ℕ} (hlo : 263553018 ≤ n) (hhi : n ≤ 263747622) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 263747622 [12, 22, 12, 0, 0, 120, 34, 20, 8, 26, 8, 2, 36, 2, 18, 32, 34, 54, 16, 2, 0, 28, 12, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_263747623 {n : ℕ} (hlo : 263747623 ≤ n) (hhi : n ≤ 263942342) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 263942342 [8, 28, 2, 36, 12, 28, 8, 2, 32, 64, 8, 14, 48, 14, 6, 2, 6, 14, 46, 6, 44, 4, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_263942343 {n : ℕ} (hlo : 263942343 ≤ n) (hhi : n ≤ 264137211) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 264137211 [12, 4, 14, 10, 8, 6, 0, 8, 4, 2, 6, 8, 10, 0, 24, 14, 70, 10, 6, 14, 10, 0, 36, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_264137212 {n : ℕ} (hlo : 264137212 ≤ n) (hhi : n ≤ 264332058) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 264332058 [2, 54, 58, 20, 6, 42, 24, 2, 10, 20, 6, 58, 12, 20, 18, 2, 0, 8, 28, 18, 28, 28, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_264332059 {n : ℕ} (hlo : 264332059 ≤ n) (hhi : n ≤ 264526962) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 264526962 [0, 48, 20, 10, 0, 50, 0, 10, 6, 34, 0, 8, 34, 20, 26, 24, 2, 48, 62, 36, 26, 12, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_264526963 {n : ℕ} (hlo : 264526963 ≤ n) (hhi : n ≤ 264721974) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 264721974 [6, 24, 14, 10, 12, 8, 66, 8, 8, 4, 2, 44, 78, 14, 0, 8, 0, 2, 12, 28, 2, 58, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_264721975 {n : ℕ} (hlo : 264721975 ≤ n) (hhi : n ≤ 264917069) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 264917069 [18, 32, 52, 6, 2, 10, 4, 0, 34, 0, 14, 20, 34, 26, 4, 10, 16, 14, 6, 26, 6, 46, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_264917070 {n : ℕ} (hlo : 264917070 ≤ n) (hhi : n ≤ 265112181) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 265112181 [0, 16, 26, 0, 16, 32, 8, 18, 22, 92, 0, 16, 12, 4, 2, 12, 2, 42, 8, 40, 54, 26, 18, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_265112182 {n : ℕ} (hlo : 265112182 ≤ n) (hhi : n ≤ 265307436) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 265307436 [26, 48, 24, 18, 6, 30, 18, 16, 18, 2, 8, 14, 28, 2, 8, 0, 10, 8, 28, 18, 14, 12, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_265307437 {n : ℕ} (hlo : 265307437 ≤ n) (hhi : n ≤ 265502784) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 265502784 [0, 12, 0, 18, 2, 10, 22, 44, 18, 14, 2, 14, 2, 4, 14, 10, 6, 32, 16, 40, 4, 6, 6, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_265502785 {n : ℕ} (hlo : 265502785 ≤ n) (hhi : n ≤ 265698149) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 265698149 [30, 24, 14, 10, 6, 36, 26, 32, 2, 8, 8, 2, 4, 0, 12, 46, 46, 20, 6, 2, 12, 28, 10, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_265698150 {n : ℕ} (hlo : 265698150 ≤ n) (hhi : n ≤ 265893554) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 265893554 [22, 0, 0, 36, 26, 6, 12, 2, 2, 6, 46, 20, 30, 40, 32, 32, 12, 10, 4, 32, 18, 26, 30, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_265893555 {n : ℕ} (hlo : 265893555 ≤ n) (hhi : n ≤ 266089091) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 266089091 [30, 6, 0, 6, 16, 18, 18, 2, 14, 8, 32, 50, 16, 12, 2, 10, 12, 2, 10, 30, 52, 4, 10, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_266089092 {n : ℕ} (hlo : 266089092 ≤ n) (hhi : n ≤ 266284686) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 266284686 [10, 26, 6, 4, 12, 12, 20, 12, 14, 20, 44, 8, 4, 0, 40, 20, 40, 6, 10, 10, 28, 16, 40, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_266284687 {n : ℕ} (hlo : 266284687 ≤ n) (hhi : n ≤ 266480369) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 266480369 [66, 6, 20, 24, 0, 36, 18, 26, 8, 6, 8, 22, 6, 22, 30, 22, 0, 2, 4, 0, 4, 34, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_266480370 {n : ℕ} (hlo : 266480370 ≤ n) (hhi : n ≤ 266676176) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 266676176 [6, 0, 48, 0, 40, 6, 8, 6, 4, 24, 2, 2, 38, 4, 0, 18, 2, 10, 12, 2, 18, 2, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_266676177 {n : ℕ} (hlo : 266676177 ≤ n) (hhi : n ≤ 266871978) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 266871978 [0, 4, 20, 36, 18, 16, 2, 66, 8, 38, 16, 38, 0, 14, 2, 6, 2, 18, 16, 46, 14, 6, 28, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_266871979 {n : ℕ} (hlo : 266871979 ≤ n) (hhi : n ≤ 267067872) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 267067872 [18, 18, 14, 0, 40, 30, 6, 2, 38, 28, 54, 16, 2, 0, 16, 28, 16, 2, 6, 14, 6, 28, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_267067873 {n : ℕ} (hlo : 267067873 ≤ n) (hhi : n ≤ 267263889) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 267263889 [14, 4, 24, 26, 0, 6, 6, 6, 2, 2, 20, 8, 16, 6, 4, 2, 10, 34, 36, 2, 16, 12, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_267263890 {n : ℕ} (hlo : 267263890 ≤ n) (hhi : n ≤ 267459893) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 267459893 [12, 0, 18, 32, 18, 16, 14, 50, 30, 4, 0, 4, 12, 62, 22, 4, 34, 4, 2, 4, 64, 34, 6, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_267459894 {n : ℕ} (hlo : 267459894 ≤ n) (hhi : n ≤ 267656042) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 267656042 [34, 38, 0, 0, 6, 16, 32, 2, 12, 44, 8, 2, 4, 2, 0, 6, 2, 0, 50, 12, 16, 4, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_267656043 {n : ℕ} (hlo : 267656043 ≤ n) (hhi : n ≤ 267852129) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 267852129 [6, 0, 10, 2, 16, 0, 80, 38, 32, 14, 18, 20, 32, 70, 2, 62, 22, 0, 46, 76, 8, 0, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_267852130 {n : ℕ} (hlo : 267852130 ≤ n) (hhi : n ≤ 268048380) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 268048380 [8, 12, 16, 0, 14, 12, 24, 2, 12, 26, 2, 20, 8, 22, 6, 88, 30, 20, 12, 4, 4, 20, 10, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_268048381 {n : ℕ} (hlo : 268048381 ≤ n) (hhi : n ≤ 268244753) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 268244753 [20, 16, 30, 0, 0, 2, 4, 8, 8, 4, 20, 14, 12, 2, 22, 2, 28, 24, 8, 18, 2, 6, 38, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_268244754 {n : ℕ} (hlo : 268244754 ≤ n) (hhi : n ≤ 268441148) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 268441148 [6, 22, 42, 18, 2, 10, 8, 2, 30, 2, 2, 10, 2, 2, 24, 4, 36, 56, 10, 18, 20, 16, 46, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_268441149 {n : ℕ} (hlo : 268441149 ≤ n) (hhi : n ≤ 268637622) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 268637622 [18, 18, 0, 18, 4, 6, 8, 60, 8, 8, 10, 18, 16, 0, 22, 4, 26, 0, 14, 10, 0, 62, 36, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_268637623 {n : ℕ} (hlo : 268637623 ≤ n) (hhi : n ≤ 268834140) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 268834140 [14, 6, 6, 4, 30, 8, 36, 26, 6, 52, 54, 14, 14, 16, 26, 2, 36, 8, 16, 6, 14, 0, 10, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_268834141 {n : ℕ} (hlo : 268834141 ≤ n) (hhi : n ≤ 269030736) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 269030736 [32, 36, 28, 26, 0, 10, 24, 2, 2, 38, 8, 52, 12, 32, 8, 10, 34, 28, 22, 6, 2, 0, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_269030737 {n : ℕ} (hlo : 269030737 ≤ n) (hhi : n ≤ 269104498) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 269104498 [6, 14, 4, 12, 12, 6, 36, 20, 8] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro n hlo hhi
  by_cases h262580778 : n ≤ 262775052
  · exact covered_262580778 (by omega) h262580778
  by_cases h262775053 : n ≤ 262969389
  · exact covered_262775053 (by omega) h262775053
  by_cases h262969390 : n ≤ 263163873
  · exact covered_262969390 (by omega) h262969390
  by_cases h263163874 : n ≤ 263358461
  · exact covered_263163874 (by omega) h263163874
  by_cases h263358462 : n ≤ 263553017
  · exact covered_263358462 (by omega) h263358462
  by_cases h263553018 : n ≤ 263747622
  · exact covered_263553018 (by omega) h263553018
  by_cases h263747623 : n ≤ 263942342
  · exact covered_263747623 (by omega) h263747623
  by_cases h263942343 : n ≤ 264137211
  · exact covered_263942343 (by omega) h263942343
  by_cases h264137212 : n ≤ 264332058
  · exact covered_264137212 (by omega) h264137212
  by_cases h264332059 : n ≤ 264526962
  · exact covered_264332059 (by omega) h264332059
  by_cases h264526963 : n ≤ 264721974
  · exact covered_264526963 (by omega) h264526963
  by_cases h264721975 : n ≤ 264917069
  · exact covered_264721975 (by omega) h264721975
  by_cases h264917070 : n ≤ 265112181
  · exact covered_264917070 (by omega) h264917070
  by_cases h265112182 : n ≤ 265307436
  · exact covered_265112182 (by omega) h265112182
  by_cases h265307437 : n ≤ 265502784
  · exact covered_265307437 (by omega) h265307437
  by_cases h265502785 : n ≤ 265698149
  · exact covered_265502785 (by omega) h265502785
  by_cases h265698150 : n ≤ 265893554
  · exact covered_265698150 (by omega) h265698150
  by_cases h265893555 : n ≤ 266089091
  · exact covered_265893555 (by omega) h265893555
  by_cases h266089092 : n ≤ 266284686
  · exact covered_266089092 (by omega) h266089092
  by_cases h266284687 : n ≤ 266480369
  · exact covered_266284687 (by omega) h266284687
  by_cases h266480370 : n ≤ 266676176
  · exact covered_266480370 (by omega) h266480370
  by_cases h266676177 : n ≤ 266871978
  · exact covered_266676177 (by omega) h266676177
  by_cases h266871979 : n ≤ 267067872
  · exact covered_266871979 (by omega) h266871979
  by_cases h267067873 : n ≤ 267263889
  · exact covered_267067873 (by omega) h267067873
  by_cases h267263890 : n ≤ 267459893
  · exact covered_267263890 (by omega) h267263890
  by_cases h267459894 : n ≤ 267656042
  · exact covered_267459894 (by omega) h267459894
  by_cases h267656043 : n ≤ 267852129
  · exact covered_267656043 (by omega) h267656043
  by_cases h267852130 : n ≤ 268048380
  · exact covered_267852130 (by omega) h267852130
  by_cases h268048381 : n ≤ 268244753
  · exact covered_268048381 (by omega) h268048381
  by_cases h268244754 : n ≤ 268441148
  · exact covered_268244754 (by omega) h268244754
  by_cases h268441149 : n ≤ 268637622
  · exact covered_268441149 (by omega) h268441149
  by_cases h268637623 : n ≤ 268834140
  · exact covered_268637623 (by omega) h268637623
  by_cases h268834141 : n ≤ 269030736
  · exact covered_268834141 (by omega) h268834141
  exact covered_269030737 (by omega) hhi
