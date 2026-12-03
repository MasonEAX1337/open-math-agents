import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
# Prime windows from 567,041,347 through 576,611,808
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_567041347 {n : ℕ} (hlo : 567041347 ≤ n) (hhi : n ≤ 567326958) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 567326958 [6, 18, 0, 18, 14, 6, 8, 4, 8, 38, 2, 0, 2, 18, 92, 0, 2, 4, 24, 22, 34, 0, 54, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_567326959 {n : ℕ} (hlo : 567326959 ≤ n) (hhi : n ≤ 567612608) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 567612608 [24, 6, 30, 36, 0, 34, 18, 34, 2, 2, 0, 8, 22, 8, 40, 4, 18, 26, 64, 12, 28, 4, 20, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_567612609 {n : ℕ} (hlo : 567612609 ≤ n) (hhi : n ≤ 567898377) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 567898377 [6, 16, 6, 20, 6, 12, 2, 70, 12, 4, 8, 2, 8, 2, 22, 52, 6, 10, 2, 0, 26, 6, 18, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_567898378 {n : ℕ} (hlo : 567898378 ≤ n) (hhi : n ≤ 568184165) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 568184165 [8, 60, 52, 0, 36, 14, 22, 66, 14, 4, 0, 32, 8, 12, 2, 0, 16, 38, 4, 10, 16, 36, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_568184166 {n : ℕ} (hlo : 568184166 ≤ n) (hhi : n ≤ 568470033) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 568470033 [4, 2, 24, 6, 10, 56, 20, 4, 20, 60, 26, 2, 22, 38, 0, 28, 20, 0, 22, 22, 10, 18, 12, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_568470034 {n : ℕ} (hlo : 568470034 ≤ n) (hhi : n ≤ 568755993) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 568755993 [6, 68, 34, 8, 6, 0, 32, 34, 42, 4, 24, 14, 26, 12, 16, 20, 0, 14, 12, 4, 2, 6, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_568755994 {n : ℕ} (hlo : 568755994 ≤ n) (hhi : n ≤ 569041989) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 569041989 [0, 0, 6, 2, 42, 8, 0, 82, 32, 24, 10, 42, 4, 2, 24, 50, 0, 56, 10, 28, 22, 14, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_569041990 {n : ℕ} (hlo : 569041990 ≤ n) (hhi : n ≤ 569328161) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 569328161 [0, 6, 18, 14, 16, 26, 38, 2, 2, 22, 0, 26, 10, 8, 0, 2, 6, 10, 8, 4, 18, 22, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_569328162 {n : ℕ} (hlo : 569328162 ≤ n) (hhi : n ≤ 569614275) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 569614275 [10, 78, 20, 0, 4, 22, 14, 72, 14, 44, 10, 60, 4, 8, 12, 32, 10, 22, 36, 46, 4, 0, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_569614276 {n : ℕ} (hlo : 569614276 ≤ n) (hhi : n ≤ 569900573) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 569900573 [0, 0, 18, 6, 26, 26, 8, 0, 10, 12, 26, 8, 20, 6, 2, 28, 4, 30, 14, 12, 2, 14, 6, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_569900574 {n : ℕ} (hlo : 569900574 ≤ n) (hhi : n ≤ 570186791) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 570186791 [48, 6, 4, 20, 6, 32, 18, 128, 22, 0, 56, 22, 6, 22, 30, 16, 28, 14, 10, 0, 38, 26, 22, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_570186792 {n : ℕ} (hlo : 570186792 ≤ n) (hhi : n ≤ 570473247) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 570473247 [10, 24, 26, 6, 0, 0, 2, 4, 0, 4, 12, 16, 6, 16, 10, 24, 2, 28, 6, 20, 16, 32, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_570473248 {n : ℕ} (hlo : 570473248 ≤ n) (hhi : n ≤ 570759729) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 570759729 [32, 30, 6, 36, 28, 22, 14, 8, 14, 6, 10, 12, 2, 0, 20, 12, 20, 0, 34, 4, 2, 6, 0, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_570759730 {n : ℕ} (hlo : 570759730 ≤ n) (hhi : n ≤ 571046279) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 571046279 [56, 34, 2, 0, 16, 10, 8, 0, 8, 4, 0, 40, 2, 28, 4, 4, 14, 28, 40, 36, 4, 0, 16, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_571046280 {n : ℕ} (hlo : 571046280 ≤ n) (hhi : n ≤ 571332867) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 571332867 [22, 2, 4, 36, 8, 0, 40, 0, 20, 40, 18, 20, 38, 22, 46, 10, 4, 0, 4, 2, 34, 2, 36, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_571332868 {n : ℕ} (hlo : 571332868 ≤ n) (hhi : n ≤ 571619528) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 571619528 [48, 2, 24, 4, 20, 30, 2, 26, 8, 40, 20, 2, 0, 12, 38, 34, 10, 16, 18, 14, 22, 14, 36, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_571619529 {n : ℕ} (hlo : 571619529 ≤ n) (hhi : n ≤ 571906239) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 571906239 [6, 10, 14, 0, 66, 6, 8, 14, 2, 2, 10, 0, 34, 26, 0, 8, 54, 4, 140, 28, 4, 14, 40, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_571906240 {n : ℕ} (hlo : 571906240 ≤ n) (hhi : n ≤ 572193017) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 572193017 [6, 60, 6, 32, 16, 10, 2, 8, 8, 6, 14, 2, 26, 12, 22, 40, 44, 4, 10, 52, 66, 24, 28, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_572193018 {n : ℕ} (hlo : 572193018 ≤ n) (hhi : n ≤ 572479899) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 572479899 [22, 2, 22, 66, 8, 6, 14, 4, 12, 50, 4, 12, 20, 10, 4, 16, 16, 24, 46, 22, 34, 0, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_572479900 {n : ℕ} (hlo : 572479900 ≤ n) (hhi : n ≤ 572766758) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 572766758 [6, 62, 34, 18, 68, 30, 4, 0, 20, 32, 8, 26, 50, 52, 12, 22, 32, 48, 40, 2, 48, 0, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_572766759 {n : ℕ} (hlo : 572766759 ≤ n) (hhi : n ≤ 573053825) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 573053825 [6, 34, 14, 4, 6, 4, 26, 18, 2, 2, 22, 6, 16, 2, 12, 2, 96, 2, 18, 38, 16, 2, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_573053826 {n : ℕ} (hlo : 573053826 ≤ n) (hhi : n ≤ 573340968) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 573340968 [4, 38, 18, 24, 4, 16, 18, 2, 38, 10, 0, 2, 14, 0, 8, 6, 10, 4, 8, 52, 0, 30, 6, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_573340969 {n : ℕ} (hlo : 573340969 ≤ n) (hhi : n ≤ 573628080) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 573628080 [110, 16, 12, 0, 12, 2, 4, 8, 12, 46, 24, 2, 16, 8, 16, 6, 92, 10, 10, 100, 10, 8, 4, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_573628081 {n : ℕ} (hlo : 573628081 ≤ n) (hhi : n ≤ 573915330) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 573915330 [0, 50, 24, 54, 24, 8, 18, 4, 0, 40, 2, 0, 26, 24, 10, 8, 10, 0, 2, 6, 28, 0, 36, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_573915331 {n : ℕ} (hlo : 573915331 ≤ n) (hhi : n ≤ 574202640) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 574202640 [14, 4, 6, 18, 24, 16, 8, 72, 4, 48, 2, 10, 0, 22, 42, 22, 2, 58, 10, 12, 2, 14, 0, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_574202641 {n : ℕ} (hlo : 574202641 ≤ n) (hhi : n ≤ 574490063) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 574490063 [0, 14, 4, 32, 0, 30, 2, 2, 10, 6, 34, 12, 2, 48, 8, 16, 24, 2, 30, 22, 28, 22, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_574490064 {n : ℕ} (hlo : 574490064 ≤ n) (hhi : n ≤ 574777571) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 574777571 [0, 28, 0, 18, 8, 32, 18, 10, 8, 2, 26, 0, 4, 32, 46, 24, 4, 26, 28, 4, 6, 10, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_574777572 {n : ℕ} (hlo : 574777572 ≤ n) (hhi : n ≤ 575065110) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 575065110 [4, 2, 16, 8, 40, 4, 20, 8, 26, 72, 26, 14, 10, 10, 2, 18, 28, 16, 28, 16, 14, 14, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_575065111 {n : ℕ} (hlo : 575065111 ≤ n) (hhi : n ≤ 575352720) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 575352720 [12, 12, 12, 44, 72, 50, 2, 26, 6, 22, 18, 32, 2, 16, 4, 0, 8, 24, 4, 14, 0, 4, 20, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_575352721 {n : ℕ} (hlo : 575352721 ≤ n) (hhi : n ≤ 575640390) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 575640390 [12, 0, 6, 14, 4, 4, 0, 10, 32, 2, 30, 28, 0, 4, 72, 14, 46, 42, 4, 22, 20, 6, 66, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_575640391 {n : ℕ} (hlo : 575640391 ≤ n) (hhi : n ≤ 575928068) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 575928068 [12, 32, 4, 12, 66, 4, 0, 4, 6, 38, 116, 32, 8, 0, 14, 18, 8, 4, 76, 4, 22, 38, 42, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_575928069 {n : ℕ} (hlo : 575928069 ≤ n) (hhi : n ≤ 576215924) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 576215924 [0, 0, 18, 16, 2, 0, 8, 26, 28, 8, 2, 12, 16, 34, 32, 0, 16, 4, 22, 26, 54, 22, 0, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_576215925 {n : ℕ} (hlo : 576215925 ≤ n) (hhi : n ≤ 576503814) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 576503814 [18, 4, 8, 36, 30, 0, 78, 2, 28, 20, 8, 14, 20, 6, 18, 4, 40, 22, 4, 10, 10, 10, 22, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_576503815 {n : ℕ} (hlo : 576503815 ≤ n) (hhi : n ≤ 576611808) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 576611808 [0, 0, 26, 6, 16, 20, 24, 2, 34] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro n hlo hhi
  by_cases h567041347 : n ≤ 567326958
  · exact covered_567041347 (by omega) h567041347
  by_cases h567326959 : n ≤ 567612608
  · exact covered_567326959 (by omega) h567326959
  by_cases h567612609 : n ≤ 567898377
  · exact covered_567612609 (by omega) h567612609
  by_cases h567898378 : n ≤ 568184165
  · exact covered_567898378 (by omega) h567898378
  by_cases h568184166 : n ≤ 568470033
  · exact covered_568184166 (by omega) h568184166
  by_cases h568470034 : n ≤ 568755993
  · exact covered_568470034 (by omega) h568470034
  by_cases h568755994 : n ≤ 569041989
  · exact covered_568755994 (by omega) h568755994
  by_cases h569041990 : n ≤ 569328161
  · exact covered_569041990 (by omega) h569041990
  by_cases h569328162 : n ≤ 569614275
  · exact covered_569328162 (by omega) h569328162
  by_cases h569614276 : n ≤ 569900573
  · exact covered_569614276 (by omega) h569614276
  by_cases h569900574 : n ≤ 570186791
  · exact covered_569900574 (by omega) h569900574
  by_cases h570186792 : n ≤ 570473247
  · exact covered_570186792 (by omega) h570186792
  by_cases h570473248 : n ≤ 570759729
  · exact covered_570473248 (by omega) h570473248
  by_cases h570759730 : n ≤ 571046279
  · exact covered_570759730 (by omega) h570759730
  by_cases h571046280 : n ≤ 571332867
  · exact covered_571046280 (by omega) h571046280
  by_cases h571332868 : n ≤ 571619528
  · exact covered_571332868 (by omega) h571332868
  by_cases h571619529 : n ≤ 571906239
  · exact covered_571619529 (by omega) h571619529
  by_cases h571906240 : n ≤ 572193017
  · exact covered_571906240 (by omega) h571906240
  by_cases h572193018 : n ≤ 572479899
  · exact covered_572193018 (by omega) h572193018
  by_cases h572479900 : n ≤ 572766758
  · exact covered_572479900 (by omega) h572479900
  by_cases h572766759 : n ≤ 573053825
  · exact covered_572766759 (by omega) h572766759
  by_cases h573053826 : n ≤ 573340968
  · exact covered_573053826 (by omega) h573053826
  by_cases h573340969 : n ≤ 573628080
  · exact covered_573340969 (by omega) h573340969
  by_cases h573628081 : n ≤ 573915330
  · exact covered_573628081 (by omega) h573628081
  by_cases h573915331 : n ≤ 574202640
  · exact covered_573915331 (by omega) h573915331
  by_cases h574202641 : n ≤ 574490063
  · exact covered_574202641 (by omega) h574202641
  by_cases h574490064 : n ≤ 574777571
  · exact covered_574490064 (by omega) h574490064
  by_cases h574777572 : n ≤ 575065110
  · exact covered_574777572 (by omega) h574777572
  by_cases h575065111 : n ≤ 575352720
  · exact covered_575065111 (by omega) h575065111
  by_cases h575352721 : n ≤ 575640390
  · exact covered_575352721 (by omega) h575352721
  by_cases h575640391 : n ≤ 575928068
  · exact covered_575640391 (by omega) h575640391
  by_cases h575928069 : n ≤ 576215924
  · exact covered_575928069 (by omega) h575928069
  by_cases h576215925 : n ≤ 576503814
  · exact covered_576215925 (by omega) h576215925
  exact covered_576503815 (by omega) hhi
