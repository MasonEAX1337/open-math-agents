import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-!
# Prime windows from 557,538,932 through 567,041,346
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_557538932 {n : ℕ} (hlo : 557538932 ≤ n) (hhi : n ≤ 557822144) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 557822144 [34, 2, 28, 4, 22, 30, 0, 12, 12, 4, 18, 12, 0, 20, 2, 14, 0, 2, 26, 50, 2, 62, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_557822145 {n : ℕ} (hlo : 557822145 ≤ n) (hhi : n ≤ 558105371) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 558105371 [22, 46, 28, 42, 2, 6, 24, 0, 18, 0, 30, 6, 22, 32, 30, 46, 14, 44, 12, 2, 4, 8, 34, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_558105372 {n : ℕ} (hlo : 558105372 ≤ n) (hhi : n ≤ 558388627) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 558388627 [6, 40, 10, 32, 0, 4, 78, 16, 8, 18, 42, 16, 30, 14, 14, 0, 46, 0, 46, 8, 38, 24, 38, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_558388628 {n : ℕ} (hlo : 558388628 ≤ n) (hhi : n ≤ 558672013) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 558672013 [68, 40, 64, 40, 0, 62, 0, 6, 6, 0, 16, 6, 0, 56, 12, 6, 8, 4, 0, 28, 12, 14, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_558672014 {n : ℕ} (hlo : 558672014 ≤ n) (hhi : n ≤ 558955480) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 558955480 [34, 34, 34, 52, 28, 2, 10, 24, 8, 0, 30, 22, 6, 2, 6, 32, 12, 8, 2, 32, 20, 2, 10, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_558955481 {n : ℕ} (hlo : 558955481 ≤ n) (hhi : n ≤ 559239044) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 559239044 [8, 4, 10, 12, 2, 18, 2, 44, 16, 66, 6, 14, 18, 16, 18, 46, 2, 2, 0, 26, 8, 28, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_559239045 {n : ℕ} (hlo : 559239045 ≤ n) (hhi : n ≤ 559522672) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 559522672 [6, 4, 2, 16, 0, 32, 12, 28, 44, 0, 22, 6, 26, 18, 16, 20, 22, 42, 8, 8, 46, 12, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_559522673 {n : ℕ} (hlo : 559522673 ≤ n) (hhi : n ≤ 559806232) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 559806232 [16, 28, 40, 2, 0, 50, 36, 18, 0, 6, 10, 62, 84, 36, 0, 0, 20, 28, 36, 14, 68, 64, 6, 60] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_559806233 {n : ℕ} (hlo : 559806233 ≤ n) (hhi : n ≤ 560089993) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 560089993 [2, 4, 36, 10, 2, 22, 18, 4, 20, 40, 8, 10, 14, 4, 2, 6, 2, 56, 34, 26, 24, 8, 28, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_560089994 {n : ℕ} (hlo : 560089994 ≤ n) (hhi : n ≤ 560373812) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 560373812 [50, 18, 22, 20, 10, 18, 10, 0, 24, 4, 2, 4, 0, 42, 48, 62, 26, 2, 14, 22, 2, 6, 14, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_560373813 {n : ℕ} (hlo : 560373813 ≤ n) (hhi : n ≤ 560657728) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 560657728 [28, 10, 4, 24, 2, 18, 10, 12, 6, 12, 18, 36, 54, 6, 30, 14, 36, 10, 6, 34, 2, 20, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_560657729 {n : ℕ} (hlo : 560657729 ≤ n) (hhi : n ≤ 560941711) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 560941711 [34, 22, 20, 24, 10, 10, 4, 4, 24, 0, 14, 12, 18, 24, 4, 4, 60, 10, 24, 2, 22, 6, 52, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_560941712 {n : ℕ} (hlo : 560941712 ≤ n) (hhi : n ≤ 561225809) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 561225809 [4, 16, 2, 40, 16, 42, 10, 24, 22, 6, 8, 6, 0, 6, 30, 0, 10, 12, 28, 8, 30, 2, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_561225810 {n : ℕ} (hlo : 561225810 ≤ n) (hhi : n ≤ 561509980) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 561509980 [6, 8, 6, 2, 22, 36, 14, 12, 26, 18, 30, 4, 0, 8, 4, 32, 4, 30, 2, 10, 8, 12, 20, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_561509981 {n : ℕ} (hlo : 561509981 ≤ n) (hhi : n ≤ 561794236) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 561794236 [4, 4, 2, 22, 10, 0, 20, 6, 68, 0, 10, 0, 12, 8, 0, 42, 22, 8, 0, 8, 2, 4, 26, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_561794237 {n : ℕ} (hlo : 561794237 ≤ n) (hhi : n ≤ 562078576) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 562078576 [2, 24, 2, 10, 4, 0, 52, 10, 2, 12, 0, 10, 2, 0, 16, 10, 6, 20, 16, 0, 2, 4, 62, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_562078577 {n : ℕ} (hlo : 562078577 ≤ n) (hhi : n ≤ 562362892) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 562362892 [10, 20, 6, 4, 2, 48, 20, 6, 32, 58, 12, 26, 10, 2, 76, 40, 2, 8, 14, 6, 32, 14, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_562362893 {n : ℕ} (hlo : 562362893 ≤ n) (hhi : n ≤ 562647281) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 562647281 [34, 20, 6, 22, 4, 56, 10, 24, 48, 12, 6, 32, 16, 0, 38, 6, 10, 2, 20, 50, 2, 14, 24, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_562647282 {n : ℕ} (hlo : 562647282 ≤ n) (hhi : n ≤ 562931803) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 562931803 [4, 28, 28, 16, 4, 4, 0, 6, 0, 40, 0, 8, 22, 84, 12, 10, 0, 10, 2, 0, 26, 16, 14, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_562931804 {n : ℕ} (hlo : 562931804 ≤ n) (hhi : n ≤ 563216345) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 563216345 [16, 2, 16, 30, 26, 10, 24, 10, 14, 6, 4, 60, 38, 18, 24, 0, 4, 12, 46, 18, 16, 24, 22, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_563216346 {n : ℕ} (hlo : 563216346 ≤ n) (hhi : n ≤ 563500990) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 563500990 [24, 20, 4, 4, 22, 10, 18, 6, 16, 26, 10, 2, 0, 4, 14, 0, 70, 14, 8, 12, 40, 14, 30, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_563500991 {n : ℕ} (hlo : 563500991 ≤ n) (hhi : n ≤ 563785741) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 563785741 [4, 14, 4, 28, 10, 24, 8, 0, 12, 24, 0, 32, 30, 4, 6, 34, 12, 2, 4, 8, 14, 2, 14, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_563785742 {n : ℕ} (hlo : 563785742 ≤ n) (hhi : n ≤ 564070516) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 564070516 [14, 16, 6, 2, 12, 4, 16, 24, 0, 16, 2, 4, 2, 4, 14, 56, 90, 2, 38, 20, 32, 28, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_564070517 {n : ℕ} (hlo : 564070517 ≤ n) (hhi : n ≤ 564355372) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 564355372 [10, 2, 6, 2, 12, 50, 0, 40, 8, 36, 6, 6, 28, 0, 0, 26, 20, 14, 16, 12, 10, 8, 0, 84] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_564355373 {n : ℕ} (hlo : 564355373 ≤ n) (hhi : n ≤ 564640252) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 564640252 [38, 18, 2, 30, 20, 4, 0, 4, 20, 6, 58, 24, 18, 0, 30, 4, 14, 62, 2, 0, 32, 40, 60, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_564640253 {n : ℕ} (hlo : 564640253 ≤ n) (hhi : n ≤ 564925213) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 564925213 [4, 44, 18, 22, 4, 20, 0, 0, 0, 18, 24, 36, 28, 12, 24, 22, 6, 10, 38, 0, 14, 58, 36, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_564925214 {n : ℕ} (hlo : 564925214 ≤ n) (hhi : n ≤ 565210291) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 565210291 [10, 4, 14, 6, 14, 52, 10, 26, 4, 20, 34, 14, 30, 0, 12, 6, 26, 4, 32, 24, 8, 10, 24, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_565210292 {n : ℕ} (hlo : 565210292 ≤ n) (hhi : n ≤ 565495459) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 565495459 [2, 34, 22, 0, 20, 12, 8, 50, 0, 48, 6, 54, 0, 0, 0, 8, 30, 16, 0, 2, 14, 8, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_565495460 {n : ℕ} (hlo : 565495460 ≤ n) (hhi : n ≤ 565780724) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 565780724 [26, 4, 0, 8, 0, 4, 2, 20, 18, 22, 2, 12, 4, 14, 6, 0, 14, 22, 12, 16, 20, 26, 38, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_565780725 {n : ℕ} (hlo : 565780725 ≤ n) (hhi : n ≤ 566066047) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 566066047 [12, 38, 22, 10, 10, 10, 6, 18, 48, 12, 22, 0, 2, 24, 0, 6, 10, 0, 14, 2, 10, 26, 0, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_566066048 {n : ℕ} (hlo : 566066048 ≤ n) (hhi : n ≤ 566351396) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 566351396 [2, 10, 10, 16, 12, 22, 74, 0, 12, 18, 8, 82, 8, 6, 28, 4, 24, 2, 20, 2, 38, 2, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_566351397 {n : ℕ} (hlo : 566351397 ≤ n) (hhi : n ≤ 566636836) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 566636836 [6, 8, 16, 0, 4, 10, 2, 6, 2, 54, 4, 68, 24, 30, 24, 2, 38, 6, 14, 4, 30, 2, 8, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_566636837 {n : ℕ} (hlo : 566636837 ≤ n) (hhi : n ≤ 566922346) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 566922346 [22, 8, 12, 20, 36, 22, 2, 12, 20, 0, 16, 50, 28, 14, 24, 14, 0, 14, 26, 4, 18, 8, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_566922347 {n : ℕ} (hlo : 566922347 ≤ n) (hhi : n ≤ 567041346) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 567041346 [22, 10, 14, 0, 26, 10, 10, 0, 32, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro n hlo hhi
  by_cases h557538932 : n ≤ 557822144
  · exact covered_557538932 (by omega) h557538932
  by_cases h557822145 : n ≤ 558105371
  · exact covered_557822145 (by omega) h557822145
  by_cases h558105372 : n ≤ 558388627
  · exact covered_558105372 (by omega) h558105372
  by_cases h558388628 : n ≤ 558672013
  · exact covered_558388628 (by omega) h558388628
  by_cases h558672014 : n ≤ 558955480
  · exact covered_558672014 (by omega) h558672014
  by_cases h558955481 : n ≤ 559239044
  · exact covered_558955481 (by omega) h558955481
  by_cases h559239045 : n ≤ 559522672
  · exact covered_559239045 (by omega) h559239045
  by_cases h559522673 : n ≤ 559806232
  · exact covered_559522673 (by omega) h559522673
  by_cases h559806233 : n ≤ 560089993
  · exact covered_559806233 (by omega) h559806233
  by_cases h560089994 : n ≤ 560373812
  · exact covered_560089994 (by omega) h560089994
  by_cases h560373813 : n ≤ 560657728
  · exact covered_560373813 (by omega) h560373813
  by_cases h560657729 : n ≤ 560941711
  · exact covered_560657729 (by omega) h560657729
  by_cases h560941712 : n ≤ 561225809
  · exact covered_560941712 (by omega) h560941712
  by_cases h561225810 : n ≤ 561509980
  · exact covered_561225810 (by omega) h561225810
  by_cases h561509981 : n ≤ 561794236
  · exact covered_561509981 (by omega) h561509981
  by_cases h561794237 : n ≤ 562078576
  · exact covered_561794237 (by omega) h561794237
  by_cases h562078577 : n ≤ 562362892
  · exact covered_562078577 (by omega) h562078577
  by_cases h562362893 : n ≤ 562647281
  · exact covered_562362893 (by omega) h562362893
  by_cases h562647282 : n ≤ 562931803
  · exact covered_562647282 (by omega) h562647282
  by_cases h562931804 : n ≤ 563216345
  · exact covered_562931804 (by omega) h562931804
  by_cases h563216346 : n ≤ 563500990
  · exact covered_563216346 (by omega) h563216346
  by_cases h563500991 : n ≤ 563785741
  · exact covered_563500991 (by omega) h563500991
  by_cases h563785742 : n ≤ 564070516
  · exact covered_563785742 (by omega) h563785742
  by_cases h564070517 : n ≤ 564355372
  · exact covered_564070517 (by omega) h564070517
  by_cases h564355373 : n ≤ 564640252
  · exact covered_564355373 (by omega) h564355373
  by_cases h564640253 : n ≤ 564925213
  · exact covered_564640253 (by omega) h564640253
  by_cases h564925214 : n ≤ 565210291
  · exact covered_564925214 (by omega) h564925214
  by_cases h565210292 : n ≤ 565495459
  · exact covered_565210292 (by omega) h565210292
  by_cases h565495460 : n ≤ 565780724
  · exact covered_565495460 (by omega) h565495460
  by_cases h565780725 : n ≤ 566066047
  · exact covered_565780725 (by omega) h565780725
  by_cases h566066048 : n ≤ 566351396
  · exact covered_566066048 (by omega) h566066048
  by_cases h566351397 : n ≤ 566636836
  · exact covered_566351397 (by omega) h566351397
  by_cases h566636837 : n ≤ 566922346
  · exact covered_566636837 (by omega) h566636837
  exact covered_566922347 (by omega) hhi
