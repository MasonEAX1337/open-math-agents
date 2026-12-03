import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-!
# Prime windows from 353,696,214 through 361,271,754
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_353696214 {n : ℕ} (hlo : 353696214 ≤ n) (hhi : n ≤ 353921785) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 353921785 [30, 22, 10, 16, 0, 24, 16, 14, 6, 10, 12, 0, 10, 8, 26, 6, 38, 26, 8, 2, 4, 6, 14, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_353921786 {n : ℕ} (hlo : 353921786 ≤ n) (hhi : n ≤ 354147334) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 354147334 [44, 0, 32, 6, 28, 2, 52, 2, 28, 6, 42, 18, 20, 50, 26, 10, 42, 22, 14, 2, 28, 20, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_354147335 {n : ℕ} (hlo : 354147335 ≤ n) (hhi : n ≤ 354373012) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 354373012 [20, 0, 58, 8, 6, 2, 0, 16, 30, 24, 6, 2, 14, 18, 22, 8, 24, 10, 6, 10, 46, 10, 2, 60] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_354373013 {n : ℕ} (hlo : 354373013 ≤ n) (hhi : n ≤ 354598811) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 354598811 [2, 48, 4, 10, 16, 26, 28, 0, 0, 14, 40, 8, 2, 2, 20, 0, 20, 8, 8, 20, 4, 10, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_354598812 {n : ℕ} (hlo : 354598812 ≤ n) (hhi : n ≤ 354824647) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 354824647 [34, 24, 28, 10, 0, 72, 0, 0, 4, 14, 12, 0, 6, 26, 26, 2, 20, 8, 8, 2, 54, 22, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_354824648 {n : ℕ} (hlo : 354824648 ≤ n) (hhi : n ≤ 355050536) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 355050536 [2, 12, 8, 34, 26, 4, 2, 34, 8, 40, 26, 52, 2, 14, 10, 56, 8, 2, 26, 2, 4, 2, 10, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_355050537 {n : ℕ} (hlo : 355050537 ≤ n) (hhi : n ≤ 355276448) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 355276448 [30, 28, 20, 36, 16, 26, 16, 6, 8, 16, 2, 16, 14, 26, 34, 2, 0, 28, 12, 8, 6, 8, 90, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_355276449 {n : ℕ} (hlo : 355276449 ≤ n) (hhi : n ≤ 355502392) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 355502392 [66, 58, 14, 12, 6, 42, 48, 48, 12, 0, 16, 20, 8, 0, 62, 8, 16, 0, 2, 8, 12, 58, 70, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_355502393 {n : ℕ} (hlo : 355502393 ≤ n) (hhi : n ≤ 355728551) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 355728551 [4, 26, 4, 22, 8, 16, 18, 20, 6, 28, 14, 28, 16, 0, 10, 18, 16, 20, 6, 8, 4, 10, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_355728552 {n : ℕ} (hlo : 355728552 ≤ n) (hhi : n ≤ 355954738) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 355954738 [10, 24, 34, 2, 6, 8, 18, 10, 8, 10, 6, 2, 12, 14, 34, 24, 8, 8, 34, 50, 26, 4, 34, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_355954739 {n : ℕ} (hlo : 355954739 ≤ n) (hhi : n ≤ 356181028) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 356181028 [44, 72, 28, 26, 8, 16, 6, 8, 10, 20, 0, 4, 8, 44, 2, 2, 4, 0, 10, 12, 0, 2, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_356181029 {n : ℕ} (hlo : 356181029 ≤ n) (hhi : n ≤ 356407348) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 356407348 [46, 4, 14, 22, 0, 12, 32, 10, 60, 2, 40, 6, 4, 14, 2, 8, 20, 8, 30, 20, 6, 20, 0, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_356407349 {n : ℕ} (hlo : 356407349 ≤ n) (hhi : n ≤ 356633719) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 356633719 [16, 2, 6, 4, 12, 12, 0, 10, 32, 6, 12, 0, 54, 2, 26, 32, 28, 30, 38, 50, 22, 42, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_356633720 {n : ℕ} (hlo : 356633720 ≤ n) (hhi : n ≤ 356860214) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 356860214 [8, 6, 14, 0, 14, 2, 18, 12, 4, 2, 30, 16, 2, 8, 2, 6, 4, 0, 2, 4, 50, 38, 60, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_356860215 {n : ℕ} (hlo : 356860215 ≤ n) (hhi : n ≤ 357086720) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 357086720 [18, 10, 2, 6, 2, 42, 6, 74, 16, 8, 28, 0, 14, 12, 52, 18, 16, 8, 12, 70, 6, 16, 4, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_357086721 {n : ℕ} (hlo : 357086721 ≤ n) (hhi : n ≤ 357313337) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 357313337 [0, 20, 10, 16, 58, 42, 0, 0, 14, 34, 26, 10, 0, 16, 8, 36, 2, 4, 2, 6, 46, 16, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_357313338 {n : ℕ} (hlo : 357313338 ≤ n) (hhi : n ≤ 357540046) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 357540046 [16, 4, 10, 4, 18, 4, 6, 20, 4, 18, 24, 12, 20, 20, 32, 12, 8, 14, 52, 0, 4, 8, 4, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_357540047 {n : ℕ} (hlo : 357540047 ≤ n) (hhi : n ≤ 357766837) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 357766837 [10, 16, 4, 4, 32, 8, 6, 36, 4, 30, 12, 2, 4, 4, 8, 2, 6, 2, 32, 22, 26, 20, 0, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_357766838 {n : ℕ} (hlo : 357766838 ≤ n) (hhi : n ≤ 357993674) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 357993674 [4, 20, 36, 2, 16, 8, 0, 6, 10, 30, 42, 2, 6, 8, 0, 14, 22, 6, 2, 22, 0, 6, 58, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_357993675 {n : ℕ} (hlo : 357993675 ≤ n) (hhi : n ≤ 358220567) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 358220567 [10, 4, 6, 38, 6, 28, 6, 0, 26, 22, 6, 12, 6, 2, 16, 8, 14, 6, 2, 50, 68, 6, 32, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_358220568 {n : ℕ} (hlo : 358220568 ≤ n) (hhi : n ≤ 358447586) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 358447586 [16, 0, 28, 34, 2, 6, 8, 12, 10, 12, 12, 36, 0, 26, 38, 4, 0, 10, 2, 8, 18, 16, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_358447587 {n : ℕ} (hlo : 358447587 ≤ n) (hhi : n ≤ 358674670) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 358674670 [4, 6, 32, 30, 28, 12, 10, 8, 16, 0, 6, 2, 0, 30, 28, 8, 18, 2, 8, 26, 38, 0, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_358674671 {n : ℕ} (hlo : 358674671 ≤ n) (hhi : n ≤ 358901798) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 358901798 [4, 20, 0, 16, 8, 6, 8, 24, 60, 6, 4, 38, 16, 14, 2, 10, 20, 12, 2, 2, 50, 6, 4, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_358901799 {n : ℕ} (hlo : 358901799 ≤ n) (hhi : n ≤ 359129050) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 359129050 [6, 20, 0, 8, 28, 36, 2, 6, 30, 16, 14, 0, 0, 12, 10, 18, 8, 8, 4, 32, 0, 0, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_359129051 {n : ℕ} (hlo : 359129051 ≤ n) (hhi : n ≤ 359356273) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 359356273 [10, 14, 22, 12, 8, 24, 20, 4, 30, 12, 24, 6, 6, 74, 26, 4, 8, 0, 46, 6, 34, 20, 36, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_359356274 {n : ℕ} (hlo : 359356274 ≤ n) (hhi : n ≤ 359583635) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 359583635 [38, 0, 2, 24, 2, 6, 30, 0, 0, 20, 4, 2, 22, 2, 2, 14, 40, 18, 2, 26, 38, 16, 12, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_359583636 {n : ℕ} (hlo : 359583636 ≤ n) (hhi : n ≤ 359811065) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 359811065 [34, 24, 10, 22, 8, 8, 0, 18, 6, 36, 10, 6, 0, 4, 26, 0, 46, 8, 24, 4, 26, 2, 24, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_359811066 {n : ℕ} (hlo : 359811066 ≤ n) (hhi : n ≤ 360038438) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 360038438 [22, 0, 58, 68, 46, 2, 58, 6, 6, 2, 4, 6, 12, 2, 26, 80, 38, 8, 50, 28, 14, 52, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_360038439 {n : ℕ} (hlo : 360038439 ≤ n) (hhi : n ≤ 360265919) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 360265919 [24, 32, 54, 32, 12, 28, 26, 16, 8, 36, 34, 14, 6, 26, 8, 8, 24, 8, 8, 70, 8, 32, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_360265920 {n : ℕ} (hlo : 360265920 ≤ n) (hhi : n ≤ 360493549) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 360493549 [0, 10, 16, 28, 4, 0, 18, 0, 10, 12, 14, 4, 24, 4, 74, 0, 44, 16, 0, 10, 38, 8, 12, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_360493550 {n : ℕ} (hlo : 360493550 ≤ n) (hhi : n ≤ 360721261) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 360721261 [22, 16, 28, 40, 16, 0, 0, 18, 0, 22, 0, 2, 10, 22, 0, 50, 10, 24, 40, 2, 6, 22, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_360721262 {n : ℕ} (hlo : 360721262 ≤ n) (hhi : n ≤ 360948953) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 360948953 [16, 38, 6, 104, 28, 54, 8, 0, 16, 0, 36, 6, 18, 22, 18, 28, 24, 28, 2, 60, 16, 4, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_360948954 {n : ℕ} (hlo : 360948954 ≤ n) (hhi : n ≤ 361176773) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 361176773 [40, 4, 6, 28, 20, 2, 22, 18, 12, 18, 2, 6, 4, 2, 16, 62, 0, 38, 14, 14, 74, 22, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_361176774 {n : ℕ} (hlo : 361176774 ≤ n) (hhi : n ≤ 361271754) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 361271754 [16, 10, 16, 36, 14, 0, 12, 2, 4, 0] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro n hlo hhi
  by_cases h353696214 : n ≤ 353921785
  · exact covered_353696214 (by omega) h353696214
  by_cases h353921786 : n ≤ 354147334
  · exact covered_353921786 (by omega) h353921786
  by_cases h354147335 : n ≤ 354373012
  · exact covered_354147335 (by omega) h354147335
  by_cases h354373013 : n ≤ 354598811
  · exact covered_354373013 (by omega) h354373013
  by_cases h354598812 : n ≤ 354824647
  · exact covered_354598812 (by omega) h354598812
  by_cases h354824648 : n ≤ 355050536
  · exact covered_354824648 (by omega) h354824648
  by_cases h355050537 : n ≤ 355276448
  · exact covered_355050537 (by omega) h355050537
  by_cases h355276449 : n ≤ 355502392
  · exact covered_355276449 (by omega) h355276449
  by_cases h355502393 : n ≤ 355728551
  · exact covered_355502393 (by omega) h355502393
  by_cases h355728552 : n ≤ 355954738
  · exact covered_355728552 (by omega) h355728552
  by_cases h355954739 : n ≤ 356181028
  · exact covered_355954739 (by omega) h355954739
  by_cases h356181029 : n ≤ 356407348
  · exact covered_356181029 (by omega) h356181029
  by_cases h356407349 : n ≤ 356633719
  · exact covered_356407349 (by omega) h356407349
  by_cases h356633720 : n ≤ 356860214
  · exact covered_356633720 (by omega) h356633720
  by_cases h356860215 : n ≤ 357086720
  · exact covered_356860215 (by omega) h356860215
  by_cases h357086721 : n ≤ 357313337
  · exact covered_357086721 (by omega) h357086721
  by_cases h357313338 : n ≤ 357540046
  · exact covered_357313338 (by omega) h357313338
  by_cases h357540047 : n ≤ 357766837
  · exact covered_357540047 (by omega) h357540047
  by_cases h357766838 : n ≤ 357993674
  · exact covered_357766838 (by omega) h357766838
  by_cases h357993675 : n ≤ 358220567
  · exact covered_357993675 (by omega) h357993675
  by_cases h358220568 : n ≤ 358447586
  · exact covered_358220568 (by omega) h358220568
  by_cases h358447587 : n ≤ 358674670
  · exact covered_358447587 (by omega) h358447587
  by_cases h358674671 : n ≤ 358901798
  · exact covered_358674671 (by omega) h358674671
  by_cases h358901799 : n ≤ 359129050
  · exact covered_358901799 (by omega) h358901799
  by_cases h359129051 : n ≤ 359356273
  · exact covered_359129051 (by omega) h359129051
  by_cases h359356274 : n ≤ 359583635
  · exact covered_359356274 (by omega) h359356274
  by_cases h359583636 : n ≤ 359811065
  · exact covered_359583636 (by omega) h359583636
  by_cases h359811066 : n ≤ 360038438
  · exact covered_359811066 (by omega) h359811066
  by_cases h360038439 : n ≤ 360265919
  · exact covered_360038439 (by omega) h360038439
  by_cases h360265920 : n ≤ 360493549
  · exact covered_360265920 (by omega) h360265920
  by_cases h360493550 : n ≤ 360721261
  · exact covered_360493550 (by omega) h360493550
  by_cases h360721262 : n ≤ 360948953
  · exact covered_360721262 (by omega) h360721262
  by_cases h360948954 : n ≤ 361176773
  · exact covered_360948954 (by omega) h360948954
  exact covered_361176774 (by omega) hhi
