import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-!
# Prime windows from 376,654,464 through 384,470,404
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_376654464 {n : ℕ} (hlo : 376654464 ≤ n) (hhi : n ≤ 376887206) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 376887206 [6, 34, 38, 12, 40, 14, 40, 62, 0, 0, 8, 8, 32, 2, 16, 0, 4, 20, 16, 16, 0, 2, 16, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_376887207 {n : ℕ} (hlo : 376887207 ≤ n) (hhi : n ≤ 377119918) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 377119918 [12, 16, 0, 24, 18, 2, 36, 64, 48, 20, 46, 0, 14, 2, 58, 66, 22, 38, 0, 32, 0, 16, 10, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_377119919 {n : ℕ} (hlo : 377119919 ≤ n) (hhi : n ≤ 377352817) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 377352817 [20, 2, 12, 6, 16, 8, 102, 4, 2, 36, 2, 68, 2, 22, 8, 8, 6, 0, 2, 6, 14, 0, 4, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_377352818 {n : ℕ} (hlo : 377352818 ≤ n) (hhi : n ≤ 377585690) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 377585690 [16, 4, 48, 24, 74, 10, 48, 24, 14, 14, 32, 20, 18, 20, 26, 40, 18, 42, 8, 22, 6, 22, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_377585691 {n : ℕ} (hlo : 377585691 ≤ n) (hhi : n ≤ 377818687) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 377818687 [0, 24, 46, 24, 0, 54, 6, 14, 18, 2, 44, 6, 40, 24, 14, 8, 34, 2, 18, 10, 14, 22, 12, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_377818688 {n : ℕ} (hlo : 377818688 ≤ n) (hhi : n ≤ 378051833) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 378051833 [16, 6, 24, 6, 10, 20, 16, 0, 8, 30, 4, 0, 14, 4, 2, 8, 20, 26, 24, 34, 8, 24, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_378051834 {n : ℕ} (hlo : 378051834 ≤ n) (hhi : n ≤ 378285035) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 378285035 [6, 18, 24, 46, 26, 6, 34, 6, 8, 6, 118, 0, 2, 4, 0, 4, 12, 10, 0, 8, 0, 4, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_378285036 {n : ℕ} (hlo : 378285036 ≤ n) (hhi : n ≤ 378518194) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 378518194 [30, 34, 0, 0, 6, 8, 42, 6, 48, 36, 46, 0, 26, 22, 6, 4, 68, 44, 6, 52, 26, 48, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_378518195 {n : ℕ} (hlo : 378518195 ≤ n) (hhi : n ≤ 378751525) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 378751525 [26, 0, 0, 38, 0, 6, 16, 8, 22, 4, 0, 10, 14, 30, 20, 16, 14, 68, 12, 32, 12, 2, 4, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_378751526 {n : ℕ} (hlo : 378751526 ≤ n) (hhi : n ≤ 378984899) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 378984899 [2, 2, 4, 38, 54, 18, 4, 30, 14, 6, 14, 44, 10, 2, 6, 10, 6, 4, 22, 36, 8, 36, 58, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_378984900 {n : ℕ} (hlo : 378984900 ≤ n) (hhi : n ≤ 379218328) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 379218328 [12, 78, 22, 66, 14, 30, 6, 42, 6, 14, 6, 20, 8, 22, 18, 20, 20, 4, 4, 4, 24, 4, 14, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_379218329 {n : ℕ} (hlo : 379218329 ≤ n) (hhi : n ≤ 379451851) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 379451851 [8, 26, 6, 4, 36, 8, 52, 0, 32, 0, 20, 50, 32, 2, 10, 6, 64, 2, 10, 0, 10, 40, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_379451852 {n : ℕ} (hlo : 379451852 ≤ n) (hhi : n ≤ 379685468) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 379685468 [2, 24, 8, 6, 12, 22, 18, 42, 18, 28, 6, 2, 8, 16, 0, 52, 8, 2, 22, 4, 4, 46, 0, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_379685469 {n : ℕ} (hlo : 379685469 ≤ n) (hhi : n ≤ 379919170) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 379919170 [4, 2, 10, 2, 10, 8, 60, 16, 12, 8, 26, 4, 8, 0, 14, 38, 16, 4, 4, 32, 0, 22, 20, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_379919171 {n : ℕ} (hlo : 379919171 ≤ n) (hhi : n ≤ 380152835) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 380152835 [22, 12, 4, 2, 0, 40, 6, 24, 66, 14, 14, 26, 38, 16, 8, 2, 6, 72, 46, 38, 46, 12, 2, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_380152836 {n : ℕ} (hlo : 380152836 ≤ n) (hhi : n ≤ 380386595) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 380386595 [22, 20, 12, 36, 10, 0, 72, 6, 62, 6, 2, 10, 20, 24, 20, 2, 20, 4, 40, 4, 18, 16, 32, 70] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_380386596 {n : ℕ} (hlo : 380386596 ≤ n) (hhi : n ≤ 380620391) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 380620391 [0, 40, 14, 28, 44, 52, 12, 12, 20, 0, 30, 32, 26, 4, 54, 26, 14, 28, 20, 24, 52, 10, 28, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_380620392 {n : ℕ} (hlo : 380620392 ≤ n) (hhi : n ≤ 380854327) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 380854327 [24, 2, 32, 10, 12, 0, 24, 2, 22, 44, 24, 8, 8, 14, 44, 26, 14, 4, 10, 50, 66, 8, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_380854328 {n : ℕ} (hlo : 380854328 ≤ n) (hhi : n ≤ 381088279) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 381088279 [28, 34, 54, 10, 36, 42, 0, 36, 50, 18, 38, 30, 20, 16, 0, 26, 28, 0, 0, 26, 42, 20, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_381088280 {n : ℕ} (hlo : 381088280 ≤ n) (hhi : n ≤ 381322423) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 381322423 [10, 8, 6, 12, 0, 0, 44, 24, 28, 2, 12, 38, 16, 30, 2, 10, 24, 4, 20, 16, 0, 14, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_381322424 {n : ℕ} (hlo : 381322424 ≤ n) (hhi : n ≤ 381556618) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 381556618 [4, 32, 30, 0, 2, 16, 2, 12, 10, 24, 8, 56, 16, 42, 38, 8, 2, 2, 4, 10, 6, 2, 4, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_381556619 {n : ℕ} (hlo : 381556619 ≤ n) (hhi : n ≤ 381790906) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 381790906 [8, 0, 16, 2, 4, 32, 6, 22, 2, 4, 8, 8, 40, 2, 2, 50, 32, 8, 16, 28, 14, 0, 20, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_381790907 {n : ℕ} (hlo : 381790907 ≤ n) (hhi : n ≤ 382025297) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 382025297 [14, 16, 12, 2, 18, 16, 6, 14, 16, 18, 8, 4, 18, 10, 8, 0, 8, 4, 14, 0, 2, 46, 0, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_382025298 {n : ℕ} (hlo : 382025298 ≤ n) (hhi : n ≤ 382259615) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 382259615 [18, 34, 16, 56, 4, 36, 84, 0, 36, 18, 34, 20, 2, 30, 10, 38, 20, 8, 10, 4, 32, 0, 2, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_382259616 {n : ℕ} (hlo : 382259616 ≤ n) (hhi : n ≤ 382494088) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 382494088 [12, 2, 2, 4, 26, 4, 2, 12, 6, 54, 0, 34, 18, 22, 14, 50, 2, 42, 34, 6, 22, 8, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_382494089 {n : ℕ} (hlo : 382494089 ≤ n) (hhi : n ≤ 382728658) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 382728658 [4, 2, 32, 4, 14, 16, 26, 24, 30, 0, 14, 12, 2, 10, 24, 2, 22, 24, 10, 10, 22, 24, 10, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_382728659 {n : ℕ} (hlo : 382728659 ≤ n) (hhi : n ≤ 382963304) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 382963304 [8, 10, 0, 32, 6, 28, 0, 20, 6, 6, 18, 4, 8, 12, 2, 10, 8, 12, 10, 10, 36, 34, 40, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_382963305 {n : ℕ} (hlo : 382963305 ≤ n) (hhi : n ≤ 383198014) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 383198014 [10, 6, 42, 16, 12, 2, 0, 12, 54, 18, 6, 14, 38, 2, 32, 14, 4, 2, 26, 0, 32, 0, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_383198015 {n : ℕ} (hlo : 383198015 ≤ n) (hhi : n ≤ 383432711) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 383432711 [10, 46, 30, 22, 80, 72, 6, 0, 6, 10, 8, 10, 8, 2, 26, 0, 4, 18, 24, 40, 2, 0, 38, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_383432712 {n : ℕ} (hlo : 383432712 ≤ n) (hhi : n ≤ 383667544) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 383667544 [24, 14, 18, 30, 2, 16, 8, 34, 0, 8, 8, 0, 22, 18, 2, 20, 2, 20, 24, 14, 28, 22, 10, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_383667545 {n : ℕ} (hlo : 383667545 ≤ n) (hhi : n ≤ 383902495) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 383902495 [22, 22, 4, 2, 6, 22, 2, 0, 4, 12, 4, 20, 14, 0, 2, 20, 8, 10, 44, 4, 0, 50, 12, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_383902496 {n : ℕ} (hlo : 383902496 ≤ n) (hhi : n ≤ 384137363) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 384137363 [32, 0, 40, 18, 74, 16, 24, 54, 12, 24, 98, 26, 22, 12, 10, 6, 22, 20, 44, 6, 8, 6, 16, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_384137364 {n : ℕ} (hlo : 384137364 ≤ n) (hhi : n ≤ 384372434) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 384372434 [16, 10, 26, 16, 6, 18, 6, 0, 12, 2, 8, 0, 8, 4, 14, 8, 30, 8, 6, 52, 10, 82, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_384372435 {n : ℕ} (hlo : 384372435 ≤ n) (hhi : n ≤ 384470404) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 384470404 [0, 56, 6, 18, 6, 8, 10, 20, 10, 6] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro n hlo hhi
  by_cases h376654464 : n ≤ 376887206
  · exact covered_376654464 (by omega) h376654464
  by_cases h376887207 : n ≤ 377119918
  · exact covered_376887207 (by omega) h376887207
  by_cases h377119919 : n ≤ 377352817
  · exact covered_377119919 (by omega) h377119919
  by_cases h377352818 : n ≤ 377585690
  · exact covered_377352818 (by omega) h377352818
  by_cases h377585691 : n ≤ 377818687
  · exact covered_377585691 (by omega) h377585691
  by_cases h377818688 : n ≤ 378051833
  · exact covered_377818688 (by omega) h377818688
  by_cases h378051834 : n ≤ 378285035
  · exact covered_378051834 (by omega) h378051834
  by_cases h378285036 : n ≤ 378518194
  · exact covered_378285036 (by omega) h378285036
  by_cases h378518195 : n ≤ 378751525
  · exact covered_378518195 (by omega) h378518195
  by_cases h378751526 : n ≤ 378984899
  · exact covered_378751526 (by omega) h378751526
  by_cases h378984900 : n ≤ 379218328
  · exact covered_378984900 (by omega) h378984900
  by_cases h379218329 : n ≤ 379451851
  · exact covered_379218329 (by omega) h379218329
  by_cases h379451852 : n ≤ 379685468
  · exact covered_379451852 (by omega) h379451852
  by_cases h379685469 : n ≤ 379919170
  · exact covered_379685469 (by omega) h379685469
  by_cases h379919171 : n ≤ 380152835
  · exact covered_379919171 (by omega) h379919171
  by_cases h380152836 : n ≤ 380386595
  · exact covered_380152836 (by omega) h380152836
  by_cases h380386596 : n ≤ 380620391
  · exact covered_380386596 (by omega) h380386596
  by_cases h380620392 : n ≤ 380854327
  · exact covered_380620392 (by omega) h380620392
  by_cases h380854328 : n ≤ 381088279
  · exact covered_380854328 (by omega) h380854328
  by_cases h381088280 : n ≤ 381322423
  · exact covered_381088280 (by omega) h381088280
  by_cases h381322424 : n ≤ 381556618
  · exact covered_381322424 (by omega) h381322424
  by_cases h381556619 : n ≤ 381790906
  · exact covered_381556619 (by omega) h381556619
  by_cases h381790907 : n ≤ 382025297
  · exact covered_381790907 (by omega) h381790907
  by_cases h382025298 : n ≤ 382259615
  · exact covered_382025298 (by omega) h382025298
  by_cases h382259616 : n ≤ 382494088
  · exact covered_382259616 (by omega) h382259616
  by_cases h382494089 : n ≤ 382728658
  · exact covered_382494089 (by omega) h382494089
  by_cases h382728659 : n ≤ 382963304
  · exact covered_382728659 (by omega) h382728659
  by_cases h382963305 : n ≤ 383198014
  · exact covered_382963305 (by omega) h382963305
  by_cases h383198015 : n ≤ 383432711
  · exact covered_383198015 (by omega) h383198015
  by_cases h383432712 : n ≤ 383667544
  · exact covered_383432712 (by omega) h383432712
  by_cases h383667545 : n ≤ 383902495
  · exact covered_383667545 (by omega) h383667545
  by_cases h383902496 : n ≤ 384137363
  · exact covered_383902496 (by omega) h383902496
  by_cases h384137364 : n ≤ 384372434
  · exact covered_384137364 (by omega) h384137364
  exact covered_384372435 (by omega) hhi
