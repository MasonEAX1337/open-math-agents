import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-!
# Prime windows from 338,804,691 through 346,210,579
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_338804691 {n : ℕ} (hlo : 338804691 ≤ n) (hhi : n ≤ 339025466) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 339025466 [0, 0, 10, 2, 4, 10, 14, 20, 6, 14, 14, 2, 8, 18, 4, 14, 10, 6, 50, 12, 28, 16, 8, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_339025467 {n : ℕ} (hlo : 339025467 ≤ n) (hhi : n ≤ 339246308) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 339246308 [22, 14, 34, 8, 0, 6, 4, 6, 8, 4, 0, 16, 8, 2, 22, 6, 2, 4, 6, 38, 4, 14, 6, 90] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_339246309 {n : ℕ} (hlo : 339246309 ≤ n) (hhi : n ≤ 339467268) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 339467268 [16, 2, 10, 30, 6, 26, 4, 2, 6, 2, 4, 26, 2, 10, 26, 0, 8, 0, 4, 14, 4, 2, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_339467269 {n : ℕ} (hlo : 339467269 ≤ n) (hhi : n ≤ 339688169) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 339688169 [26, 6, 28, 8, 0, 24, 32, 8, 4, 2, 8, 18, 4, 70, 38, 22, 0, 64, 26, 28, 18, 12, 10, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_339688170 {n : ℕ} (hlo : 339688170 ≤ n) (hhi : n ≤ 339909197) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 339909197 [22, 2, 0, 0, 4, 16, 8, 6, 14, 28, 2, 60, 16, 4, 16, 8, 0, 46, 10, 82, 4, 28, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_339909198 {n : ℕ} (hlo : 339909198 ≤ n) (hhi : n ≤ 340130352) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 340130352 [24, 6, 4, 14, 60, 0, 8, 2, 16, 2, 18, 16, 0, 6, 16, 14, 10, 10, 10, 12, 2, 0, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_340130353 {n : ℕ} (hlo : 340130353 ≤ n) (hhi : n ≤ 340351581) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 340351581 [2, 36, 48, 10, 6, 28, 0, 2, 22, 0, 2, 16, 6, 10, 18, 14, 0, 2, 6, 8, 10, 6, 18, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_340351582 {n : ℕ} (hlo : 340351582 ≤ n) (hhi : n ≤ 340572893) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 340572893 [20, 4, 8, 10, 12, 40, 6, 10, 2, 2, 20, 2, 2, 4, 4, 14, 4, 4, 24, 2, 6, 4, 2, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_340572894 {n : ℕ} (hlo : 340572894 ≤ n) (hhi : n ≤ 340794176) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 340794176 [6, 4, 32, 0, 12, 8, 38, 2, 2, 14, 2, 20, 6, 30, 28, 40, 14, 30, 10, 14, 22, 60, 42, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_340794177 {n : ℕ} (hlo : 340794177 ≤ n) (hhi : n ≤ 341015528) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 341015528 [0, 4, 2, 40, 2, 6, 16, 0, 4, 8, 2, 14, 14, 58, 52, 16, 2, 30, 22, 40, 52, 48, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_341015529 {n : ℕ} (hlo : 341015529 ≤ n) (hhi : n ≤ 341236988) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 341236988 [18, 36, 6, 0, 18, 14, 56, 2, 20, 18, 4, 14, 6, 0, 40, 2, 4, 0, 40, 14, 30, 10, 0, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_341236989 {n : ℕ} (hlo : 341236989 ≤ n) (hhi : n ≤ 341458521) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 341458521 [6, 16, 0, 18, 24, 22, 0, 62, 50, 4, 36, 8, 8, 12, 4, 4, 10, 4, 34, 8, 18, 6, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_341458522 {n : ℕ} (hlo : 341458522 ≤ n) (hhi : n ≤ 341680179) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 341680179 [0, 12, 12, 2, 10, 10, 12, 32, 8, 16, 18, 22, 8, 8, 18, 2, 18, 4, 20, 4, 28, 0, 2, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_341680180 {n : ℕ} (hlo : 341680180 ≤ n) (hhi : n ≤ 341901776) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 341901776 [8, 0, 52, 8, 12, 72, 28, 26, 12, 8, 2, 20, 22, 28, 22, 38, 28, 22, 10, 12, 80, 8, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_341901777 {n : ℕ} (hlo : 341901777 ≤ n) (hhi : n ≤ 342123470) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 342123470 [94, 2, 0, 0, 6, 54, 50, 10, 38, 6, 2, 8, 10, 16, 16, 2, 12, 10, 4, 58, 14, 38, 36, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_342123471 {n : ℕ} (hlo : 342123471 ≤ n) (hhi : n ≤ 342345210) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 342345210 [60, 10, 30, 42, 62, 18, 10, 8, 2, 2, 0, 8, 74, 16, 52, 24, 26, 6, 32, 6, 20, 18, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_342345211 {n : ℕ} (hlo : 342345211 ≤ n) (hhi : n ≤ 342567059) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 342567059 [0, 36, 6, 30, 8, 26, 20, 0, 22, 0, 16, 62, 6, 40, 0, 26, 10, 4, 24, 8, 6, 36, 42, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_342567060 {n : ℕ} (hlo : 342567060 ≤ n) (hhi : n ≤ 342789036) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 342789036 [6, 0, 16, 0, 36, 20, 14, 14, 40, 14, 0, 16, 6, 28, 6, 2, 22, 18, 4, 52, 4, 12, 16, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_342789037 {n : ℕ} (hlo : 342789037 ≤ n) (hhi : n ≤ 343011011) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 343011011 [42, 8, 24, 0, 10, 4, 2, 42, 16, 12, 22, 14, 2, 16, 58, 2, 0, 20, 10, 40, 0, 108, 4, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_343011012 {n : ℕ} (hlo : 343011012 ≤ n) (hhi : n ≤ 343233104) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 343233104 [0, 4, 0, 8, 6, 44, 36, 4, 8, 38, 6, 14, 4, 46, 8, 18, 4, 22, 40, 38, 22, 36, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_343233105 {n : ℕ} (hlo : 343233105 ≤ n) (hhi : n ≤ 343455293) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 343455293 [12, 18, 16, 18, 44, 6, 16, 12, 16, 0, 32, 2, 20, 4, 16, 18, 50, 0, 16, 8, 4, 0, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_343455294 {n : ℕ} (hlo : 343455294 ≤ n) (hhi : n ≤ 343677540) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 343677540 [4, 18, 14, 10, 30, 2, 50, 2, 4, 38, 24, 28, 6, 16, 0, 22, 8, 22, 4, 34, 46, 12, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_343677541 {n : ℕ} (hlo : 343677541 ≤ n) (hhi : n ≤ 343899882) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 343899882 [32, 22, 0, 8, 6, 62, 14, 0, 14, 22, 0, 8, 10, 4, 2, 16, 4, 36, 22, 4, 32, 8, 16, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_343899883 {n : ℕ} (hlo : 343899883 ≤ n) (hhi : n ≤ 344122257) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 344122257 [18, 0, 2, 42, 46, 50, 8, 14, 4, 24, 22, 14, 8, 4, 20, 0, 38, 18, 28, 4, 32, 8, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_344122258 {n : ℕ} (hlo : 344122258 ≤ n) (hhi : n ≤ 344344710) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 344344710 [6, 14, 0, 18, 18, 8, 6, 4, 2, 24, 14, 10, 24, 4, 42, 22, 4, 124, 14, 6, 10, 34, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_344344711 {n : ℕ} (hlo : 344344711 ≤ n) (hhi : n ≤ 344567192) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 344567192 [8, 40, 12, 12, 24, 28, 6, 14, 38, 62, 10, 0, 28, 40, 2, 64, 4, 10, 36, 2, 16, 14, 6, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_344567193 {n : ℕ} (hlo : 344567193 ≤ n) (hhi : n ≤ 344789838) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 344789838 [6, 0, 16, 2, 0, 24, 26, 2, 22, 6, 34, 38, 2, 10, 4, 4, 28, 4, 2, 6, 26, 8, 0, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_344789839 {n : ℕ} (hlo : 344789839 ≤ n) (hhi : n ≤ 345012564) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 345012564 [18, 2, 6, 0, 4, 20, 8, 2, 4, 12, 4, 0, 40, 10, 10, 14, 18, 34, 4, 4, 8, 20, 34, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_345012565 {n : ℕ} (hlo : 345012565 ≤ n) (hhi : n ≤ 345235284) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 345235284 [6, 0, 36, 24, 38, 14, 14, 12, 8, 2, 26, 10, 0, 4, 84, 2, 34, 4, 36, 56, 36, 6, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_345235285 {n : ℕ} (hlo : 345235285 ≤ n) (hhi : n ≤ 345458102) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 345458102 [6, 2, 4, 6, 12, 38, 8, 4, 20, 8, 14, 0, 34, 8, 60, 26, 0, 2, 10, 28, 0, 4, 92, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_345458103 {n : ℕ} (hlo : 345458103 ≤ n) (hhi : n ≤ 345680987) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 345680987 [4, 26, 12, 24, 0, 20, 8, 0, 10, 12, 8, 32, 34, 22, 68, 0, 8, 22, 6, 8, 16, 22, 20, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_345680988 {n : ℕ} (hlo : 345680988 ≤ n) (hhi : n ≤ 345903945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 345903945 [58, 84, 2, 0, 16, 18, 4, 2, 0, 16, 6, 16, 2, 6, 28, 4, 12, 8, 18, 8, 18, 50, 14, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_345903946 {n : ℕ} (hlo : 345903946 ≤ n) (hhi : n ≤ 346126923) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 346126923 [2, 6, 36, 30, 18, 12, 20, 20, 0, 2, 8, 26, 46, 8, 10, 20, 18, 14, 48, 16, 2, 16, 98, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_346126924 {n : ℕ} (hlo : 346126924 ≤ n) (hhi : n ≤ 346210579) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 346210579 [78, 8, 30, 0, 4, 8, 0, 16, 6] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n hlo hhi
  by_cases h338804691 : n ≤ 339025466
  · exact covered_338804691 (by omega) h338804691
  by_cases h339025467 : n ≤ 339246308
  · exact covered_339025467 (by omega) h339025467
  by_cases h339246309 : n ≤ 339467268
  · exact covered_339246309 (by omega) h339246309
  by_cases h339467269 : n ≤ 339688169
  · exact covered_339467269 (by omega) h339467269
  by_cases h339688170 : n ≤ 339909197
  · exact covered_339688170 (by omega) h339688170
  by_cases h339909198 : n ≤ 340130352
  · exact covered_339909198 (by omega) h339909198
  by_cases h340130353 : n ≤ 340351581
  · exact covered_340130353 (by omega) h340130353
  by_cases h340351582 : n ≤ 340572893
  · exact covered_340351582 (by omega) h340351582
  by_cases h340572894 : n ≤ 340794176
  · exact covered_340572894 (by omega) h340572894
  by_cases h340794177 : n ≤ 341015528
  · exact covered_340794177 (by omega) h340794177
  by_cases h341015529 : n ≤ 341236988
  · exact covered_341015529 (by omega) h341015529
  by_cases h341236989 : n ≤ 341458521
  · exact covered_341236989 (by omega) h341236989
  by_cases h341458522 : n ≤ 341680179
  · exact covered_341458522 (by omega) h341458522
  by_cases h341680180 : n ≤ 341901776
  · exact covered_341680180 (by omega) h341680180
  by_cases h341901777 : n ≤ 342123470
  · exact covered_341901777 (by omega) h341901777
  by_cases h342123471 : n ≤ 342345210
  · exact covered_342123471 (by omega) h342123471
  by_cases h342345211 : n ≤ 342567059
  · exact covered_342345211 (by omega) h342345211
  by_cases h342567060 : n ≤ 342789036
  · exact covered_342567060 (by omega) h342567060
  by_cases h342789037 : n ≤ 343011011
  · exact covered_342789037 (by omega) h342789037
  by_cases h343011012 : n ≤ 343233104
  · exact covered_343011012 (by omega) h343011012
  by_cases h343233105 : n ≤ 343455293
  · exact covered_343233105 (by omega) h343233105
  by_cases h343455294 : n ≤ 343677540
  · exact covered_343455294 (by omega) h343455294
  by_cases h343677541 : n ≤ 343899882
  · exact covered_343677541 (by omega) h343677541
  by_cases h343899883 : n ≤ 344122257
  · exact covered_343899883 (by omega) h343899883
  by_cases h344122258 : n ≤ 344344710
  · exact covered_344122258 (by omega) h344122258
  by_cases h344344711 : n ≤ 344567192
  · exact covered_344344711 (by omega) h344344711
  by_cases h344567193 : n ≤ 344789838
  · exact covered_344567193 (by omega) h344567193
  by_cases h344789839 : n ≤ 345012564
  · exact covered_344789839 (by omega) h344789839
  by_cases h345012565 : n ≤ 345235284
  · exact covered_345012565 (by omega) h345012565
  by_cases h345235285 : n ≤ 345458102
  · exact covered_345235285 (by omega) h345235285
  by_cases h345458103 : n ≤ 345680987
  · exact covered_345458103 (by omega) h345458103
  by_cases h345680988 : n ≤ 345903945
  · exact covered_345680988 (by omega) h345680988
  by_cases h345903946 : n ≤ 346126923
  · exact covered_345903946 (by omega) h345903946
  exact covered_346126924 (by omega) hhi
