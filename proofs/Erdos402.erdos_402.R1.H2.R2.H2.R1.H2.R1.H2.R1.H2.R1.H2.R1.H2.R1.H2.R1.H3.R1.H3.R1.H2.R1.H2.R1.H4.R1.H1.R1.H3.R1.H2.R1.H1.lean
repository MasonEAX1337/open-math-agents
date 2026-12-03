import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-!
# Prime windows from 237,271,336 through 243,474,622
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_237271336 {n : ℕ} (hlo : 237271336 ≤ n) (hhi : n ≤ 237456103) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 237456103 [2, 22, 20, 6, 2, 12, 2, 0, 14, 38, 4, 8, 4, 2, 34, 6, 24, 10, 20, 2, 2, 0, 20, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_237456104 {n : ℕ} (hlo : 237456104 ≤ n) (hhi : n ≤ 237640849) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 237640849 [4, 4, 20, 4, 0, 34, 16, 52, 2, 0, 14, 34, 36, 0, 24, 18, 14, 6, 52, 0, 94, 6, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_237640850 {n : ℕ} (hlo : 237640850 ≤ n) (hhi : n ≤ 237825741) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 237825741 [8, 10, 0, 2, 34, 22, 28, 0, 28, 10, 8, 4, 2, 0, 4, 12, 54, 8, 4, 12, 40, 0, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_237825742 {n : ℕ} (hlo : 237825742 ≤ n) (hhi : n ≤ 238010640) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 238010640 [2, 4, 44, 18, 2, 36, 20, 4, 18, 4, 2, 22, 30, 2, 4, 6, 8, 56, 18, 16, 18, 20, 44, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_238010641 {n : ℕ} (hlo : 238010641 ≤ n) (hhi : n ≤ 238195618) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 238195618 [20, 44, 30, 14, 10, 24, 20, 10, 30, 40, 2, 12, 46, 0, 18, 8, 6, 24, 8, 14, 2, 22, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_238195619 {n : ℕ} (hlo : 238195619 ≤ n) (hhi : n ≤ 238380610) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 238380610 [4, 16, 2, 52, 16, 4, 0, 2, 0, 30, 18, 16, 104, 28, 12, 18, 30, 16, 18, 2, 50, 2, 8, 80] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_238380611 {n : ℕ} (hlo : 238380611 ≤ n) (hhi : n ≤ 238565683) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 238565683 [4, 20, 28, 16, 0, 44, 0, 32, 34, 24, 36, 2, 16, 0, 66, 0, 24, 20, 34, 6, 34, 48, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_238565684 {n : ℕ} (hlo : 238565684 ≤ n) (hhi : n ≤ 238750915) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 238750915 [8, 6, 22, 4, 10, 8, 0, 8, 4, 8, 10, 30, 6, 18, 8, 24, 4, 2, 4, 54, 50, 14, 10, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_238750916 {n : ℕ} (hlo : 238750916 ≤ n) (hhi : n ≤ 238936227) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 238936227 [8, 30, 4, 20, 22, 4, 10, 4, 40, 6, 14, 18, 4, 42, 2, 16, 0, 2, 8, 10, 2, 26, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_238936228 {n : ℕ} (hlo : 238936228 ≤ n) (hhi : n ≤ 239121565) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 239121565 [14, 2, 36, 16, 14, 0, 4, 26, 4, 32, 0, 24, 24, 0, 0, 54, 12, 42, 4, 42, 8, 34, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_239121566 {n : ℕ} (hlo : 239121566 ≤ n) (hhi : n ≤ 239307010) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 239307010 [4, 16, 34, 56, 4, 4, 18, 14, 6, 18, 12, 0, 6, 0, 16, 26, 10, 8, 8, 22, 0, 2, 28, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_239307011 {n : ℕ} (hlo : 239307011 ≤ n) (hhi : n ≤ 239492502) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 239492502 [8, 76, 10, 4, 10, 12, 14, 28, 4, 18, 0, 12, 18, 24, 26, 18, 16, 16, 14, 6, 2, 2, 40, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_239492503 {n : ℕ} (hlo : 239492503 ≤ n) (hhi : n ≤ 239678047) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 239678047 [14, 28, 10, 26, 22, 6, 20, 46, 24, 12, 22, 32, 18, 42, 6, 0, 22, 14, 22, 0, 10, 0, 8, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_239678048 {n : ℕ} (hlo : 239678048 ≤ n) (hhi : n ≤ 239863708) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 239863708 [4, 8, 12, 4, 4, 16, 10, 32, 10, 30, 2, 30, 12, 34, 14, 4, 0, 14, 64, 8, 18, 4, 6, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_239863709 {n : ℕ} (hlo : 239863709 ≤ n) (hhi : n ≤ 240049416) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 240049416 [16, 2, 46, 6, 14, 0, 4, 68, 10, 2, 4, 8, 22, 12, 8, 0, 4, 34, 32, 24, 4, 2, 6, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_240049417 {n : ℕ} (hlo : 240049417 ≤ n) (hhi : n ≤ 240235119) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 240235119 [36, 12, 38, 4, 40, 10, 10, 18, 10, 24, 4, 0, 44, 24, 84, 40, 6, 22, 62, 30, 16, 0, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_240235120 {n : ℕ} (hlo : 240235120 ≤ n) (hhi : n ≤ 240421021) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 240421021 [0, 18, 2, 4, 0, 26, 18, 16, 4, 12, 0, 16, 24, 8, 24, 10, 18, 16, 20, 2, 14, 6, 32, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_240421022 {n : ℕ} (hlo : 240421022 ≤ n) (hhi : n ≤ 240606961) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 240606961 [2, 28, 16, 4, 46, 0, 28, 2, 10, 0, 8, 36, 34, 24, 2, 0, 24, 26, 20, 24, 8, 2, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_240606962 {n : ℕ} (hlo : 240606962 ≤ n) (hhi : n ≤ 240792897) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 240792897 [2, 4, 28, 18, 14, 0, 32, 16, 4, 32, 6, 78, 42, 0, 12, 48, 4, 8, 58, 12, 44, 8, 22, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_240792898 {n : ℕ} (hlo : 240792898 ≤ n) (hhi : n ≤ 240979008) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 240979008 [18, 0, 16, 22, 10, 2, 4, 6, 28, 0, 22, 0, 8, 28, 2, 12, 0, 20, 14, 20, 12, 16, 8, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_240979009 {n : ℕ} (hlo : 240979009 ≤ n) (hhi : n ≤ 241165173) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 241165173 [54, 14, 6, 16, 2, 0, 10, 8, 0, 8, 2, 4, 32, 4, 0, 0, 24, 20, 0, 38, 14, 44, 20, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_241165174 {n : ℕ} (hlo : 241165174 ≤ n) (hhi : n ≤ 241351417) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 241351417 [24, 14, 10, 4, 48, 2, 6, 2, 30, 4, 12, 36, 0, 10, 12, 30, 26, 4, 4, 2, 0, 22, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_241351418 {n : ℕ} (hlo : 241351418 ≤ n) (hhi : n ≤ 241537711) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 241537711 [8, 16, 2, 10, 22, 4, 6, 38, 10, 6, 6, 18, 0, 18, 28, 2, 10, 18, 14, 70, 6, 34, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_241537712 {n : ℕ} (hlo : 241537712 ≤ n) (hhi : n ≤ 241724107) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 241724107 [4, 14, 4, 4, 32, 34, 10, 0, 4, 4, 0, 0, 4, 20, 0, 16, 12, 12, 10, 36, 26, 10, 2, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_241724108 {n : ℕ} (hlo : 241724108 ≤ n) (hhi : n ≤ 241910578) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 241910578 [2, 20, 0, 8, 10, 0, 10, 14, 0, 2, 2, 18, 6, 10, 48, 14, 16, 12, 10, 14, 12, 58, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_241910579 {n : ℕ} (hlo : 241910579 ≤ n) (hhi : n ≤ 242097069) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 242097069 [26, 28, 4, 2, 0, 2, 0, 2, 72, 10, 10, 20, 10, 2, 0, 10, 20, 36, 20, 30, 20, 2, 34, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_242097070 {n : ℕ} (hlo : 242097070 ≤ n) (hhi : n ≤ 242283612) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 242283612 [32, 20, 38, 16, 18, 4, 20, 30, 2, 24, 34, 62, 10, 0, 6, 30, 8, 4, 4, 48, 8, 16, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_242283613 {n : ℕ} (hlo : 242283613 ≤ n) (hhi : n ≤ 242470224) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 242470224 [8, 12, 40, 90, 16, 28, 10, 26, 16, 0, 12, 0, 30, 18, 22, 26, 0, 34, 8, 10, 8, 26, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_242470225 {n : ℕ} (hlo : 242470225 ≤ n) (hhi : n ≤ 242656984) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 242656984 [2, 6, 10, 28, 6, 8, 0, 4, 16, 16, 0, 6, 22, 0, 2, 0, 6, 78, 30, 4, 2, 0, 52, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_242656985 {n : ℕ} (hlo : 242656985 ≤ n) (hhi : n ≤ 242843746) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 242843746 [2, 32, 0, 2, 18, 22, 10, 4, 20, 18, 10, 54, 8, 6, 30, 6, 28, 44, 0, 16, 2, 0, 44, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_242843747 {n : ℕ} (hlo : 242843747 ≤ n) (hhi : n ≤ 243030583) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 243030583 [14, 4, 2, 10, 12, 46, 40, 8, 4, 12, 0, 40, 66, 2, 28, 12, 38, 10, 4, 0, 4, 30, 46, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_243030584 {n : ℕ} (hlo : 243030584 ≤ n) (hhi : n ≤ 243217489) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 243217489 [8, 10, 8, 22, 24, 20, 16, 28, 18, 2, 0, 8, 0, 34, 2, 0, 10, 12, 98, 40, 54, 2, 2, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_243217490 {n : ℕ} (hlo : 243217490 ≤ n) (hhi : n ≤ 243404547) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 243404547 [20, 4, 2, 6, 10, 4, 2, 4, 10, 4, 6, 20, 10, 14, 60, 10, 24, 2, 0, 34, 0, 14, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_243404548 {n : ℕ} (hlo : 243404548 ≤ n) (hhi : n ≤ 243474622) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 243474622 [12, 82, 44, 4, 58, 24, 10, 50, 0] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h237271336 : n ≤ 237456103
  · exact covered_237271336 (by omega) h237271336
  by_cases h237456104 : n ≤ 237640849
  · exact covered_237456104 (by omega) h237456104
  by_cases h237640850 : n ≤ 237825741
  · exact covered_237640850 (by omega) h237640850
  by_cases h237825742 : n ≤ 238010640
  · exact covered_237825742 (by omega) h237825742
  by_cases h238010641 : n ≤ 238195618
  · exact covered_238010641 (by omega) h238010641
  by_cases h238195619 : n ≤ 238380610
  · exact covered_238195619 (by omega) h238195619
  by_cases h238380611 : n ≤ 238565683
  · exact covered_238380611 (by omega) h238380611
  by_cases h238565684 : n ≤ 238750915
  · exact covered_238565684 (by omega) h238565684
  by_cases h238750916 : n ≤ 238936227
  · exact covered_238750916 (by omega) h238750916
  by_cases h238936228 : n ≤ 239121565
  · exact covered_238936228 (by omega) h238936228
  by_cases h239121566 : n ≤ 239307010
  · exact covered_239121566 (by omega) h239121566
  by_cases h239307011 : n ≤ 239492502
  · exact covered_239307011 (by omega) h239307011
  by_cases h239492503 : n ≤ 239678047
  · exact covered_239492503 (by omega) h239492503
  by_cases h239678048 : n ≤ 239863708
  · exact covered_239678048 (by omega) h239678048
  by_cases h239863709 : n ≤ 240049416
  · exact covered_239863709 (by omega) h239863709
  by_cases h240049417 : n ≤ 240235119
  · exact covered_240049417 (by omega) h240049417
  by_cases h240235120 : n ≤ 240421021
  · exact covered_240235120 (by omega) h240235120
  by_cases h240421022 : n ≤ 240606961
  · exact covered_240421022 (by omega) h240421022
  by_cases h240606962 : n ≤ 240792897
  · exact covered_240606962 (by omega) h240606962
  by_cases h240792898 : n ≤ 240979008
  · exact covered_240792898 (by omega) h240792898
  by_cases h240979009 : n ≤ 241165173
  · exact covered_240979009 (by omega) h240979009
  by_cases h241165174 : n ≤ 241351417
  · exact covered_241165174 (by omega) h241165174
  by_cases h241351418 : n ≤ 241537711
  · exact covered_241351418 (by omega) h241351418
  by_cases h241537712 : n ≤ 241724107
  · exact covered_241537712 (by omega) h241537712
  by_cases h241724108 : n ≤ 241910578
  · exact covered_241724108 (by omega) h241724108
  by_cases h241910579 : n ≤ 242097069
  · exact covered_241910579 (by omega) h241910579
  by_cases h242097070 : n ≤ 242283612
  · exact covered_242097070 (by omega) h242097070
  by_cases h242283613 : n ≤ 242470224
  · exact covered_242283613 (by omega) h242283613
  by_cases h242470225 : n ≤ 242656984
  · exact covered_242470225 (by omega) h242470225
  by_cases h242656985 : n ≤ 242843746
  · exact covered_242656985 (by omega) h242656985
  by_cases h242843747 : n ≤ 243030583
  · exact covered_242843747 (by omega) h242843747
  by_cases h243030584 : n ≤ 243217489
  · exact covered_243030584 (by omega) h243030584
  by_cases h243217490 : n ≤ 243404547
  · exact covered_243217490 (by omega) h243217490
  exact covered_243404548 (by omega) hhi
