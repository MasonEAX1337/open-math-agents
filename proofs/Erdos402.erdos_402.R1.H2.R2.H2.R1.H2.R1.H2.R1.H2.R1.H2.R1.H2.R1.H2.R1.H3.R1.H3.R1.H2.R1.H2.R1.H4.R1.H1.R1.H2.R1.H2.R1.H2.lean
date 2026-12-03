import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
# Prime windows from 174,284,518 through 179,612,682
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_174284518 {n : ℕ} (hlo : 174284518 ≤ n) (hhi : n ≤ 174442753) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 174442753 [18, 34, 0, 14, 12, 58, 14, 10, 0, 12, 84, 28, 14, 66, 0, 16, 8, 6, 4, 2, 30, 28, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_174442754 {n : ℕ} (hlo : 174442754 ≤ n) (hhi : n ≤ 174601173) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 174601173 [4, 4, 2, 30, 10, 26, 0, 4, 4, 6, 0, 0, 6, 12, 4, 12, 6, 20, 8, 4, 44, 14, 14, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_174601174 {n : ℕ} (hlo : 174601174 ≤ n) (hhi : n ≤ 174759573) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 174759573 [20, 2, 40, 0, 2, 22, 6, 14, 16, 2, 16, 48, 2, 24, 18, 16, 44, 50, 0, 50, 4, 6, 10, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_174759574 {n : ℕ} (hlo : 174759574 ≤ n) (hhi : n ≤ 174918067) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 174918067 [24, 12, 46, 44, 30, 4, 16, 8, 0, 16, 60, 8, 4, 2, 4, 12, 8, 14, 2, 0, 28, 26, 2, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_174918068 {n : ℕ} (hlo : 174918068 ≤ n) (hhi : n ≤ 175076656) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 175076656 [2, 12, 4, 34, 26, 6, 2, 34, 6, 4, 42, 0, 8, 6, 4, 26, 10, 22, 6, 22, 2, 2, 20, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_175076657 {n : ℕ} (hlo : 175076657 ≤ n) (hhi : n ≤ 175235314) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 175235314 [10, 8, 22, 36, 4, 20, 10, 4, 4, 14, 36, 46, 32, 0, 12, 0, 6, 14, 8, 14, 26, 14, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_175235315 {n : ℕ} (hlo : 175235315 ≤ n) (hhi : n ≤ 175394017) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 175394017 [16, 10, 32, 30, 2, 16, 6, 4, 10, 58, 8, 10, 6, 44, 0, 0, 16, 10, 42, 34, 14, 26, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_175394018 {n : ℕ} (hlo : 175394018 ≤ n) (hhi : n ≤ 175552795) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 175552795 [44, 4, 60, 4, 20, 22, 18, 52, 8, 2, 22, 8, 4, 6, 20, 6, 0, 18, 16, 12, 32, 2, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_175552796 {n : ℕ} (hlo : 175552796 ≤ n) (hhi : n ≤ 175711642) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 175711642 [2, 22, 40, 12, 64, 4, 40, 20, 52, 12, 8, 16, 20, 4, 2, 34, 0, 22, 6, 4, 2, 0, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_175711643 {n : ℕ} (hlo : 175711643 ≤ n) (hhi : n ≤ 175870597) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 175870597 [2, 4, 16, 4, 0, 16, 14, 12, 74, 6, 18, 0, 2, 10, 2, 6, 0, 2, 32, 32, 2, 26, 14, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_175870598 {n : ℕ} (hlo : 175870598 ≤ n) (hhi : n ≤ 176029590) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 176029590 [2, 58, 22, 6, 2, 12, 58, 4, 2, 18, 32, 10, 8, 34, 2, 18, 46, 32, 4, 6, 2, 8, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_176029591 {n : ℕ} (hlo : 176029591 ≤ n) (hhi : n ≤ 176188677) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 176188677 [8, 4, 2, 24, 16, 10, 4, 52, 14, 12, 0, 12, 30, 0, 14, 10, 18, 10, 2, 38, 14, 0, 38, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_176188678 {n : ℕ} (hlo : 176188678 ≤ n) (hhi : n ≤ 176347809) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 176347809 [2, 56, 10, 18, 4, 14, 24, 22, 26, 6, 50, 12, 4, 8, 4, 8, 0, 30, 20, 16, 2, 38, 2, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_176347810 {n : ℕ} (hlo : 176347810 ≤ n) (hhi : n ≤ 176506959) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 176506959 [98, 2, 52, 16, 42, 62, 16, 66, 14, 44, 0, 18, 4, 18, 0, 0, 18, 22, 6, 4, 0, 8, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_176506960 {n : ℕ} (hlo : 176506960 ≤ n) (hhi : n ≤ 176666232) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 176666232 [0, 18, 8, 6, 22, 26, 6, 10, 14, 24, 6, 30, 14, 16, 2, 82, 2, 48, 4, 2, 20, 26, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_176666233 {n : ℕ} (hlo : 176666233 ≤ n) (hhi : n ≤ 176825545) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 176825545 [6, 6, 58, 44, 28, 24, 2, 12, 26, 0, 54, 2, 22, 6, 36, 72, 6, 16, 8, 8, 2, 8, 8, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_176825546 {n : ℕ} (hlo : 176825546 ≤ n) (hhi : n ≤ 176984928) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 176984928 [28, 2, 10, 0, 2, 30, 40, 28, 22, 0, 12, 96, 12, 30, 30, 22, 30, 10, 0, 4, 14, 8, 14, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_176984929 {n : ℕ} (hlo : 176984929 ≤ n) (hhi : n ≤ 177144471) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 177144471 [14, 22, 2, 6, 10, 32, 0, 32, 16, 6, 0, 0, 8, 10, 8, 22, 30, 14, 10, 20, 6, 4, 26, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_177144472 {n : ℕ} (hlo : 177144472 ≤ n) (hhi : n ≤ 177304098) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 177304098 [24, 4, 0, 40, 10, 16, 10, 4, 2, 0, 0, 0, 38, 22, 12, 38, 4, 10, 8, 14, 8, 0, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_177304099 {n : ℕ} (hlo : 177304099 ≤ n) (hhi : n ≤ 177463767) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 177463767 [18, 28, 16, 28, 0, 16, 10, 8, 18, 10, 8, 40, 0, 20, 0, 10, 14, 8, 0, 8, 10, 50, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_177463768 {n : ℕ} (hlo : 177463768 ≤ n) (hhi : n ≤ 177623530) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 177623530 [12, 0, 8, 10, 4, 4, 4, 34, 0, 4, 50, 16, 8, 10, 2, 12, 4, 22, 0, 22, 30, 28, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_177623531 {n : ℕ} (hlo : 177623531 ≤ n) (hhi : n ≤ 177783228) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 177783228 [10, 2, 18, 2, 10, 10, 46, 4, 28, 26, 0, 12, 70, 0, 8, 36, 4, 64, 92, 54, 10, 32, 6, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_177783229 {n : ℕ} (hlo : 177783229 ≤ n) (hhi : n ≤ 177943165) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 177943165 [14, 28, 4, 10, 4, 4, 2, 0, 10, 0, 6, 4, 8, 4, 32, 0, 16, 10, 2, 8, 12, 22, 8, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_177943166 {n : ℕ} (hlo : 177943166 ≤ n) (hhi : n ≤ 178103092) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 178103092 [2, 4, 16, 18, 22, 22, 8, 0, 22, 28, 24, 2, 16, 6, 12, 24, 30, 16, 50, 8, 26, 14, 14, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_178103093 {n : ℕ} (hlo : 178103093 ≤ n) (hhi : n ≤ 178263106) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 178263106 [8, 16, 0, 22, 10, 16, 4, 46, 28, 6, 66, 0, 28, 8, 18, 12, 18, 36, 4, 6, 4, 0, 14, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_178263107 {n : ℕ} (hlo : 178263107 ≤ n) (hhi : n ≤ 178423135) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 178423135 [44, 16, 24, 4, 14, 10, 22, 4, 54, 28, 8, 6, 12, 42, 22, 38, 24, 36, 10, 18, 10, 0, 38, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_178423136 {n : ℕ} (hlo : 178423136 ≤ n) (hhi : n ≤ 178583280) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 178583280 [8, 6, 8, 6, 20, 4, 16, 6, 4, 22, 8, 16, 96, 20, 6, 10, 20, 14, 32, 6, 8, 22, 26, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_178583281 {n : ℕ} (hlo : 178583281 ≤ n) (hhi : n ≤ 178743415) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 178743415 [42, 46, 24, 46, 34, 20, 16, 42, 8, 8, 0, 18, 0, 22, 20, 78, 10, 14, 20, 0, 22, 54, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_178743416 {n : ℕ} (hlo : 178743416 ≤ n) (hhi : n ≤ 178903749) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 178903749 [4, 14, 16, 2, 34, 0, 8, 16, 4, 0, 0, 36, 6, 0, 16, 8, 12, 4, 46, 14, 26, 0, 20, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_178903750 {n : ℕ} (hlo : 178903750 ≤ n) (hhi : n ≤ 179064162) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 179064162 [26, 20, 28, 14, 10, 0, 28, 8, 10, 18, 0, 18, 6, 34, 2, 0, 0, 4, 8, 8, 20, 14, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_179064163 {n : ℕ} (hlo : 179064163 ≤ n) (hhi : n ≤ 179224569) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 179224569 [12, 22, 4, 8, 6, 58, 110, 0, 14, 24, 0, 0, 22, 20, 40, 14, 4, 32, 6, 4, 2, 26, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_179224570 {n : ℕ} (hlo : 179224570 ≤ n) (hhi : n ≤ 179385082) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 179385082 [0, 28, 8, 4, 54, 14, 28, 0, 4, 8, 68, 28, 8, 4, 20, 6, 30, 28, 4, 0, 2, 14, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_179385083 {n : ℕ} (hlo : 179385083 ≤ n) (hhi : n ≤ 179545729) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 179545729 [2, 10, 4, 14, 16, 4, 6, 2, 0, 8, 2, 12, 4, 8, 18, 6, 10, 18, 28, 0, 20, 58, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_179545730 {n : ℕ} (hlo : 179545730 ≤ n) (hhi : n ≤ 179612682) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 179612682 [22, 6, 0, 4, 4, 4, 8, 4, 52, 10] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n hlo hhi
  by_cases h174284518 : n ≤ 174442753
  · exact covered_174284518 (by omega) h174284518
  by_cases h174442754 : n ≤ 174601173
  · exact covered_174442754 (by omega) h174442754
  by_cases h174601174 : n ≤ 174759573
  · exact covered_174601174 (by omega) h174601174
  by_cases h174759574 : n ≤ 174918067
  · exact covered_174759574 (by omega) h174759574
  by_cases h174918068 : n ≤ 175076656
  · exact covered_174918068 (by omega) h174918068
  by_cases h175076657 : n ≤ 175235314
  · exact covered_175076657 (by omega) h175076657
  by_cases h175235315 : n ≤ 175394017
  · exact covered_175235315 (by omega) h175235315
  by_cases h175394018 : n ≤ 175552795
  · exact covered_175394018 (by omega) h175394018
  by_cases h175552796 : n ≤ 175711642
  · exact covered_175552796 (by omega) h175552796
  by_cases h175711643 : n ≤ 175870597
  · exact covered_175711643 (by omega) h175711643
  by_cases h175870598 : n ≤ 176029590
  · exact covered_175870598 (by omega) h175870598
  by_cases h176029591 : n ≤ 176188677
  · exact covered_176029591 (by omega) h176029591
  by_cases h176188678 : n ≤ 176347809
  · exact covered_176188678 (by omega) h176188678
  by_cases h176347810 : n ≤ 176506959
  · exact covered_176347810 (by omega) h176347810
  by_cases h176506960 : n ≤ 176666232
  · exact covered_176506960 (by omega) h176506960
  by_cases h176666233 : n ≤ 176825545
  · exact covered_176666233 (by omega) h176666233
  by_cases h176825546 : n ≤ 176984928
  · exact covered_176825546 (by omega) h176825546
  by_cases h176984929 : n ≤ 177144471
  · exact covered_176984929 (by omega) h176984929
  by_cases h177144472 : n ≤ 177304098
  · exact covered_177144472 (by omega) h177144472
  by_cases h177304099 : n ≤ 177463767
  · exact covered_177304099 (by omega) h177304099
  by_cases h177463768 : n ≤ 177623530
  · exact covered_177463768 (by omega) h177463768
  by_cases h177623531 : n ≤ 177783228
  · exact covered_177623531 (by omega) h177623531
  by_cases h177783229 : n ≤ 177943165
  · exact covered_177783229 (by omega) h177783229
  by_cases h177943166 : n ≤ 178103092
  · exact covered_177943166 (by omega) h177943166
  by_cases h178103093 : n ≤ 178263106
  · exact covered_178103093 (by omega) h178103093
  by_cases h178263107 : n ≤ 178423135
  · exact covered_178263107 (by omega) h178263107
  by_cases h178423136 : n ≤ 178583280
  · exact covered_178423136 (by omega) h178423136
  by_cases h178583281 : n ≤ 178743415
  · exact covered_178583281 (by omega) h178583281
  by_cases h178743416 : n ≤ 178903749
  · exact covered_178743416 (by omega) h178743416
  by_cases h178903750 : n ≤ 179064162
  · exact covered_178903750 (by omega) h178903750
  by_cases h179064163 : n ≤ 179224569
  · exact covered_179064163 (by omega) h179064163
  by_cases h179224570 : n ≤ 179385082
  · exact covered_179224570 (by omega) h179224570
  by_cases h179385083 : n ≤ 179545729
  · exact covered_179385083 (by omega) h179385083
  exact covered_179545730 (by omega) hhi
