import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

/-!
# Prime windows from 231,140,638 through 237,271,335
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_231140638 {n : ℕ} (hlo : 231140638 ≤ n) (hhi : n ≤ 231322956) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 231322956 [32, 6, 66, 8, 26, 2, 2, 14, 2, 22, 4, 8, 16, 60, 16, 4, 4, 10, 0, 0, 12, 0, 34, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_231322957 {n : ℕ} (hlo : 231322957 ≤ n) (hhi : n ≤ 231505349) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 231505349 [0, 6, 22, 50, 14, 0, 34, 26, 2, 8, 34, 28, 8, 12, 8, 4, 0, 14, 24, 18, 14, 12, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_231505350 {n : ℕ} (hlo : 231505350 ≤ n) (hhi : n ≤ 231687872) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 231687872 [10, 8, 18, 2, 2, 14, 2, 4, 0, 10, 8, 10, 0, 8, 40, 0, 2, 0, 16, 20, 0, 22, 2, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_231687873 {n : ℕ} (hlo : 231687873 ≤ n) (hhi : n ≤ 231870377) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 231870377 [22, 14, 8, 18, 8, 10, 18, 2, 4, 14, 4, 10, 26, 22, 6, 10, 4, 4, 0, 28, 80, 24, 60, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_231870378 {n : ℕ} (hlo : 231870378 ≤ n) (hhi : n ≤ 232052940) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 232052940 [4, 20, 6, 10, 6, 16, 0, 2, 38, 4, 22, 40, 2, 34, 28, 52, 0, 8, 68, 70, 0, 2, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_232052941 {n : ℕ} (hlo : 232052941 ≤ n) (hhi : n ≤ 232235568) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 232235568 [20, 28, 14, 28, 26, 32, 48, 32, 8, 20, 6, 14, 4, 18, 8, 42, 4, 2, 32, 12, 22, 0, 6, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_232235569 {n : ℕ} (hlo : 232235569 ≤ n) (hhi : n ≤ 232418207) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 232418207 [14, 24, 8, 24, 172, 32, 0, 4, 20, 2, 26, 12, 26, 12, 50, 0, 8, 4, 20, 30, 24, 24, 18, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_232418208 {n : ℕ} (hlo : 232418208 ≤ n) (hhi : n ≤ 232601016) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 232601016 [42, 6, 0, 38, 8, 38, 2, 14, 40, 8, 20, 18, 8, 4, 30, 8, 18, 14, 2, 10, 6, 20, 10, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_232601017 {n : ℕ} (hlo : 232601017 ≤ n) (hhi : n ≤ 232783884) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 232783884 [0, 18, 4, 0, 2, 4, 44, 44, 8, 14, 2, 16, 40, 4, 0, 4, 44, 24, 24, 22, 8, 48, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_232783885 {n : ℕ} (hlo : 232783885 ≤ n) (hhi : n ≤ 232966848) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 232966848 [12, 8, 0, 4, 0, 2, 14, 14, 32, 20, 0, 4, 46, 26, 28, 10, 0, 10, 18, 22, 26, 4, 36, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_232966849 {n : ℕ} (hlo : 232966849 ≤ n) (hhi : n ≤ 233149805) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 233149805 [24, 74, 0, 8, 44, 46, 78, 40, 2, 26, 54, 16, 0, 14, 0, 8, 0, 16, 22, 0, 6, 0, 10, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_233149806 {n : ℕ} (hlo : 233149806 ≤ n) (hhi : n ≤ 233332886) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 233332886 [12, 10, 98, 0, 22, 26, 0, 16, 8, 12, 26, 0, 4, 34, 8, 0, 4, 8, 30, 10, 6, 30, 30, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_233332887 {n : ℕ} (hlo : 233332887 ≤ n) (hhi : n ≤ 233515979) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 233515979 [4, 14, 24, 14, 62, 42, 106, 12, 8, 34, 0, 52, 10, 6, 10, 14, 4, 10, 4, 0, 30, 8, 22, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_233515980 {n : ℕ} (hlo : 233515980 ≤ n) (hhi : n ≤ 233699190) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 233699190 [10, 50, 46, 44, 2, 2, 52, 8, 12, 14, 14, 0, 10, 68, 0, 4, 26, 12, 22, 12, 0, 0, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_233699191 {n : ℕ} (hlo : 233699191 ≤ n) (hhi : n ≤ 233882507) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 233882507 [12, 6, 0, 2, 10, 0, 16, 12, 2, 8, 32, 0, 4, 22, 2, 16, 48, 10, 22, 10, 6, 86, 22, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_233882508 {n : ℕ} (hlo : 233882508 ≤ n) (hhi : n ≤ 234065861) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 234065861 [22, 20, 54, 6, 2, 4, 6, 2, 40, 2, 2, 2, 4, 12, 64, 2, 46, 30, 14, 14, 6, 0, 58, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_234065862 {n : ℕ} (hlo : 234065862 ≤ n) (hhi : n ≤ 234249344) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 234249344 [12, 0, 0, 14, 18, 8, 8, 10, 8, 2, 6, 0, 14, 30, 4, 2, 16, 6, 10, 0, 18, 52, 50, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_234249345 {n : ℕ} (hlo : 234249345 ≤ n) (hhi : n ≤ 234432902) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 234432902 [16, 6, 2, 8, 6, 20, 8, 28, 8, 8, 2, 40, 4, 22, 26, 28, 4, 18, 2, 20, 6, 6, 4, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_234432903 {n : ℕ} (hlo : 234432903 ≤ n) (hhi : n ≤ 234616538) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 234616538 [22, 2, 4, 2, 28, 2, 14, 2, 24, 26, 4, 8, 6, 4, 16, 4, 46, 20, 16, 8, 24, 12, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_234616539 {n : ℕ} (hlo : 234616539 ≤ n) (hhi : n ≤ 234800175) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 234800175 [4, 2, 18, 2, 6, 28, 2, 12, 16, 2, 20, 32, 52, 0, 8, 16, 78, 22, 2, 24, 20, 16, 42, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_234800176 {n : ℕ} (hlo : 234800176 ≤ n) (hhi : n ≤ 234983931) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 234983931 [2, 0, 16, 10, 6, 70, 48, 4, 6, 16, 6, 28, 18, 8, 10, 10, 0, 4, 16, 16, 24, 12, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_234983932 {n : ℕ} (hlo : 234983932 ≤ n) (hhi : n ≤ 235167779) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 235167779 [6, 8, 0, 14, 20, 2, 0, 2, 26, 2, 10, 4, 14, 4, 10, 16, 6, 16, 58, 10, 2, 16, 18, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_235167780 {n : ℕ} (hlo : 235167780 ≤ n) (hhi : n ≤ 235351707) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 235351707 [6, 0, 16, 16, 2, 6, 16, 20, 30, 16, 14, 4, 16, 16, 8, 6, 14, 6, 46, 18, 0, 4, 6, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_235351708 {n : ℕ} (hlo : 235351708 ≤ n) (hhi : n ≤ 235535717) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 235535717 [32, 6, 48, 14, 6, 8, 2, 14, 22, 2, 20, 16, 10, 8, 0, 16, 2, 6, 26, 0, 8, 4, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_235535718 {n : ℕ} (hlo : 235535718 ≤ n) (hhi : n ≤ 235719683) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 235719683 [4, 26, 18, 2, 30, 38, 4, 8, 12, 16, 44, 2, 4, 22, 72, 22, 10, 8, 6, 0, 64, 66, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_235719684 {n : ℕ} (hlo : 235719684 ≤ n) (hhi : n ≤ 235903761) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 235903761 [10, 50, 4, 46, 26, 0, 10, 0, 4, 30, 26, 6, 8, 24, 10, 20, 4, 4, 34, 2, 22, 8, 48, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_235903762 {n : ℕ} (hlo : 235903762 ≤ n) (hhi : n ≤ 236087856) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 236087856 [14, 40, 0, 100, 2, 36, 2, 40, 20, 24, 14, 48, 10, 14, 0, 46, 32, 4, 16, 14, 30, 4, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_236087857 {n : ℕ} (hlo : 236087857 ≤ n) (hhi : n ≤ 236272122) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 236272122 [12, 6, 18, 4, 18, 2, 8, 38, 4, 18, 10, 32, 18, 10, 8, 4, 0, 8, 28, 36, 18, 14, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_236272123 {n : ℕ} (hlo : 236272123 ≤ n) (hhi : n ≤ 236456462) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 236456462 [6, 8, 18, 14, 18, 20, 8, 26, 34, 6, 2, 6, 4, 16, 16, 26, 18, 4, 16, 0, 40, 6, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_236456463 {n : ℕ} (hlo : 236456463 ≤ n) (hhi : n ≤ 236640843) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 236640843 [42, 84, 12, 0, 40, 30, 4, 20, 8, 0, 14, 0, 14, 10, 10, 0, 8, 22, 10, 6, 14, 4, 0, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_236640844 {n : ℕ} (hlo : 236640844 ≤ n) (hhi : n ≤ 236825253) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 236825253 [50, 40, 62, 0, 4, 6, 16, 0, 14, 22, 8, 20, 10, 52, 18, 2, 48, 28, 10, 0, 4, 14, 16, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_236825254 {n : ℕ} (hlo : 236825254 ≤ n) (hhi : n ≤ 237009797) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 237009797 [6, 38, 16, 10, 8, 8, 42, 26, 2, 4, 6, 34, 10, 12, 10, 32, 4, 0, 4, 16, 38, 4, 18, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_237009798 {n : ℕ} (hlo : 237009798 ≤ n) (hhi : n ≤ 237194366) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 237194366 [12, 6, 6, 24, 46, 8, 60, 8, 28, 84, 28, 20, 4, 18, 20, 0, 8, 0, 20, 14, 18, 4, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_237194367 {n : ℕ} (hlo : 237194367 ≤ n) (hhi : n ≤ 237271335) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 237271335 [12, 0, 4, 14, 2, 8, 10, 18, 10, 20] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro n hlo hhi
  by_cases h231140638 : n ≤ 231322956
  · exact covered_231140638 (by omega) h231140638
  by_cases h231322957 : n ≤ 231505349
  · exact covered_231322957 (by omega) h231322957
  by_cases h231505350 : n ≤ 231687872
  · exact covered_231505350 (by omega) h231505350
  by_cases h231687873 : n ≤ 231870377
  · exact covered_231687873 (by omega) h231687873
  by_cases h231870378 : n ≤ 232052940
  · exact covered_231870378 (by omega) h231870378
  by_cases h232052941 : n ≤ 232235568
  · exact covered_232052941 (by omega) h232052941
  by_cases h232235569 : n ≤ 232418207
  · exact covered_232235569 (by omega) h232235569
  by_cases h232418208 : n ≤ 232601016
  · exact covered_232418208 (by omega) h232418208
  by_cases h232601017 : n ≤ 232783884
  · exact covered_232601017 (by omega) h232601017
  by_cases h232783885 : n ≤ 232966848
  · exact covered_232783885 (by omega) h232783885
  by_cases h232966849 : n ≤ 233149805
  · exact covered_232966849 (by omega) h232966849
  by_cases h233149806 : n ≤ 233332886
  · exact covered_233149806 (by omega) h233149806
  by_cases h233332887 : n ≤ 233515979
  · exact covered_233332887 (by omega) h233332887
  by_cases h233515980 : n ≤ 233699190
  · exact covered_233515980 (by omega) h233515980
  by_cases h233699191 : n ≤ 233882507
  · exact covered_233699191 (by omega) h233699191
  by_cases h233882508 : n ≤ 234065861
  · exact covered_233882508 (by omega) h233882508
  by_cases h234065862 : n ≤ 234249344
  · exact covered_234065862 (by omega) h234065862
  by_cases h234249345 : n ≤ 234432902
  · exact covered_234249345 (by omega) h234249345
  by_cases h234432903 : n ≤ 234616538
  · exact covered_234432903 (by omega) h234432903
  by_cases h234616539 : n ≤ 234800175
  · exact covered_234616539 (by omega) h234616539
  by_cases h234800176 : n ≤ 234983931
  · exact covered_234800176 (by omega) h234800176
  by_cases h234983932 : n ≤ 235167779
  · exact covered_234983932 (by omega) h234983932
  by_cases h235167780 : n ≤ 235351707
  · exact covered_235167780 (by omega) h235167780
  by_cases h235351708 : n ≤ 235535717
  · exact covered_235351708 (by omega) h235351708
  by_cases h235535718 : n ≤ 235719683
  · exact covered_235535718 (by omega) h235535718
  by_cases h235719684 : n ≤ 235903761
  · exact covered_235719684 (by omega) h235719684
  by_cases h235903762 : n ≤ 236087856
  · exact covered_235903762 (by omega) h235903762
  by_cases h236087857 : n ≤ 236272122
  · exact covered_236087857 (by omega) h236087857
  by_cases h236272123 : n ≤ 236456462
  · exact covered_236272123 (by omega) h236272123
  by_cases h236456463 : n ≤ 236640843
  · exact covered_236456463 (by omega) h236456463
  by_cases h236640844 : n ≤ 236825253
  · exact covered_236640844 (by omega) h236640844
  by_cases h236825254 : n ≤ 237009797
  · exact covered_236825254 (by omega) h236825254
  by_cases h237009798 : n ≤ 237194366
  · exact covered_237009798 (by omega) h237009798
  exact covered_237194367 (by omega) hhi
