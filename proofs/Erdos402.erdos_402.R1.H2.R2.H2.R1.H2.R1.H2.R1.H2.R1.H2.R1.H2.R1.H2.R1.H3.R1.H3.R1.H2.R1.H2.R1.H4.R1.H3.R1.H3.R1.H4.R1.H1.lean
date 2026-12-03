import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1

/-!
# Prime windows from 962,355,947 through 974,813,591
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_962355947 {n : ℕ} (hlo : 962355947 ≤ n) (hhi : n ≤ 962727995) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 962727995 [10, 56, 34, 6, 46, 20, 24, 22, 18, 24, 12, 0, 48, 40, 2, 0, 6, 16, 20, 24, 50, 38, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_962727996 {n : ℕ} (hlo : 962727996 ≤ n) (hhi : n ≤ 963100156) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 963100156 [12, 20, 6, 10, 32, 4, 78, 2, 6, 8, 6, 22, 8, 70, 8, 18, 0, 8, 22, 24, 4, 56, 20, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_963100157 {n : ℕ} (hlo : 963100157 ≤ n) (hhi : n ≤ 963472349) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 963472349 [10, 8, 4, 6, 26, 10, 34, 6, 6, 52, 14, 40, 0, 26, 18, 28, 2, 82, 26, 12, 26, 2, 22, 72] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_963472350 {n : ℕ} (hlo : 963472350 ≤ n) (hhi : n ≤ 963844595) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 963844595 [10, 40, 82, 60, 16, 4, 10, 20, 6, 30, 18, 12, 12, 6, 114, 24, 8, 28, 2, 8, 12, 20, 26, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_963844596 {n : ℕ} (hlo : 963844596 ≤ n) (hhi : n ≤ 964216910) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 964216910 [24, 46, 10, 26, 6, 10, 28, 38, 30, 90, 48, 44, 6, 12, 12, 0, 2, 2, 50, 30, 2, 44, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_964216911 {n : ℕ} (hlo : 964216911 ≤ n) (hhi : n ≤ 964589326) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 964589326 [18, 10, 14, 24, 44, 34, 4, 24, 36, 12, 40, 2, 34, 2, 12, 0, 8, 32, 62, 6, 16, 20, 12, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_964589327 {n : ℕ} (hlo : 964589327 ≤ n) (hhi : n ≤ 964961876) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 964961876 [26, 0, 8, 6, 4, 40, 20, 10, 0, 2, 0, 48, 0, 10, 6, 80, 44, 12, 2, 8, 2, 4, 36, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_964961877 {n : ℕ} (hlo : 964961877 ≤ n) (hhi : n ≤ 965334475) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 965334475 [0, 10, 16, 2, 10, 18, 40, 28, 0, 0, 4, 26, 28, 80, 30, 4, 10, 12, 4, 30, 14, 14, 10, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_965334476 {n : ℕ} (hlo : 965334476 ≤ n) (hhi : n ≤ 965707193) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 965707193 [10, 10, 2, 16, 30, 2, 4, 10, 14, 4, 2, 24, 6, 12, 0, 82, 16, 18, 2, 8, 52, 12, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_965707194 {n : ℕ} (hlo : 965707194 ≤ n) (hhi : n ≤ 966079961) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 966079961 [18, 14, 0, 20, 0, 62, 12, 16, 4, 60, 0, 30, 24, 0, 24, 6, 26, 4, 0, 8, 8, 22, 30, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_966079962 {n : ℕ} (hlo : 966079962 ≤ n) (hhi : n ≤ 966452779) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 966452779 [0, 8, 24, 4, 10, 34, 10, 8, 2, 10, 36, 0, 36, 42, 0, 6, 10, 24, 16, 0, 16, 80, 38, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_966452780 {n : ℕ} (hlo : 966452780 ≤ n) (hhi : n ≤ 966825659) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 966825659 [20, 16, 36, 10, 20, 6, 32, 40, 0, 6, 2, 12, 0, 12, 18, 28, 2, 14, 20, 10, 68, 0, 62, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_966825660 {n : ℕ} (hlo : 966825660 ≤ n) (hhi : n ≤ 967198577) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 967198577 [16, 6, 10, 58, 4, 22, 28, 46, 0, 4, 2, 4, 8, 70, 8, 42, 8, 30, 70, 18, 4, 20, 20, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_967198578 {n : ℕ} (hlo : 967198578 ≤ n) (hhi : n ≤ 967571627) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 967571627 [4, 36, 8, 22, 10, 46, 0, 10, 10, 20, 46, 12, 2, 78, 0, 18, 2, 18, 8, 2, 8, 20, 2, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_967571628 {n : ℕ} (hlo : 967571628 ≤ n) (hhi : n ≤ 967944731) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 967944731 [4, 0, 28, 14, 70, 0, 10, 14, 18, 2, 60, 10, 18, 6, 54, 0, 4, 12, 14, 22, 12, 2, 62, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_967944732 {n : ℕ} (hlo : 967944732 ≤ n) (hhi : n ≤ 968317948) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 968317948 [10, 6, 2, 16, 4, 6, 2, 4, 0, 30, 2, 22, 14, 22, 54, 6, 8, 4, 8, 48, 62, 20, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_968317949 {n : ℕ} (hlo : 968317949 ≤ n) (hhi : n ≤ 968691292) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 968691292 [8, 6, 14, 0, 22, 4, 10, 2, 14, 0, 12, 0, 24, 4, 8, 6, 14, 0, 34, 26, 2, 20, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_968691293 {n : ℕ} (hlo : 968691293 ≤ n) (hhi : n ≤ 969064591) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 969064591 [14, 0, 44, 6, 26, 36, 14, 4, 12, 44, 0, 6, 12, 6, 0, 28, 8, 20, 4, 20, 74, 56, 36, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_969064592 {n : ℕ} (hlo : 969064592 ≤ n) (hhi : n ≤ 969437945) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 969437945 [26, 36, 14, 4, 4, 16, 22, 28, 8, 6, 54, 4, 8, 54, 22, 0, 10, 12, 88, 14, 0, 22, 6, 56] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_969437946 {n : ℕ} (hlo : 969437946 ≤ n) (hhi : n ≤ 969811466) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 969811466 [12, 28, 4, 2, 6, 2, 4, 18, 18, 24, 6, 24, 30, 10, 6, 32, 20, 18, 2, 20, 14, 8, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_969811467 {n : ℕ} (hlo : 969811467 ≤ n) (hhi : n ≤ 970185014) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 970185014 [36, 20, 46, 22, 96, 16, 2, 6, 12, 6, 18, 6, 6, 4, 0, 6, 26, 8, 20, 8, 4, 26, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_970185015 {n : ℕ} (hlo : 970185015 ≤ n) (hhi : n ≤ 970558652) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 970558652 [6, 2, 4, 4, 4, 0, 50, 12, 16, 12, 8, 28, 2, 6, 72, 16, 34, 8, 12, 2, 4, 50, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_970558653 {n : ℕ} (hlo : 970558653 ≤ n) (hhi : n ≤ 970932331) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 970932331 [4, 4, 0, 16, 32, 6, 2, 6, 22, 8, 34, 36, 6, 32, 12, 94, 8, 28, 2, 6, 22, 24, 10, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_970932332 {n : ℕ} (hlo : 970932332 ≤ n) (hhi : n ≤ 971306077) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 971306077 [26, 78, 4, 8, 4, 4, 24, 16, 46, 2, 4, 6, 18, 0, 8, 4, 14, 16, 44, 14, 48, 16, 26, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_971306078 {n : ℕ} (hlo : 971306078 ≤ n) (hhi : n ≤ 971679865) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 971679865 [14, 10, 10, 18, 2, 12, 46, 10, 48, 10, 54, 18, 30, 18, 12, 8, 30, 14, 4, 18, 44, 26, 2, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_971679866 {n : ℕ} (hlo : 971679866 ≤ n) (hhi : n ≤ 972053771) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 972053771 [50, 34, 6, 4, 52, 34, 26, 22, 60, 20, 16, 0, 6, 2, 18, 6, 2, 6, 4, 0, 10, 6, 22, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_972053772 {n : ℕ} (hlo : 972053772 ≤ n) (hhi : n ≤ 972427787) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 972427787 [16, 78, 2, 0, 4, 2, 10, 4, 2, 28, 0, 44, 4, 30, 24, 12, 20, 10, 0, 8, 10, 8, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_972427788 {n : ℕ} (hlo : 972427788 ≤ n) (hhi : n ≤ 972801886) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 972801886 [4, 10, 16, 4, 36, 2, 28, 6, 12, 6, 6, 22, 18, 18, 24, 2, 14, 12, 8, 14, 8, 10, 14, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_972801887 {n : ℕ} (hlo : 972801887 ≤ n) (hhi : n ≤ 973175912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 973175912 [10, 2, 4, 0, 14, 42, 10, 4, 6, 36, 4, 138, 38, 16, 2, 30, 6, 86, 20, 2, 2, 16, 2, 120] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_973175913 {n : ℕ} (hlo : 973175913 ≤ n) (hhi : n ≤ 973550182) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 973550182 [4, 12, 14, 6, 2, 0, 2, 22, 20, 42, 4, 2, 12, 22, 0, 0, 16, 24, 26, 10, 8, 2, 2, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_973550183 {n : ℕ} (hlo : 973550183 ≤ n) (hhi : n ≤ 973924438) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 973924438 [22, 28, 10, 14, 0, 4, 34, 8, 8, 78, 6, 18, 6, 10, 18, 14, 38, 2, 48, 10, 6, 28, 26, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_973924439 {n : ℕ} (hlo : 973924439 ≤ n) (hhi : n ≤ 974298766) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 974298766 [28, 38, 40, 30, 32, 16, 0, 2, 20, 12, 6, 34, 6, 24, 12, 24, 44, 4, 2, 38, 8, 6, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_974298767 {n : ℕ} (hlo : 974298767 ≤ n) (hhi : n ≤ 974673196) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 974673196 [2, 4, 6, 16, 38, 16, 36, 4, 0, 6, 12, 6, 46, 8, 40, 0, 8, 40, 2, 8, 0, 32, 8, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_974673197 {n : ℕ} (hlo : 974673197 ≤ n) (hhi : n ≤ 974813591) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 974813591 [26, 0, 2, 48, 46, 10, 64, 14, 2] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro n hlo hhi
  by_cases h962355947 : n ≤ 962727995
  · exact covered_962355947 (by omega) h962355947
  by_cases h962727996 : n ≤ 963100156
  · exact covered_962727996 (by omega) h962727996
  by_cases h963100157 : n ≤ 963472349
  · exact covered_963100157 (by omega) h963100157
  by_cases h963472350 : n ≤ 963844595
  · exact covered_963472350 (by omega) h963472350
  by_cases h963844596 : n ≤ 964216910
  · exact covered_963844596 (by omega) h963844596
  by_cases h964216911 : n ≤ 964589326
  · exact covered_964216911 (by omega) h964216911
  by_cases h964589327 : n ≤ 964961876
  · exact covered_964589327 (by omega) h964589327
  by_cases h964961877 : n ≤ 965334475
  · exact covered_964961877 (by omega) h964961877
  by_cases h965334476 : n ≤ 965707193
  · exact covered_965334476 (by omega) h965334476
  by_cases h965707194 : n ≤ 966079961
  · exact covered_965707194 (by omega) h965707194
  by_cases h966079962 : n ≤ 966452779
  · exact covered_966079962 (by omega) h966079962
  by_cases h966452780 : n ≤ 966825659
  · exact covered_966452780 (by omega) h966452780
  by_cases h966825660 : n ≤ 967198577
  · exact covered_966825660 (by omega) h966825660
  by_cases h967198578 : n ≤ 967571627
  · exact covered_967198578 (by omega) h967198578
  by_cases h967571628 : n ≤ 967944731
  · exact covered_967571628 (by omega) h967571628
  by_cases h967944732 : n ≤ 968317948
  · exact covered_967944732 (by omega) h967944732
  by_cases h968317949 : n ≤ 968691292
  · exact covered_968317949 (by omega) h968317949
  by_cases h968691293 : n ≤ 969064591
  · exact covered_968691293 (by omega) h968691293
  by_cases h969064592 : n ≤ 969437945
  · exact covered_969064592 (by omega) h969064592
  by_cases h969437946 : n ≤ 969811466
  · exact covered_969437946 (by omega) h969437946
  by_cases h969811467 : n ≤ 970185014
  · exact covered_969811467 (by omega) h969811467
  by_cases h970185015 : n ≤ 970558652
  · exact covered_970185015 (by omega) h970185015
  by_cases h970558653 : n ≤ 970932331
  · exact covered_970558653 (by omega) h970558653
  by_cases h970932332 : n ≤ 971306077
  · exact covered_970932332 (by omega) h970932332
  by_cases h971306078 : n ≤ 971679865
  · exact covered_971306078 (by omega) h971306078
  by_cases h971679866 : n ≤ 972053771
  · exact covered_971679866 (by omega) h971679866
  by_cases h972053772 : n ≤ 972427787
  · exact covered_972053772 (by omega) h972053772
  by_cases h972427788 : n ≤ 972801886
  · exact covered_972427788 (by omega) h972427788
  by_cases h972801887 : n ≤ 973175912
  · exact covered_972801887 (by omega) h972801887
  by_cases h973175913 : n ≤ 973550182
  · exact covered_973175913 (by omega) h973175913
  by_cases h973550183 : n ≤ 973924438
  · exact covered_973550183 (by omega) h973550183
  by_cases h973924439 : n ≤ 974298766
  · exact covered_973924439 (by omega) h973924439
  by_cases h974298767 : n ≤ 974673196
  · exact covered_974298767 (by omega) h974298767
  exact covered_974673197 (by omega) hhi
