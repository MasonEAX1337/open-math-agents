import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-!
# Prime windows from 108,158,982 through 112,363,724
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_108158982 {n : ℕ} (hlo : 108158982 ≤ n) (hhi : n ≤ 108283612) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 108283612 [10, 16, 40, 0, 14, 22, 0, 2, 6, 2, 16, 24, 36, 26, 22, 14, 12, 2, 22, 80, 30, 10, 12, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_108283613 {n : ℕ} (hlo : 108283613 ≤ n) (hhi : n ≤ 108408383) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 108408383 [2, 112, 0, 4, 10, 16, 20, 16, 12, 2, 6, 10, 8, 0, 24, 6, 2, 6, 2, 22, 8, 12, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_108408384 {n : ℕ} (hlo : 108408384 ≤ n) (hhi : n ≤ 108533198) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 108533198 [4, 10, 10, 12, 14, 28, 22, 6, 36, 6, 18, 66, 0, 22, 2, 18, 6, 8, 8, 28, 26, 2, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_108533199 {n : ℕ} (hlo : 108533199 ≤ n) (hhi : n ≤ 108658042) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 108658042 [0, 8, 6, 40, 70, 22, 94, 16, 0, 12, 6, 0, 60, 16, 14, 0, 6, 2, 4, 24, 4, 20, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_108658043 {n : ℕ} (hlo : 108658043 ≤ n) (hhi : n ≤ 108782996) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 108782996 [4, 28, 8, 0, 8, 10, 0, 38, 2, 54, 0, 28, 18, 18, 0, 26, 0, 46, 0, 10, 20, 12, 34, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_108782997 {n : ℕ} (hlo : 108782997 ≤ n) (hhi : n ≤ 108908012) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 108908012 [30, 2, 6, 50, 4, 4, 60, 2, 2, 6, 6, 0, 6, 16, 30, 62, 6, 46, 18, 4, 0, 4, 14, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_108908013 {n : ℕ} (hlo : 108908013 ≤ n) (hhi : n ≤ 109033127) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 109033127 [4, 42, 8, 4, 22, 6, 8, 6, 12, 10, 8, 0, 0, 12, 0, 12, 6, 4, 62, 24, 10, 2, 2, 72] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_109033128 {n : ℕ} (hlo : 109033128 ≤ n) (hhi : n ≤ 109158185) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 109158185 [18, 2, 60, 44, 54, 128, 4, 4, 2, 16, 42, 42, 0, 14, 46, 8, 8, 8, 18, 2, 2, 34, 2, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_109158186 {n : ℕ} (hlo : 109158186 ≤ n) (hhi : n ≤ 109283423) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 109283423 [4, 4, 52, 34, 18, 28, 32, 0, 10, 0, 26, 28, 18, 6, 8, 16, 26, 4, 12, 8, 22, 8, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_109283424 {n : ℕ} (hlo : 109283424 ≤ n) (hhi : n ≤ 109408781) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 109408781 [0, 2, 0, 4, 26, 4, 16, 0, 54, 6, 18, 10, 0, 8, 0, 12, 6, 4, 32, 20, 18, 2, 22, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_109408782 {n : ℕ} (hlo : 109408782 ≤ n) (hhi : n ≤ 109534103) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 109534103 [4, 4, 10, 40, 12, 2, 24, 28, 90, 4, 54, 0, 6, 6, 8, 54, 0, 56, 8, 20, 10, 24, 4, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_109534104 {n : ℕ} (hlo : 109534104 ≤ n) (hhi : n ≤ 109659551) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 109659551 [10, 4, 40, 0, 52, 70, 2, 4, 0, 14, 24, 24, 16, 0, 2, 12, 14, 8, 26, 0, 38, 2, 26, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_109659552 {n : ℕ} (hlo : 109659552 ≤ n) (hhi : n ≤ 109785061) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 109785061 [22, 22, 4, 36, 28, 64, 8, 6, 24, 10, 2, 6, 12, 16, 6, 2, 2, 48, 32, 22, 6, 2, 14, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_109785062 {n : ℕ} (hlo : 109785062 ≤ n) (hhi : n ≤ 109910729) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 109910729 [4, 2, 18, 16, 4, 2, 4, 10, 12, 6, 2, 10, 36, 6, 6, 14, 8, 20, 8, 30, 8, 8, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_109910730 {n : ℕ} (hlo : 109910730 ≤ n) (hhi : n ≤ 110036477) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 110036477 [6, 10, 14, 6, 26, 6, 8, 16, 20, 12, 10, 2, 16, 24, 0, 2, 8, 2, 6, 2, 16, 6, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_110036478 {n : ℕ} (hlo : 110036478 ≤ n) (hhi : n ≤ 110162233) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 110162233 [12, 14, 12, 10, 4, 20, 16, 4, 2, 12, 22, 8, 10, 0, 42, 0, 10, 42, 22, 20, 38, 14, 6, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_110162234 {n : ℕ} (hlo : 110162234 ≤ n) (hhi : n ≤ 110288048) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 110288048 [8, 28, 4, 12, 10, 22, 4, 104, 2, 16, 24, 2, 16, 0, 12, 18, 46, 0, 4, 8, 6, 16, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_110288049 {n : ℕ} (hlo : 110288049 ≤ n) (hhi : n ≤ 110413966) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 110413966 [6, 2, 4, 24, 28, 22, 2, 16, 6, 8, 16, 12, 50, 4, 56, 6, 2, 6, 4, 24, 2, 2, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_110413967 {n : ℕ} (hlo : 110413967 ≤ n) (hhi : n ≤ 110539931) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 110539931 [2, 42, 26, 12, 10, 2, 10, 10, 20, 4, 12, 44, 12, 6, 12, 22, 20, 8, 4, 0, 28, 20, 18, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_110539932 {n : ℕ} (hlo : 110539932 ≤ n) (hhi : n ≤ 110665951) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 110665951 [0, 38, 24, 2, 16, 0, 10, 4, 6, 22, 24, 30, 6, 2, 24, 12, 96, 2, 4, 6, 38, 16, 0, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_110665952 {n : ℕ} (hlo : 110665952 ≤ n) (hhi : n ≤ 110792009) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 110792009 [40, 2, 6, 22, 4, 2, 0, 8, 50, 52, 12, 14, 18, 18, 54, 24, 18, 16, 14, 30, 16, 32, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_110792010 {n : ℕ} (hlo : 110792010 ≤ n) (hhi : n ≤ 110918117) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 110918117 [40, 10, 78, 8, 16, 0, 26, 0, 0, 6, 40, 2, 48, 4, 80, 16, 4, 20, 2, 12, 56, 22, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_110918118 {n : ℕ} (hlo : 110918118 ≤ n) (hhi : n ≤ 111044408) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 111044408 [28, 0, 4, 14, 12, 20, 4, 22, 32, 30, 4, 6, 6, 0, 0, 26, 2, 20, 8, 6, 10, 12, 2, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_111044409 {n : ℕ} (hlo : 111044409 ≤ n) (hhi : n ≤ 111170741) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 111170741 [4, 4, 30, 10, 8, 0, 28, 4, 4, 0, 8, 6, 30, 0, 16, 14, 32, 0, 4, 24, 40, 14, 42, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_111170742 {n : ℕ} (hlo : 111170742 ≤ n) (hhi : n ≤ 111297093) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 111297093 [36, 4, 4, 8, 4, 10, 54, 16, 0, 6, 4, 8, 4, 42, 8, 4, 2, 50, 56, 8, 30, 8, 64, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_111297094 {n : ℕ} (hlo : 111297094 ≤ n) (hhi : n ≤ 111423561) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 111423561 [6, 6, 10, 8, 12, 4, 10, 2, 4, 42, 8, 10, 6, 6, 6, 48, 24, 22, 54, 2, 8, 14, 10, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_111423562 {n : ℕ} (hlo : 111423562 ≤ n) (hhi : n ≤ 111550125) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 111550125 [0, 30, 8, 18, 8, 12, 38, 6, 8, 2, 0, 6, 54, 4, 0, 2, 4, 50, 2, 20, 2, 14, 2, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_111550126 {n : ℕ} (hlo : 111550126 ≤ n) (hhi : n ≤ 111676774) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 111676774 [2, 10, 10, 10, 2, 10, 30, 2, 4, 0, 2, 46, 2, 4, 24, 18, 8, 6, 26, 8, 10, 26, 12, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_111676775 {n : ℕ} (hlo : 111676775 ≤ n) (hhi : n ≤ 111803455) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 111803455 [26, 0, 16, 10, 8, 10, 40, 0, 52, 16, 6, 42, 32, 12, 12, 12, 10, 14, 14, 2, 8, 16, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_111803456 {n : ℕ} (hlo : 111803456 ≤ n) (hhi : n ≤ 111930219) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 111930219 [28, 22, 10, 40, 16, 14, 6, 4, 40, 46, 0, 6, 0, 14, 18, 0, 6, 12, 4, 8, 6, 2, 40, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_111930220 {n : ℕ} (hlo : 111930220 ≤ n) (hhi : n ≤ 112057017) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 112057017 [6, 24, 40, 4, 2, 4, 22, 4, 6, 16, 84, 42, 14, 4, 0, 20, 4, 14, 28, 8, 32, 8, 24, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_112057018 {n : ℕ} (hlo : 112057018 ≤ n) (hhi : n ≤ 112183896) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 112183896 [32, 22, 16, 8, 10, 30, 4, 38, 6, 0, 0, 4, 26, 10, 6, 18, 6, 8, 8, 16, 98, 0, 34, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_112183897 {n : ℕ} (hlo : 112183897 ≤ n) (hhi : n ≤ 112310773) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 112310773 [24, 36, 2, 10, 4, 24, 14, 30, 128, 12, 14, 58, 0, 2, 0, 0, 24, 32, 32, 12, 20, 28, 18, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_112310774 {n : ℕ} (hlo : 112310774 ≤ n) (hhi : n ≤ 112363724) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 112363724 [14, 6, 4, 10, 44, 0, 8, 10, 4, 2] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro n hlo hhi
  by_cases h108158982 : n ≤ 108283612
  · exact covered_108158982 (by omega) h108158982
  by_cases h108283613 : n ≤ 108408383
  · exact covered_108283613 (by omega) h108283613
  by_cases h108408384 : n ≤ 108533198
  · exact covered_108408384 (by omega) h108408384
  by_cases h108533199 : n ≤ 108658042
  · exact covered_108533199 (by omega) h108533199
  by_cases h108658043 : n ≤ 108782996
  · exact covered_108658043 (by omega) h108658043
  by_cases h108782997 : n ≤ 108908012
  · exact covered_108782997 (by omega) h108782997
  by_cases h108908013 : n ≤ 109033127
  · exact covered_108908013 (by omega) h108908013
  by_cases h109033128 : n ≤ 109158185
  · exact covered_109033128 (by omega) h109033128
  by_cases h109158186 : n ≤ 109283423
  · exact covered_109158186 (by omega) h109158186
  by_cases h109283424 : n ≤ 109408781
  · exact covered_109283424 (by omega) h109283424
  by_cases h109408782 : n ≤ 109534103
  · exact covered_109408782 (by omega) h109408782
  by_cases h109534104 : n ≤ 109659551
  · exact covered_109534104 (by omega) h109534104
  by_cases h109659552 : n ≤ 109785061
  · exact covered_109659552 (by omega) h109659552
  by_cases h109785062 : n ≤ 109910729
  · exact covered_109785062 (by omega) h109785062
  by_cases h109910730 : n ≤ 110036477
  · exact covered_109910730 (by omega) h109910730
  by_cases h110036478 : n ≤ 110162233
  · exact covered_110036478 (by omega) h110036478
  by_cases h110162234 : n ≤ 110288048
  · exact covered_110162234 (by omega) h110162234
  by_cases h110288049 : n ≤ 110413966
  · exact covered_110288049 (by omega) h110288049
  by_cases h110413967 : n ≤ 110539931
  · exact covered_110413967 (by omega) h110413967
  by_cases h110539932 : n ≤ 110665951
  · exact covered_110539932 (by omega) h110539932
  by_cases h110665952 : n ≤ 110792009
  · exact covered_110665952 (by omega) h110665952
  by_cases h110792010 : n ≤ 110918117
  · exact covered_110792010 (by omega) h110792010
  by_cases h110918118 : n ≤ 111044408
  · exact covered_110918118 (by omega) h110918118
  by_cases h111044409 : n ≤ 111170741
  · exact covered_111044409 (by omega) h111044409
  by_cases h111170742 : n ≤ 111297093
  · exact covered_111170742 (by omega) h111170742
  by_cases h111297094 : n ≤ 111423561
  · exact covered_111297094 (by omega) h111297094
  by_cases h111423562 : n ≤ 111550125
  · exact covered_111423562 (by omega) h111423562
  by_cases h111550126 : n ≤ 111676774
  · exact covered_111550126 (by omega) h111550126
  by_cases h111676775 : n ≤ 111803455
  · exact covered_111676775 (by omega) h111676775
  by_cases h111803456 : n ≤ 111930219
  · exact covered_111803456 (by omega) h111803456
  by_cases h111930220 : n ≤ 112057017
  · exact covered_111930220 (by omega) h111930220
  by_cases h112057018 : n ≤ 112183896
  · exact covered_112057018 (by omega) h112057018
  by_cases h112183897 : n ≤ 112310773
  · exact covered_112183897 (by omega) h112183897
  exact covered_112310774 (by omega) hhi
