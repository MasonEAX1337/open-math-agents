import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1

/-!
# Prime windows from 676,791,610 through 687,257,439
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_676791610 {n : ℕ} (hlo : 676791610 ≤ n) (hhi : n ≤ 677103627) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 677103627 [0, 2, 52, 14, 22, 42, 4, 36, 40, 2, 8, 16, 26, 48, 4, 32, 6, 8, 16, 12, 6, 18, 12, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_677103628 {n : ℕ} (hlo : 677103628 ≤ n) (hhi : n ≤ 677415675) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 677415675 [12, 24, 24, 10, 6, 4, 26, 0, 20, 4, 8, 68, 34, 10, 16, 22, 48, 44, 16, 14, 22, 24, 44, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_677415676 {n : ℕ} (hlo : 677415676 ≤ n) (hhi : n ≤ 677727852) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 677727852 [12, 8, 6, 32, 6, 4, 36, 16, 8, 2, 6, 22, 0, 4, 4, 8, 42, 74, 4, 2, 58, 8, 28, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_677727853 {n : ℕ} (hlo : 677727853 ≤ n) (hhi : n ≤ 678040146) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 678040146 [8, 22, 0, 10, 14, 44, 8, 8, 2, 8, 20, 2, 0, 46, 2, 10, 4, 22, 36, 0, 10, 0, 0, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_678040147 {n : ℕ} (hlo : 678040147 ≤ n) (hhi : n ≤ 678352428) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 678352428 [2, 10, 20, 14, 0, 14, 4, 30, 2, 64, 0, 100, 18, 2, 28, 34, 18, 16, 22, 10, 8, 24, 16, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_678352429 {n : ℕ} (hlo : 678352429 ≤ n) (hhi : n ≤ 678664875) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 678664875 [6, 0, 26, 2, 0, 22, 12, 14, 8, 8, 8, 6, 14, 4, 54, 28, 2, 0, 32, 6, 6, 30, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_678664876 {n : ℕ} (hlo : 678664876 ≤ n) (hhi : n ≤ 678977310) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 678977310 [44, 30, 22, 2, 22, 6, 8, 20, 86, 20, 16, 14, 6, 28, 4, 20, 22, 0, 32, 20, 16, 8, 12, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_678977311 {n : ℕ} (hlo : 678977311 ≤ n) (hhi : n ≤ 679289897) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 679289897 [20, 10, 0, 4, 26, 0, 26, 34, 20, 6, 32, 10, 4, 4, 18, 4, 4, 16, 22, 6, 18, 0, 6, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_679289898 {n : ℕ} (hlo : 679289898 ≤ n) (hhi : n ≤ 679602519) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 679602519 [16, 24, 20, 0, 8, 2, 26, 26, 28, 14, 26, 10, 26, 10, 18, 10, 4, 10, 34, 4, 12, 0, 30, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_679602520 {n : ℕ} (hlo : 679602520 ≤ n) (hhi : n ≤ 679915227) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 679915227 [48, 2, 0, 32, 0, 4, 2, 24, 20, 4, 2, 4, 22, 46, 2, 34, 0, 40, 8, 0, 18, 26, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_679915228 {n : ℕ} (hlo : 679915228 ≤ n) (hhi : n ≤ 680227982) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 680227982 [2, 36, 16, 10, 12, 14, 2, 16, 6, 10, 6, 22, 10, 22, 4, 12, 50, 10, 24, 12, 42, 6, 12, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_680227983 {n : ℕ} (hlo : 680227983 ≤ n) (hhi : n ≤ 680540795) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 680540795 [16, 32, 24, 24, 40, 36, 2, 4, 12, 8, 32, 0, 14, 54, 4, 10, 14, 30, 4, 4, 14, 16, 20, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_680540796 {n : ℕ} (hlo : 680540796 ≤ n) (hhi : n ≤ 680853710) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 680853710 [10, 2, 22, 4, 2, 0, 8, 8, 8, 2, 22, 62, 22, 30, 26, 0, 4, 38, 6, 24, 4, 18, 20, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_680853711 {n : ℕ} (hlo : 680853711 ≤ n) (hhi : n ≤ 681166619) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 681166619 [58, 20, 30, 6, 34, 2, 20, 6, 28, 8, 2, 38, 0, 28, 20, 0, 4, 26, 0, 28, 12, 90, 18, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_681166620 {n : ℕ} (hlo : 681166620 ≤ n) (hhi : n ≤ 681479592) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 681479592 [0, 6, 12, 30, 28, 18, 26, 20, 4, 18, 40, 4, 4, 16, 28, 142, 26, 0, 46, 36, 4, 6, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_681479593 {n : ℕ} (hlo : 681479593 ≤ n) (hhi : n ≤ 681792702) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 681792702 [48, 2, 10, 2, 4, 12, 22, 54, 38, 2, 8, 0, 32, 16, 12, 52, 4, 4, 26, 2, 4, 2, 42, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_681792703 {n : ℕ} (hlo : 681792703 ≤ n) (hhi : n ≤ 682105898) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 682105898 [8, 6, 12, 6, 34, 36, 4, 14, 12, 14, 34, 4, 26, 36, 22, 14, 34, 4, 22, 12, 8, 0, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_682105899 {n : ℕ} (hlo : 682105899 ≤ n) (hhi : n ≤ 682419162) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 682419162 [6, 28, 18, 8, 10, 20, 6, 26, 4, 0, 20, 0, 8, 22, 6, 14, 28, 0, 32, 30, 38, 18, 4, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_682419163 {n : ℕ} (hlo : 682419163 ≤ n) (hhi : n ≤ 682732473) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 682732473 [2, 40, 38, 18, 40, 6, 2, 16, 6, 8, 14, 6, 10, 2, 18, 14, 88, 16, 22, 6, 44, 12, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_682732474 {n : ℕ} (hlo : 682732474 ≤ n) (hhi : n ≤ 683045886) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 683045886 [90, 20, 4, 26, 32, 8, 2, 32, 4, 14, 14, 4, 20, 12, 8, 0, 10, 4, 2, 14, 18, 6, 34, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_683045887 {n : ℕ} (hlo : 683045887 ≤ n) (hhi : n ≤ 683359352) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 683359352 [42, 6, 60, 2, 8, 2, 4, 8, 12, 8, 26, 0, 10, 4, 28, 22, 28, 8, 48, 12, 28, 0, 0, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_683359353 {n : ℕ} (hlo : 683359353 ≤ n) (hhi : n ≤ 683672877) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 683672877 [4, 0, 2, 18, 32, 4, 24, 28, 38, 8, 32, 70, 16, 70, 2, 0, 32, 4, 34, 6, 0, 6, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_683672878 {n : ℕ} (hlo : 683672878 ≤ n) (hhi : n ≤ 683986506) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 683986506 [2, 34, 8, 6, 2, 50, 52, 0, 8, 8, 28, 34, 10, 2, 22, 16, 10, 4, 10, 2, 10, 2, 10, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_683986507 {n : ℕ} (hlo : 683986507 ≤ n) (hhi : n ≤ 684300135) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 684300135 [20, 10, 0, 8, 26, 26, 2, 32, 22, 26, 6, 22, 42, 32, 34, 12, 20, 24, 88, 34, 18, 0, 18, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_684300136 {n : ℕ} (hlo : 684300136 ≤ n) (hhi : n ≤ 684613881) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 684613881 [2, 10, 2, 42, 10, 12, 50, 10, 56, 20, 0, 0, 32, 10, 16, 24, 14, 46, 4, 6, 6, 2, 40, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_684613882 {n : ℕ} (hlo : 684613882 ≤ n) (hhi : n ≤ 684927807) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 684927807 [12, 8, 12, 14, 2, 14, 6, 26, 8, 16, 12, 12, 10, 8, 12, 10, 4, 2, 0, 4, 14, 0, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_684927808 {n : ℕ} (hlo : 684927808 ≤ n) (hhi : n ≤ 685241645) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 685241645 [6, 0, 2, 8, 2, 24, 20, 38, 26, 50, 58, 10, 26, 10, 28, 54, 22, 10, 22, 72, 4, 8, 10, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_685241646 {n : ℕ} (hlo : 685241646 ≤ n) (hhi : n ≤ 685555586) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 685555586 [18, 18, 12, 12, 74, 10, 12, 32, 46, 0, 34, 14, 6, 26, 24, 22, 16, 2, 6, 52, 8, 0, 18, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_685555587 {n : ℕ} (hlo : 685555587 ≤ n) (hhi : n ≤ 685869621) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 685869621 [0, 4, 38, 2, 18, 8, 8, 10, 32, 0, 8, 12, 16, 46, 2, 4, 46, 54, 8, 80, 16, 14, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_685869622 {n : ℕ} (hlo : 685869622 ≤ n) (hhi : n ≤ 686183673) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 686183673 [32, 10, 38, 48, 38, 46, 8, 26, 2, 6, 4, 8, 28, 16, 18, 44, 0, 56, 64, 12, 0, 6, 18, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_686183674 {n : ℕ} (hlo : 686183674 ≤ n) (hhi : n ≤ 686497857) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 686497857 [18, 14, 6, 18, 26, 28, 0, 28, 6, 52, 20, 4, 14, 18, 20, 10, 0, 2, 66, 12, 46, 0, 12, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_686497858 {n : ℕ} (hlo : 686497858 ≤ n) (hhi : n ≤ 686812089) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 686812089 [8, 18, 6, 0, 64, 2, 26, 38, 42, 2, 26, 12, 10, 44, 4, 6, 8, 24, 10, 16, 32, 58, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_686812090 {n : ℕ} (hlo : 686812090 ≤ n) (hhi : n ≤ 687126431) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 687126431 [2, 4, 0, 22, 18, 8, 20, 2, 16, 14, 90, 30, 34, 2, 4, 28, 4, 18, 22, 4, 6, 26, 16, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_687126432 {n : ℕ} (hlo : 687126432 ≤ n) (hhi : n ≤ 687257439) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 687257439 [42, 16, 32, 6, 8, 4, 0, 10, 12, 10] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro n hlo hhi
  by_cases h676791610 : n ≤ 677103627
  · exact covered_676791610 (by omega) h676791610
  by_cases h677103628 : n ≤ 677415675
  · exact covered_677103628 (by omega) h677103628
  by_cases h677415676 : n ≤ 677727852
  · exact covered_677415676 (by omega) h677415676
  by_cases h677727853 : n ≤ 678040146
  · exact covered_677727853 (by omega) h677727853
  by_cases h678040147 : n ≤ 678352428
  · exact covered_678040147 (by omega) h678040147
  by_cases h678352429 : n ≤ 678664875
  · exact covered_678352429 (by omega) h678352429
  by_cases h678664876 : n ≤ 678977310
  · exact covered_678664876 (by omega) h678664876
  by_cases h678977311 : n ≤ 679289897
  · exact covered_678977311 (by omega) h678977311
  by_cases h679289898 : n ≤ 679602519
  · exact covered_679289898 (by omega) h679289898
  by_cases h679602520 : n ≤ 679915227
  · exact covered_679602520 (by omega) h679602520
  by_cases h679915228 : n ≤ 680227982
  · exact covered_679915228 (by omega) h679915228
  by_cases h680227983 : n ≤ 680540795
  · exact covered_680227983 (by omega) h680227983
  by_cases h680540796 : n ≤ 680853710
  · exact covered_680540796 (by omega) h680540796
  by_cases h680853711 : n ≤ 681166619
  · exact covered_680853711 (by omega) h680853711
  by_cases h681166620 : n ≤ 681479592
  · exact covered_681166620 (by omega) h681166620
  by_cases h681479593 : n ≤ 681792702
  · exact covered_681479593 (by omega) h681479593
  by_cases h681792703 : n ≤ 682105898
  · exact covered_681792703 (by omega) h681792703
  by_cases h682105899 : n ≤ 682419162
  · exact covered_682105899 (by omega) h682105899
  by_cases h682419163 : n ≤ 682732473
  · exact covered_682419163 (by omega) h682419163
  by_cases h682732474 : n ≤ 683045886
  · exact covered_682732474 (by omega) h682732474
  by_cases h683045887 : n ≤ 683359352
  · exact covered_683045887 (by omega) h683045887
  by_cases h683359353 : n ≤ 683672877
  · exact covered_683359353 (by omega) h683359353
  by_cases h683672878 : n ≤ 683986506
  · exact covered_683672878 (by omega) h683672878
  by_cases h683986507 : n ≤ 684300135
  · exact covered_683986507 (by omega) h683986507
  by_cases h684300136 : n ≤ 684613881
  · exact covered_684300136 (by omega) h684300136
  by_cases h684613882 : n ≤ 684927807
  · exact covered_684613882 (by omega) h684613882
  by_cases h684927808 : n ≤ 685241645
  · exact covered_684927808 (by omega) h684927808
  by_cases h685241646 : n ≤ 685555586
  · exact covered_685241646 (by omega) h685241646
  by_cases h685555587 : n ≤ 685869621
  · exact covered_685555587 (by omega) h685555587
  by_cases h685869622 : n ≤ 686183673
  · exact covered_685869622 (by omega) h685869622
  by_cases h686183674 : n ≤ 686497857
  · exact covered_686183674 (by omega) h686183674
  by_cases h686497858 : n ≤ 686812089
  · exact covered_686497858 (by omega) h686497858
  by_cases h686812090 : n ≤ 687126431
  · exact covered_686812090 (by omega) h686812090
  exact covered_687126432 (by omega) hhi
