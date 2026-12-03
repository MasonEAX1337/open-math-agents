import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
# Prime windows from 179,612,683 through 185,021,191
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_179612683 {n : ℕ} (hlo : 179612683 ≤ n) (hhi : n ≤ 179773346) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 179773346 [12, 48, 6, 8, 4, 20, 42, 4, 2, 8, 8, 14, 4, 8, 30, 64, 10, 26, 0, 14, 30, 8, 10, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_179773347 {n : ℕ} (hlo : 179773347 ≤ n) (hhi : n ≤ 179934077) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 179934077 [34, 6, 54, 6, 24, 6, 26, 34, 14, 16, 12, 16, 26, 32, 2, 0, 42, 4, 10, 2, 6, 44, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_179934078 {n : ℕ} (hlo : 179934078 ≤ n) (hhi : n ≤ 180094901) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 180094901 [6, 16, 8, 4, 24, 26, 28, 14, 0, 20, 2, 8, 22, 18, 50, 4, 2, 22, 16, 34, 0, 10, 56, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_180094902 {n : ℕ} (hlo : 180094902 ≤ n) (hhi : n ≤ 180255773) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 180255773 [0, 16, 32, 24, 48, 46, 2, 18, 12, 8, 10, 20, 8, 26, 12, 28, 14, 34, 36, 16, 10, 16, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_180255774 {n : ℕ} (hlo : 180255774 ≤ n) (hhi : n ≤ 180416738) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 180416738 [34, 38, 4, 8, 4, 2, 34, 26, 36, 16, 12, 40, 0, 8, 10, 12, 0, 4, 34, 40, 2, 24, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_180416739 {n : ℕ} (hlo : 180416739 ≤ n) (hhi : n ≤ 180577760) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 180577760 [6, 36, 0, 18, 6, 4, 20, 42, 6, 2, 26, 82, 38, 8, 0, 10, 4, 28, 44, 12, 10, 16, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_180577761 {n : ℕ} (hlo : 180577761 ≤ n) (hhi : n ≤ 180738887) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 180738887 [0, 4, 0, 18, 6, 44, 10, 38, 26, 0, 14, 40, 2, 14, 38, 12, 22, 6, 14, 12, 4, 10, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_180738888 {n : ℕ} (hlo : 180738888 ≤ n) (hhi : n ≤ 180900074) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 180900074 [16, 2, 36, 16, 26, 16, 6, 6, 22, 0, 2, 40, 20, 0, 44, 38, 18, 20, 0, 4, 8, 18, 2, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_180900075 {n : ℕ} (hlo : 180900075 ≤ n) (hhi : n ≤ 181061334) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 181061334 [16, 48, 2, 10, 0, 20, 6, 4, 20, 34, 2, 36, 14, 26, 10, 0, 30, 26, 12, 20, 10, 12, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_181061335 {n : ℕ} (hlo : 181061335 ≤ n) (hhi : n ≤ 181222655) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 181222655 [0, 8, 4, 18, 0, 18, 2, 16, 40, 42, 20, 4, 0, 16, 18, 20, 30, 20, 6, 58, 8, 22, 16, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_181222656 {n : ℕ} (hlo : 181222656 ≤ n) (hhi : n ≤ 181384071) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 181384071 [12, 34, 2, 18, 18, 6, 4, 6, 4, 24, 8, 8, 22, 0, 4, 24, 0, 20, 6, 46, 62, 0, 4, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_181384072 {n : ℕ} (hlo : 181384072 ≤ n) (hhi : n ≤ 181545579) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 181545579 [14, 10, 2, 24, 4, 30, 18, 12, 32, 10, 0, 4, 2, 0, 4, 12, 6, 22, 2, 4, 10, 42, 50, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_181545580 {n : ℕ} (hlo : 181545580 ≤ n) (hhi : n ≤ 181707147) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 181707147 [6, 32, 12, 0, 12, 64, 0, 54, 10, 14, 2, 38, 8, 18, 8, 20, 0, 14, 6, 4, 2, 4, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_181707148 {n : ℕ} (hlo : 181707148 ≤ n) (hhi : n ≤ 181868712) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 181868712 [54, 0, 38, 10, 24, 30, 0, 24, 86, 28, 8, 32, 6, 2, 22, 6, 18, 4, 4, 10, 4, 8, 6, 68] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_181868713 {n : ℕ} (hlo : 181868713 ≤ n) (hhi : n ≤ 182030372) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 182030372 [14, 40, 0, 6, 56, 30, 54, 28, 4, 0, 40, 78, 4, 20, 24, 2, 10, 4, 0, 2, 16, 0, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_182030373 {n : ℕ} (hlo : 182030373 ≤ n) (hhi : n ≤ 182192139) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 182192139 [42, 10, 8, 76, 8, 0, 6, 4, 8, 32, 34, 6, 28, 0, 4, 8, 34, 22, 2, 12, 4, 4, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_182192140 {n : ℕ} (hlo : 182192140 ≤ n) (hhi : n ≤ 182354024) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 182354024 [2, 24, 6, 4, 30, 26, 4, 0, 14, 46, 20, 8, 18, 10, 0, 22, 14, 4, 6, 14, 4, 0, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_182354025 {n : ℕ} (hlo : 182354025 ≤ n) (hhi : n ≤ 182515944) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 182515944 [10, 14, 6, 0, 0, 18, 58, 32, 0, 2, 26, 10, 6, 40, 12, 4, 8, 0, 32, 24, 2, 42, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_182515945 {n : ℕ} (hlo : 182515945 ≤ n) (hhi : n ≤ 182677970) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 182677970 [8, 4, 2, 40, 26, 6, 12, 4, 16, 20, 14, 0, 4, 12, 20, 4, 10, 4, 14, 10, 6, 46, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_182677971 {n : ℕ} (hlo : 182677971 ≤ n) (hhi : n ≤ 182840030) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 182840030 [4, 18, 8, 22, 8, 12, 6, 18, 8, 26, 0, 8, 50, 10, 12, 28, 4, 28, 44, 22, 12, 2, 10, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_182840031 {n : ℕ} (hlo : 182840031 ≤ n) (hhi : n ≤ 183002166) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 183002166 [18, 6, 22, 0, 0, 26, 0, 18, 44, 14, 2, 20, 0, 2, 26, 16, 44, 6, 44, 10, 16, 0, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_183002167 {n : ℕ} (hlo : 183002167 ≤ n) (hhi : n ≤ 183164369) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 183164369 [14, 16, 0, 0, 0, 6, 0, 24, 58, 30, 52, 12, 4, 26, 24, 4, 22, 8, 0, 14, 4, 12, 8, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_183164370 {n : ℕ} (hlo : 183164370 ≤ n) (hhi : n ≤ 183326625) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 183326625 [16, 0, 2, 16, 32, 10, 2, 30, 2, 0, 22, 24, 2, 8, 14, 22, 4, 88, 40, 2, 18, 2, 18, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_183326626 {n : ℕ} (hlo : 183326626 ≤ n) (hhi : n ≤ 183488900) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 183488900 [44, 16, 36, 0, 6, 0, 62, 22, 76, 38, 0, 4, 2, 42, 14, 2, 0, 34, 10, 34, 14, 6, 46, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_183488901 {n : ℕ} (hlo : 183488901 ≤ n) (hhi : n ≤ 183651293) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 183651293 [4, 26, 16, 2, 18, 46, 0, 18, 40, 24, 40, 0, 14, 2, 14, 46, 2, 28, 0, 22, 28, 16, 8, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_183651294 {n : ℕ} (hlo : 183651294 ≤ n) (hhi : n ≤ 183813813) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 183813813 [4, 18, 2, 6, 40, 6, 2, 24, 6, 26, 2, 16, 62, 6, 4, 0, 28, 4, 10, 0, 16, 10, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_183813814 {n : ℕ} (hlo : 183813814 ≤ n) (hhi : n ≤ 183976394) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 183976394 [0, 6, 32, 16, 0, 14, 12, 18, 8, 44, 24, 10, 24, 10, 20, 14, 14, 6, 2, 22, 18, 4, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_183976395 {n : ℕ} (hlo : 183976395 ≤ n) (hhi : n ≤ 184139060) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 184139060 [10, 18, 0, 12, 12, 0, 2, 0, 2, 0, 2, 2, 22, 20, 42, 2, 6, 56, 0, 26, 24, 40, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_184139061 {n : ℕ} (hlo : 184139061 ≤ n) (hhi : n ≤ 184301664) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 184301664 [18, 78, 6, 76, 38, 12, 34, 0, 4, 56, 36, 34, 0, 8, 22, 2, 16, 38, 48, 2, 6, 10, 16, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_184301665 {n : ℕ} (hlo : 184301665 ≤ n) (hhi : n ≤ 184464413) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 184464413 [0, 14, 30, 60, 30, 22, 8, 30, 20, 18, 14, 22, 0, 10, 20, 8, 52, 8, 16, 22, 0, 16, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_184464414 {n : ℕ} (hlo : 184464414 ≤ n) (hhi : n ≤ 184627284) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 184627284 [0, 4, 2, 6, 58, 78, 12, 24, 4, 12, 2, 8, 4, 14, 2, 2, 2, 4, 12, 26, 10, 16, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_184627285 {n : ℕ} (hlo : 184627285 ≤ n) (hhi : n ≤ 184790202) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 184790202 [32, 0, 10, 38, 18, 12, 16, 20, 2, 44, 0, 2, 22, 24, 4, 2, 4, 14, 0, 46, 14, 4, 24, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_184790203 {n : ℕ} (hlo : 184790203 ≤ n) (hhi : n ≤ 184953224) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 184953224 [2, 10, 14, 28, 6, 8, 0, 6, 18, 2, 10, 14, 2, 26, 0, 16, 26, 10, 6, 8, 0, 16, 52, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_184953225 {n : ℕ} (hlo : 184953225 ≤ n) (hhi : n ≤ 185021191) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 185021191 [12, 0, 18, 6, 0, 12, 12, 16, 2, 14] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases h179612683 : n ≤ 179773346
  · exact covered_179612683 (by omega) h179612683
  by_cases h179773347 : n ≤ 179934077
  · exact covered_179773347 (by omega) h179773347
  by_cases h179934078 : n ≤ 180094901
  · exact covered_179934078 (by omega) h179934078
  by_cases h180094902 : n ≤ 180255773
  · exact covered_180094902 (by omega) h180094902
  by_cases h180255774 : n ≤ 180416738
  · exact covered_180255774 (by omega) h180255774
  by_cases h180416739 : n ≤ 180577760
  · exact covered_180416739 (by omega) h180416739
  by_cases h180577761 : n ≤ 180738887
  · exact covered_180577761 (by omega) h180577761
  by_cases h180738888 : n ≤ 180900074
  · exact covered_180738888 (by omega) h180738888
  by_cases h180900075 : n ≤ 181061334
  · exact covered_180900075 (by omega) h180900075
  by_cases h181061335 : n ≤ 181222655
  · exact covered_181061335 (by omega) h181061335
  by_cases h181222656 : n ≤ 181384071
  · exact covered_181222656 (by omega) h181222656
  by_cases h181384072 : n ≤ 181545579
  · exact covered_181384072 (by omega) h181384072
  by_cases h181545580 : n ≤ 181707147
  · exact covered_181545580 (by omega) h181545580
  by_cases h181707148 : n ≤ 181868712
  · exact covered_181707148 (by omega) h181707148
  by_cases h181868713 : n ≤ 182030372
  · exact covered_181868713 (by omega) h181868713
  by_cases h182030373 : n ≤ 182192139
  · exact covered_182030373 (by omega) h182030373
  by_cases h182192140 : n ≤ 182354024
  · exact covered_182192140 (by omega) h182192140
  by_cases h182354025 : n ≤ 182515944
  · exact covered_182354025 (by omega) h182354025
  by_cases h182515945 : n ≤ 182677970
  · exact covered_182515945 (by omega) h182515945
  by_cases h182677971 : n ≤ 182840030
  · exact covered_182677971 (by omega) h182677971
  by_cases h182840031 : n ≤ 183002166
  · exact covered_182840031 (by omega) h182840031
  by_cases h183002167 : n ≤ 183164369
  · exact covered_183002167 (by omega) h183002167
  by_cases h183164370 : n ≤ 183326625
  · exact covered_183164370 (by omega) h183164370
  by_cases h183326626 : n ≤ 183488900
  · exact covered_183326626 (by omega) h183326626
  by_cases h183488901 : n ≤ 183651293
  · exact covered_183488901 (by omega) h183488901
  by_cases h183651294 : n ≤ 183813813
  · exact covered_183651294 (by omega) h183651294
  by_cases h183813814 : n ≤ 183976394
  · exact covered_183813814 (by omega) h183813814
  by_cases h183976395 : n ≤ 184139060
  · exact covered_183976395 (by omega) h183976395
  by_cases h184139061 : n ≤ 184301664
  · exact covered_184139061 (by omega) h184139061
  by_cases h184301665 : n ≤ 184464413
  · exact covered_184301665 (by omega) h184301665
  by_cases h184464414 : n ≤ 184627284
  · exact covered_184464414 (by omega) h184464414
  by_cases h184627285 : n ≤ 184790202
  · exact covered_184627285 (by omega) h184627285
  by_cases h184790203 : n ≤ 184953224
  · exact covered_184790203 (by omega) h184790203
  exact covered_184953225 (by omega) hhi
