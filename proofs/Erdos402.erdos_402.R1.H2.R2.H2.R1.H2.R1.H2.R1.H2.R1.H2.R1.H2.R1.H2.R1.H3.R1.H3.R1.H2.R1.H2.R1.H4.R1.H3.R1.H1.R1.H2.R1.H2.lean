import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-!
# Prime windows from 635,757,132 through 645,901,674
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_635757132 {n : ℕ} (hlo : 635757132 ≤ n) (hhi : n ≤ 636059549) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 636059549 [76, 0, 2, 40, 10, 16, 18, 18, 12, 0, 0, 4, 2, 10, 32, 14, 2, 50, 0, 8, 28, 24, 8, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_636059550 {n : ℕ} (hlo : 636059550 ≤ n) (hhi : n ≤ 636362038) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 636362038 [12, 8, 4, 22, 40, 0, 14, 8, 24, 4, 12, 0, 20, 4, 8, 2, 12, 14, 50, 82, 18, 34, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_636362039 {n : ℕ} (hlo : 636362039 ≤ n) (hhi : n ≤ 636664628) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 636664628 [76, 8, 18, 8, 16, 10, 36, 10, 0, 0, 0, 30, 6, 26, 0, 54, 4, 2, 8, 12, 2, 16, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_636664629 {n : ℕ} (hlo : 636664629 ≤ n) (hhi : n ≤ 636967264) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 636967264 [16, 34, 4, 22, 30, 4, 8, 50, 4, 8, 36, 28, 20, 12, 4, 14, 4, 6, 4, 8, 18, 4, 38, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_636967265 {n : ℕ} (hlo : 636967265 ≤ n) (hhi : n ≤ 637269887) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 637269887 [2, 40, 48, 8, 30, 32, 0, 28, 36, 12, 12, 60, 20, 4, 2, 2, 26, 2, 68, 26, 14, 18, 40, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_637269888 {n : ℕ} (hlo : 637269888 ≤ n) (hhi : n ≤ 637572611) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 637572611 [24, 38, 6, 14, 34, 6, 28, 40, 86, 40, 20, 16, 18, 60, 8, 6, 4, 8, 0, 2, 4, 12, 32, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_637572612 {n : ℕ} (hlo : 637572612 ≤ n) (hhi : n ≤ 637875448) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 637875448 [10, 12, 64, 52, 20, 12, 2, 18, 14, 4, 54, 2, 6, 6, 4, 14, 8, 4, 12, 62, 4, 14, 6, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_637875449 {n : ℕ} (hlo : 637875449 ≤ n) (hhi : n ≤ 638178301) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 638178301 [28, 4, 20, 42, 14, 16, 48, 0, 6, 34, 14, 0, 6, 22, 14, 6, 26, 32, 98, 26, 8, 56, 22, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_638178302 {n : ℕ} (hlo : 638178302 ≤ n) (hhi : n ≤ 638481325) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 638481325 [10, 20, 0, 2, 24, 4, 14, 8, 0, 16, 12, 24, 38, 46, 6, 26, 2, 4, 0, 40, 36, 8, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_638481326 {n : ℕ} (hlo : 638481326 ≤ n) (hhi : n ≤ 638784407) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 638784407 [2, 6, 2, 34, 0, 10, 34, 12, 6, 0, 12, 12, 12, 0, 16, 10, 50, 48, 46, 6, 34, 0, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_638784408 {n : ℕ} (hlo : 638784408 ≤ n) (hhi : n ≤ 639087575) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 639087575 [24, 10, 10, 2, 0, 22, 4, 18, 78, 6, 0, 4, 20, 0, 24, 0, 2, 28, 0, 34, 20, 6, 14, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_639087576 {n : ℕ} (hlo : 639087576 ≤ n) (hhi : n ≤ 639390803) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 639390803 [18, 22, 2, 12, 8, 0, 2, 26, 10, 38, 18, 18, 0, 16, 8, 26, 2, 20, 26, 24, 16, 8, 44, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_639390804 {n : ℕ} (hlo : 639390804 ≤ n) (hhi : n ≤ 639694058) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 639694058 [16, 6, 8, 0, 16, 2, 4, 6, 44, 0, 22, 24, 38, 90, 12, 20, 8, 56, 14, 2, 0, 10, 32, 32] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_639694059 {n : ℕ} (hlo : 639694059 ≤ n) (hhi : n ≤ 639997426) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 639997426 [4, 16, 4, 18, 8, 18, 50, 12, 12, 6, 68, 6, 6, 6, 16, 44, 8, 2, 4, 14, 14, 0, 28, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_639997427 {n : ℕ} (hlo : 639997427 ≤ n) (hhi : n ≤ 640300783) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 640300783 [56, 36, 20, 22, 12, 10, 10, 10, 12, 18, 18, 6, 26, 10, 14, 62, 18, 82, 6, 34, 0, 8, 2, 54] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_640300784 {n : ℕ} (hlo : 640300784 ≤ n) (hhi : n ≤ 640604264) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 640604264 [4, 26, 130, 36, 26, 6, 4, 10, 20, 6, 6, 10, 18, 0, 26, 30, 2, 16, 12, 8, 4, 24, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_640604265 {n : ℕ} (hlo : 640604265 ≤ n) (hhi : n ≤ 640907915) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 640907915 [0, 14, 16, 16, 4, 0, 2, 0, 18, 14, 4, 30, 6, 2, 18, 6, 2, 28, 0, 10, 0, 46, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_640907916 {n : ℕ} (hlo : 640907916 ≤ n) (hhi : n ≤ 641211502) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 641211502 [0, 16, 10, 52, 28, 2, 4, 8, 66, 6, 10, 18, 98, 4, 20, 56, 6, 32, 10, 44, 20, 2, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_641211503 {n : ℕ} (hlo : 641211503 ≤ n) (hhi : n ≤ 641515228) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 641515228 [2, 36, 4, 2, 4, 16, 54, 0, 36, 6, 22, 14, 6, 10, 8, 2, 2, 0, 14, 26, 38, 28, 14, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_641515229 {n : ℕ} (hlo : 641515229 ≤ n) (hhi : n ≤ 641819002) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 641819002 [28, 16, 20, 22, 22, 6, 50, 18, 26, 6, 24, 22, 2, 28, 26, 0, 38, 22, 0, 8, 2, 4, 2, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_641819003 {n : ℕ} (hlo : 641819003 ≤ n) (hhi : n ≤ 642122854) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 642122854 [8, 10, 16, 36, 2, 4, 12, 0, 0, 4, 18, 12, 14, 18, 10, 2, 8, 4, 56, 8, 6, 8, 106, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_642122855 {n : ℕ} (hlo : 642122855 ≤ n) (hhi : n ≤ 642426734) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 642426734 [16, 88, 8, 34, 18, 32, 4, 56, 4, 12, 18, 0, 2, 6, 76, 2, 52, 2, 50, 0, 16, 6, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_642426735 {n : ℕ} (hlo : 642426735 ≤ n) (hhi : n ≤ 642730687) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 642730687 [0, 16, 16, 14, 16, 30, 4, 0, 78, 22, 84, 0, 78, 18, 0, 16, 12, 8, 2, 40, 6, 14, 28, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_642730688 {n : ℕ} (hlo : 642730688 ≤ n) (hhi : n ≤ 643034759) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 643034759 [26, 10, 4, 48, 4, 4, 26, 12, 6, 18, 12, 0, 8, 4, 6, 40, 2, 14, 38, 12, 80, 10, 0, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_643034760 {n : ℕ} (hlo : 643034760 ≤ n) (hhi : n ≤ 643338967) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 643338967 [6, 22, 22, 88, 4, 4, 40, 16, 2, 0, 0, 22, 2, 6, 0, 12, 4, 0, 10, 6, 2, 8, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_643338968 {n : ℕ} (hlo : 643338968 ≤ n) (hhi : n ≤ 643643171) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 643643171 [8, 16, 12, 8, 16, 16, 36, 24, 22, 20, 18, 22, 8, 10, 32, 14, 2, 24, 10, 24, 46, 0, 14, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_643643172 {n : ℕ} (hlo : 643643172 ≤ n) (hhi : n ≤ 643947413) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 643947413 [12, 4, 2, 28, 76, 28, 6, 4, 24, 44, 22, 44, 16, 12, 6, 16, 2, 36, 8, 50, 4, 38, 6, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_643947414 {n : ℕ} (hlo : 643947414 ≤ n) (hhi : n ≤ 644251792) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 644251792 [0, 8, 36, 4, 4, 4, 10, 10, 26, 6, 34, 6, 8, 16, 90, 16, 18, 14, 4, 0, 14, 2, 32, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_644251793 {n : ℕ} (hlo : 644251793 ≤ n) (hhi : n ≤ 644556205) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 644556205 [2, 4, 18, 10, 74, 16, 16, 2, 10, 6, 12, 48, 0, 20, 6, 2, 8, 18, 8, 74, 2, 20, 14, 60] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_644556206 {n : ℕ} (hlo : 644556206 ≤ n) (hhi : n ≤ 644860697) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 644860697 [38, 10, 36, 26, 4, 6, 10, 42, 10, 2, 28, 8, 10, 2, 4, 2, 10, 12, 14, 22, 38, 12, 56, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_644860698 {n : ℕ} (hlo : 644860698 ≤ n) (hhi : n ≤ 645165325) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 645165325 [34, 4, 52, 4, 4, 6, 20, 26, 0, 12, 10, 18, 20, 10, 6, 16, 2, 18, 4, 0, 20, 2, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_645165326 {n : ℕ} (hlo : 645165326 ≤ n) (hhi : n ≤ 645469985) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 645469985 [20, 0, 4, 46, 10, 22, 4, 22, 6, 2, 0, 10, 20, 34, 12, 10, 8, 56, 24, 22, 8, 18, 28, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_645469986 {n : ℕ} (hlo : 645469986 ≤ n) (hhi : n ≤ 645774670) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 645774670 [54, 2, 78, 22, 8, 10, 4, 50, 22, 0, 60, 0, 2, 0, 6, 2, 24, 2, 52, 0, 10, 42, 2, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_645774671 {n : ℕ} (hlo : 645774671 ≤ n) (hhi : n ≤ 645901674) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 645901674 [14, 4, 34, 4, 4, 12, 26, 32, 4, 6] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro n hlo hhi
  by_cases h635757132 : n ≤ 636059549
  · exact covered_635757132 (by omega) h635757132
  by_cases h636059550 : n ≤ 636362038
  · exact covered_636059550 (by omega) h636059550
  by_cases h636362039 : n ≤ 636664628
  · exact covered_636362039 (by omega) h636362039
  by_cases h636664629 : n ≤ 636967264
  · exact covered_636664629 (by omega) h636664629
  by_cases h636967265 : n ≤ 637269887
  · exact covered_636967265 (by omega) h636967265
  by_cases h637269888 : n ≤ 637572611
  · exact covered_637269888 (by omega) h637269888
  by_cases h637572612 : n ≤ 637875448
  · exact covered_637572612 (by omega) h637572612
  by_cases h637875449 : n ≤ 638178301
  · exact covered_637875449 (by omega) h637875449
  by_cases h638178302 : n ≤ 638481325
  · exact covered_638178302 (by omega) h638178302
  by_cases h638481326 : n ≤ 638784407
  · exact covered_638481326 (by omega) h638481326
  by_cases h638784408 : n ≤ 639087575
  · exact covered_638784408 (by omega) h638784408
  by_cases h639087576 : n ≤ 639390803
  · exact covered_639087576 (by omega) h639087576
  by_cases h639390804 : n ≤ 639694058
  · exact covered_639390804 (by omega) h639390804
  by_cases h639694059 : n ≤ 639997426
  · exact covered_639694059 (by omega) h639694059
  by_cases h639997427 : n ≤ 640300783
  · exact covered_639997427 (by omega) h639997427
  by_cases h640300784 : n ≤ 640604264
  · exact covered_640300784 (by omega) h640300784
  by_cases h640604265 : n ≤ 640907915
  · exact covered_640604265 (by omega) h640604265
  by_cases h640907916 : n ≤ 641211502
  · exact covered_640907916 (by omega) h640907916
  by_cases h641211503 : n ≤ 641515228
  · exact covered_641211503 (by omega) h641211503
  by_cases h641515229 : n ≤ 641819002
  · exact covered_641515229 (by omega) h641515229
  by_cases h641819003 : n ≤ 642122854
  · exact covered_641819003 (by omega) h641819003
  by_cases h642122855 : n ≤ 642426734
  · exact covered_642122855 (by omega) h642122855
  by_cases h642426735 : n ≤ 642730687
  · exact covered_642426735 (by omega) h642426735
  by_cases h642730688 : n ≤ 643034759
  · exact covered_642730688 (by omega) h642730688
  by_cases h643034760 : n ≤ 643338967
  · exact covered_643034760 (by omega) h643034760
  by_cases h643338968 : n ≤ 643643171
  · exact covered_643338968 (by omega) h643338968
  by_cases h643643172 : n ≤ 643947413
  · exact covered_643643172 (by omega) h643643172
  by_cases h643947414 : n ≤ 644251792
  · exact covered_643947414 (by omega) h643947414
  by_cases h644251793 : n ≤ 644556205
  · exact covered_644251793 (by omega) h644251793
  by_cases h644556206 : n ≤ 644860697
  · exact covered_644556206 (by omega) h644556206
  by_cases h644860698 : n ≤ 645165325
  · exact covered_644860698 (by omega) h644860698
  by_cases h645165326 : n ≤ 645469985
  · exact covered_645165326 (by omega) h645165326
  by_cases h645469986 : n ≤ 645774670
  · exact covered_645469986 (by omega) h645469986
  exact covered_645774671 (by omega) hhi
