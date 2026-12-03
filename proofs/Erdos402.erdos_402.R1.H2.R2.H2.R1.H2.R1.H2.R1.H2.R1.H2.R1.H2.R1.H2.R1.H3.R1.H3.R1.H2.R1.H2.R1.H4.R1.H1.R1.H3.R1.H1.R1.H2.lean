import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

/-!
# Prime windows from 225,098,018 through 231,140,637
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_225098018 {n : ℕ} (hlo : 225098018 ≤ n) (hhi : n ≤ 225277864) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 225277864 [8, 0, 0, 30, 0, 16, 2, 6, 12, 12, 60, 44, 32, 94, 62, 54, 10, 6, 30, 4, 8, 0, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_225277865 {n : ℕ} (hlo : 225277865 ≤ n) (hhi : n ≤ 225457847) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 225457847 [2, 46, 24, 12, 0, 2, 4, 12, 0, 0, 10, 20, 8, 42, 4, 36, 10, 8, 4, 28, 16, 64, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_225457848 {n : ℕ} (hlo : 225457848 ≤ n) (hhi : n ≤ 225637889) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 225637889 [12, 22, 48, 18, 4, 2, 34, 8, 12, 22, 2, 28, 0, 22, 8, 24, 8, 2, 16, 16, 2, 28, 6, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_225637890 {n : ℕ} (hlo : 225637890 ≤ n) (hhi : n ≤ 225818035) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 225818035 [0, 20, 12, 18, 12, 12, 4, 6, 32, 16, 24, 4, 8, 14, 20, 6, 16, 44, 12, 12, 8, 4, 4, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_225818036 {n : ℕ} (hlo : 225818036 ≤ n) (hhi : n ≤ 225998206) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 225998206 [4, 46, 26, 44, 0, 28, 2, 66, 0, 12, 10, 50, 14, 22, 2, 18, 2, 32, 2, 18, 2, 4, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_225998207 {n : ℕ} (hlo : 225998207 ≤ n) (hhi : n ≤ 226178453) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 226178453 [4, 20, 16, 24, 2, 0, 6, 40, 12, 12, 44, 68, 18, 4, 2, 0, 2, 14, 2, 10, 40, 16, 0, 50] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_226178454 {n : ℕ} (hlo : 226178454 ≤ n) (hhi : n ≤ 226358737) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 226358737 [6, 22, 20, 0, 56, 30, 22, 8, 34, 14, 48, 6, 22, 6, 4, 26, 50, 0, 8, 12, 4, 38, 0, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_226358738 {n : ℕ} (hlo : 226358738 ≤ n) (hhi : n ≤ 226539116) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 226539116 [4, 14, 18, 42, 24, 28, 6, 38, 0, 12, 6, 0, 2, 4, 0, 26, 10, 0, 38, 72, 2, 34, 36, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_226539117 {n : ℕ} (hlo : 226539117 ≤ n) (hhi : n ≤ 226719599) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 226719599 [0, 16, 4, 0, 16, 6, 0, 12, 14, 28, 6, 40, 0, 34, 24, 8, 16, 6, 34, 8, 12, 58, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_226719600 {n : ℕ} (hlo : 226719600 ≤ n) (hhi : n ≤ 226900163) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 226900163 [6, 2, 34, 6, 8, 12, 6, 0, 10, 8, 12, 50, 2, 18, 16, 24, 2, 20, 52, 8, 0, 8, 6, 38] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_226900164 {n : ℕ} (hlo : 226900164 ≤ n) (hhi : n ≤ 227080801) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 227080801 [18, 2, 34, 0, 12, 14, 18, 28, 14, 0, 36, 18, 4, 0, 28, 20, 2, 2, 38, 2, 18, 16, 4, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_227080802 {n : ℕ} (hlo : 227080802 ≤ n) (hhi : n ≤ 227261434) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 227261434 [44, 12, 10, 0, 52, 8, 4, 14, 10, 50, 106, 22, 8, 0, 46, 24, 4, 0, 28, 4, 38, 4, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_227261435 {n : ℕ} (hlo : 227261435 ≤ n) (hhi : n ≤ 227442161) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 227442161 [22, 40, 8, 0, 18, 8, 18, 36, 12, 42, 10, 14, 8, 32, 8, 22, 20, 14, 66, 18, 2, 4, 28, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_227442162 {n : ℕ} (hlo : 227442162 ≤ n) (hhi : n ≤ 227623009) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 227623009 [16, 12, 40, 4, 0, 14, 6, 4, 18, 2, 0, 8, 0, 56, 14, 2, 8, 34, 8, 52, 28, 2, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_227623010 {n : ℕ} (hlo : 227623010 ≤ n) (hhi : n ≤ 227803925) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 227803925 [22, 2, 18, 6, 4, 6, 26, 18, 4, 6, 6, 26, 28, 26, 42, 22, 2, 18, 38, 16, 0, 16, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_227803926 {n : ℕ} (hlo : 227803926 ≤ n) (hhi : n ≤ 227984914) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 227984914 [22, 22, 42, 6, 16, 0, 14, 0, 16, 2, 36, 36, 2, 10, 6, 14, 14, 32, 22, 16, 10, 10, 14, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_227984915 {n : ℕ} (hlo : 227984915 ≤ n) (hhi : n ≤ 228165922) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 228165922 [10, 46, 10, 24, 4, 18, 24, 6, 30, 18, 6, 4, 30, 10, 0, 16, 0, 16, 2, 32, 76, 22, 0, 64] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_228165923 {n : ℕ} (hlo : 228165923 ≤ n) (hhi : n ≤ 228347017) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 228347017 [14, 34, 6, 0, 6, 12, 16, 56, 10, 8, 10, 10, 18, 40, 32, 2, 26, 2, 20, 4, 8, 84, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_228347018 {n : ℕ} (hlo : 228347018 ≤ n) (hhi : n ≤ 228528257) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 228528257 [2, 28, 12, 0, 6, 0, 4, 50, 18, 6, 4, 4, 2, 0, 20, 2, 38, 4, 2, 52, 4, 26, 0, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_228528258 {n : ℕ} (hlo : 228528258 ≤ n) (hhi : n ≤ 228709498) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 228709498 [22, 12, 4, 10, 0, 26, 30, 28, 12, 18, 68, 20, 14, 14, 14, 20, 8, 54, 32, 18, 2, 0, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_228709499 {n : ℕ} (hlo : 228709499 ≤ n) (hhi : n ≤ 228890786) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 228890786 [8, 22, 12, 6, 36, 0, 12, 28, 6, 66, 20, 8, 8, 32, 24, 8, 34, 32, 14, 4, 38, 18, 40, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_228890787 {n : ℕ} (hlo : 228890787 ≤ n) (hhi : n ≤ 229072214) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 229072214 [12, 8, 12, 6, 16, 8, 30, 58, 14, 10, 38, 14, 12, 34, 0, 4, 0, 2, 16, 4, 2, 16, 10, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_229072215 {n : ℕ} (hlo : 229072215 ≤ n) (hhi : n ≤ 229253611) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 229253611 [30, 46, 2, 14, 36, 34, 0, 6, 20, 12, 22, 14, 26, 26, 8, 26, 86, 10, 14, 52, 34, 26, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_229253612 {n : ℕ} (hlo : 229253612 ≤ n) (hhi : n ≤ 229435159) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 229435159 [22, 2, 0, 10, 0, 6, 30, 0, 8, 36, 12, 0, 8, 50, 68, 16, 6, 8, 2, 10, 18, 50, 24, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_229435160 {n : ℕ} (hlo : 229435160 ≤ n) (hhi : n ≤ 229616812) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 229616812 [16, 4, 2, 14, 12, 30, 10, 0, 8, 82, 0, 28, 2, 44, 0, 10, 8, 8, 12, 4, 18, 2, 16, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_229616813 {n : ℕ} (hlo : 229616813 ≤ n) (hhi : n ≤ 229798493) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 229798493 [38, 18, 34, 0, 6, 54, 18, 12, 12, 4, 6, 10, 2, 42, 50, 2, 4, 12, 10, 28, 22, 28, 4, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_229798494 {n : ℕ} (hlo : 229798494 ≤ n) (hhi : n ≤ 229980187) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 229980187 [34, 10, 0, 72, 12, 52, 18, 12, 2, 40, 8, 24, 10, 8, 30, 8, 20, 8, 56, 6, 38, 34, 4, 30] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_229980188 {n : ℕ} (hlo : 229980188 ≤ n) (hhi : n ≤ 230161991) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 230161991 [16, 4, 4, 10, 18, 6, 78, 20, 40, 14, 10, 8, 10, 6, 44, 20, 10, 12, 32, 10, 24, 4, 56, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_230161992 {n : ℕ} (hlo : 230161992 ≤ n) (hhi : n ≤ 230343875) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 230343875 [4, 0, 4, 54, 6, 0, 46, 44, 0, 28, 66, 10, 20, 6, 16, 2, 18, 8, 28, 32, 18, 10, 8, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_230343876 {n : ℕ} (hlo : 230343876 ≤ n) (hhi : n ≤ 230525902) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 230525902 [22, 6, 20, 0, 8, 18, 4, 0, 50, 10, 0, 20, 4, 2, 20, 24, 2, 2, 8, 24, 26, 6, 4, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_230525903 {n : ℕ} (hlo : 230525903 ≤ n) (hhi : n ≤ 230707826) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 230707826 [14, 108, 32, 24, 0, 2, 4, 0, 26, 46, 24, 22, 24, 8, 32, 8, 2, 34, 96, 0, 10, 38, 24, 74] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_230707827 {n : ℕ} (hlo : 230707827 ≤ n) (hhi : n ≤ 230889989) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 230889989 [16, 10, 28, 60, 6, 26, 4, 26, 0, 10, 0, 44, 14, 20, 4, 20, 8, 2, 6, 0, 2, 6, 2, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_230889990 {n : ℕ} (hlo : 230889990 ≤ n) (hhi : n ≤ 231072281) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 231072281 [6, 26, 0, 0, 24, 0, 4, 14, 16, 0, 14, 14, 6, 4, 0, 4, 2, 12, 8, 4, 22, 4, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_231072282 {n : ℕ} (hlo : 231072282 ≤ n) (hhi : n ≤ 231140637) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 231140637 [0, 14, 22, 2, 16, 24, 12, 26, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h225098018 : n ≤ 225277864
  · exact covered_225098018 (by omega) h225098018
  by_cases h225277865 : n ≤ 225457847
  · exact covered_225277865 (by omega) h225277865
  by_cases h225457848 : n ≤ 225637889
  · exact covered_225457848 (by omega) h225457848
  by_cases h225637890 : n ≤ 225818035
  · exact covered_225637890 (by omega) h225637890
  by_cases h225818036 : n ≤ 225998206
  · exact covered_225818036 (by omega) h225818036
  by_cases h225998207 : n ≤ 226178453
  · exact covered_225998207 (by omega) h225998207
  by_cases h226178454 : n ≤ 226358737
  · exact covered_226178454 (by omega) h226178454
  by_cases h226358738 : n ≤ 226539116
  · exact covered_226358738 (by omega) h226358738
  by_cases h226539117 : n ≤ 226719599
  · exact covered_226539117 (by omega) h226539117
  by_cases h226719600 : n ≤ 226900163
  · exact covered_226719600 (by omega) h226719600
  by_cases h226900164 : n ≤ 227080801
  · exact covered_226900164 (by omega) h226900164
  by_cases h227080802 : n ≤ 227261434
  · exact covered_227080802 (by omega) h227080802
  by_cases h227261435 : n ≤ 227442161
  · exact covered_227261435 (by omega) h227261435
  by_cases h227442162 : n ≤ 227623009
  · exact covered_227442162 (by omega) h227442162
  by_cases h227623010 : n ≤ 227803925
  · exact covered_227623010 (by omega) h227623010
  by_cases h227803926 : n ≤ 227984914
  · exact covered_227803926 (by omega) h227803926
  by_cases h227984915 : n ≤ 228165922
  · exact covered_227984915 (by omega) h227984915
  by_cases h228165923 : n ≤ 228347017
  · exact covered_228165923 (by omega) h228165923
  by_cases h228347018 : n ≤ 228528257
  · exact covered_228347018 (by omega) h228347018
  by_cases h228528258 : n ≤ 228709498
  · exact covered_228528258 (by omega) h228528258
  by_cases h228709499 : n ≤ 228890786
  · exact covered_228709499 (by omega) h228709499
  by_cases h228890787 : n ≤ 229072214
  · exact covered_228890787 (by omega) h228890787
  by_cases h229072215 : n ≤ 229253611
  · exact covered_229072215 (by omega) h229072215
  by_cases h229253612 : n ≤ 229435159
  · exact covered_229253612 (by omega) h229253612
  by_cases h229435160 : n ≤ 229616812
  · exact covered_229435160 (by omega) h229435160
  by_cases h229616813 : n ≤ 229798493
  · exact covered_229616813 (by omega) h229616813
  by_cases h229798494 : n ≤ 229980187
  · exact covered_229798494 (by omega) h229798494
  by_cases h229980188 : n ≤ 230161991
  · exact covered_229980188 (by omega) h229980188
  by_cases h230161992 : n ≤ 230343875
  · exact covered_230161992 (by omega) h230161992
  by_cases h230343876 : n ≤ 230525902
  · exact covered_230343876 (by omega) h230343876
  by_cases h230525903 : n ≤ 230707826
  · exact covered_230525903 (by omega) h230525903
  by_cases h230707827 : n ≤ 230889989
  · exact covered_230707827 (by omega) h230707827
  by_cases h230889990 : n ≤ 231072281
  · exact covered_230889990 (by omega) h230889990
  exact covered_231072282 (by omega) hhi
