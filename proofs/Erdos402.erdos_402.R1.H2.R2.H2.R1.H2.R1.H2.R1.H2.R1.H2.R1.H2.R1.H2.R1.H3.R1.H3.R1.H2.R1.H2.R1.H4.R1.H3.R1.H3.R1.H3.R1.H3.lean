import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1

/-!
# Prime windows from 949,962,937 through 962,355,946
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_949962937 {n : ℕ} (hlo : 949962937 ≤ n) (hhi : n ≤ 950332692) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 950332692 [0, 2, 6, 2, 14, 4, 26, 32, 6, 38, 0, 20, 6, 58, 2, 16, 4, 12, 4, 2, 4, 48, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_950332693 {n : ℕ} (hlo : 950332693 ≤ n) (hhi : n ≤ 950702540) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 950702540 [6, 26, 30, 2, 10, 2, 26, 2, 2, 8, 8, 18, 16, 2, 22, 6, 14, 18, 18, 4, 8, 18, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_950702541 {n : ℕ} (hlo : 950702541 ≤ n) (hhi : n ≤ 951072363) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 951072363 [10, 42, 10, 8, 14, 56, 2, 36, 22, 42, 0, 10, 14, 18, 22, 2, 60, 28, 24, 6, 22, 8, 4, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_951072364 {n : ℕ} (hlo : 951072364 ≤ n) (hhi : n ≤ 951442272) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 951442272 [18, 2, 2, 12, 26, 2, 4, 42, 20, 2, 16, 4, 4, 18, 14, 4, 0, 172, 10, 2, 0, 16, 18, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_951442273 {n : ℕ} (hlo : 951442273 ≤ n) (hhi : n ≤ 951812241) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 951812241 [8, 36, 54, 10, 20, 18, 32, 20, 22, 18, 4, 34, 6, 44, 30, 10, 16, 10, 4, 14, 34, 2, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_951812242 {n : ℕ} (hlo : 951812242 ≤ n) (hhi : n ≤ 952182324) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 952182324 [6, 18, 26, 20, 10, 0, 8, 2, 4, 2, 14, 12, 16, 10, 32, 34, 24, 28, 24, 40, 2, 12, 18, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_952182325 {n : ℕ} (hlo : 952182325 ≤ n) (hhi : n ≤ 952552431) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 952552431 [2, 28, 4, 24, 46, 44, 48, 20, 2, 50, 18, 4, 2, 6, 8, 22, 22, 0, 28, 6, 18, 24, 0, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_952552432 {n : ℕ} (hlo : 952552432 ≤ n) (hhi : n ≤ 952922586) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 952922586 [6, 12, 34, 0, 34, 84, 14, 8, 14, 28, 20, 0, 2, 4, 28, 18, 32, 40, 14, 36, 24, 34, 2, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_952922587 {n : ℕ} (hlo : 952922587 ≤ n) (hhi : n ≤ 953292848) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 953292848 [6, 14, 8, 60, 14, 10, 50, 2, 50, 24, 24, 2, 6, 28, 10, 4, 22, 20, 42, 6, 6, 26, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_953292849 {n : ℕ} (hlo : 953292849 ≤ n) (hhi : n ≤ 953663199) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 953663199 [0, 34, 8, 14, 44, 22, 0, 2, 16, 6, 18, 14, 70, 6, 2, 12, 8, 28, 2, 6, 42, 24, 18, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_953663200 {n : ℕ} (hlo : 953663200 ≤ n) (hhi : n ≤ 954033597) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 954033597 [2, 18, 6, 44, 10, 20, 14, 8, 18, 2, 6, 10, 2, 18, 22, 100, 56, 34, 0, 6, 2, 24, 12, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_954033598 {n : ℕ} (hlo : 954033598 ≤ n) (hhi : n ≤ 954403947) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 954403947 [54, 38, 0, 22, 126, 86, 74, 4, 0, 40, 2, 12, 10, 32, 24, 10, 20, 52, 20, 0, 18, 40, 2, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_954403948 {n : ℕ} (hlo : 954403948 ≤ n) (hhi : n ≤ 954774455) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 954774455 [18, 62, 12, 32, 20, 8, 16, 24, 2, 34, 70, 14, 10, 0, 14, 78, 40, 4, 0, 4, 20, 28, 8, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_954774456 {n : ℕ} (hlo : 954774456 ≤ n) (hhi : n ≤ 955145123) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 955145123 [22, 6, 32, 2, 22, 14, 6, 22, 30, 20, 24, 14, 4, 18, 8, 6, 2, 0, 6, 10, 2, 34, 38, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_955145124 {n : ℕ} (hlo : 955145124 ≤ n) (hhi : n ≤ 955515791) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 955515791 [6, 18, 18, 8, 4, 38, 30, 32, 46, 6, 34, 28, 16, 22, 4, 84, 22, 8, 8, 6, 16, 24, 20, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_955515792 {n : ℕ} (hlo : 955515792 ≤ n) (hhi : n ≤ 955886510) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 955886510 [0, 18, 30, 14, 26, 62, 22, 30, 4, 0, 76, 40, 12, 4, 8, 10, 24, 16, 6, 18, 10, 6, 90, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_955886511 {n : ℕ} (hlo : 955886511 ≤ n) (hhi : n ≤ 956257410) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 956257410 [22, 18, 2, 4, 20, 0, 50, 16, 26, 12, 4, 22, 10, 4, 6, 4, 40, 2, 14, 10, 0, 26, 6, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_956257411 {n : ℕ} (hlo : 956257411 ≤ n) (hhi : n ≤ 956628374) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 956628374 [18, 18, 14, 8, 2, 28, 20, 14, 8, 2, 16, 2, 16, 42, 2, 88, 4, 4, 0, 2, 0, 28, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_956628375 {n : ℕ} (hlo : 956628375 ≤ n) (hhi : n ≤ 956999306) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 956999306 [16, 6, 32, 76, 24, 10, 32, 14, 20, 6, 22, 52, 18, 26, 40, 28, 12, 14, 6, 8, 52, 24, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_956999307 {n : ℕ} (hlo : 956999307 ≤ n) (hhi : n ≤ 957370367) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 957370367 [4, 24, 2, 38, 4, 0, 34, 68, 8, 42, 12, 10, 4, 4, 16, 4, 22, 34, 22, 2, 46, 0, 6, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_957370368 {n : ℕ} (hlo : 957370368 ≤ n) (hhi : n ≤ 957741527) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 957741527 [34, 12, 2, 20, 4, 2, 6, 40, 18, 8, 6, 16, 26, 22, 12, 38, 22, 18, 36, 0, 16, 2, 6, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_957741528 {n : ℕ} (hlo : 957741528 ≤ n) (hhi : n ≤ 958112726) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 958112726 [58, 12, 20, 14, 26, 10, 36, 4, 26, 8, 20, 4, 4, 6, 68, 16, 22, 28, 24, 2, 4, 14, 10, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_958112727 {n : ℕ} (hlo : 958112727 ≤ n) (hhi : n ≤ 958484024) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 958484024 [52, 32, 6, 8, 26, 14, 22, 2, 14, 72, 18, 8, 42, 2, 24, 2, 0, 2, 6, 6, 14, 0, 18, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_958484025 {n : ℕ} (hlo : 958484025 ≤ n) (hhi : n ≤ 958855379) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 958855379 [16, 2, 0, 26, 20, 70, 26, 24, 2, 2, 12, 2, 42, 20, 4, 10, 16, 46, 26, 12, 16, 6, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_958855380 {n : ℕ} (hlo : 958855380 ≤ n) (hhi : n ≤ 959226845) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 959226845 [0, 48, 18, 2, 4, 6, 8, 4, 2, 0, 10, 54, 20, 24, 2, 0, 34, 26, 6, 8, 12, 30, 22, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_959226846 {n : ℕ} (hlo : 959226846 ≤ n) (hhi : n ≤ 959598309) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 959598309 [4, 48, 68, 14, 38, 8, 10, 6, 34, 2, 16, 26, 10, 18, 4, 2, 6, 86, 2, 6, 58, 18, 6, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_959598310 {n : ℕ} (hlo : 959598310 ≤ n) (hhi : n ≤ 959969865) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 959969865 [36, 24, 10, 18, 8, 4, 18, 8, 10, 32, 8, 16, 12, 14, 16, 18, 20, 24, 60, 6, 36, 4, 0, 48] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_959969866 {n : ℕ} (hlo : 959969866 ≤ n) (hhi : n ≤ 960341520) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 960341520 [2, 6, 20, 8, 18, 14, 16, 38, 24, 4, 10, 26, 28, 24, 14, 12, 16, 38, 26, 0, 4, 20, 6, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_960341521 {n : ℕ} (hlo : 960341521 ≤ n) (hhi : n ≤ 960713231) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 960713231 [0, 24, 28, 0, 16, 8, 24, 10, 2, 42, 10, 30, 8, 40, 12, 10, 2, 16, 30, 48, 14, 30, 16, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_960713232 {n : ℕ} (hlo : 960713232 ≤ n) (hhi : n ≤ 961085076) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 961085076 [6, 10, 52, 14, 2, 0, 14, 16, 0, 10, 2, 6, 2, 40, 6, 10, 40, 2, 14, 0, 4, 32, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_961085077 {n : ℕ} (hlo : 961085077 ≤ n) (hhi : n ≤ 961456940) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 961456940 [42, 26, 2, 20, 6, 14, 2, 14, 8, 20, 10, 12, 22, 2, 10, 34, 18, 40, 42, 10, 18, 26, 0, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_961456941 {n : ℕ} (hlo : 961456941 ≤ n) (hhi : n ≤ 961828886) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 961828886 [34, 2, 0, 10, 6, 74, 16, 6, 28, 0, 4, 0, 4, 2, 22, 0, 4, 46, 22, 30, 14, 18, 4, 44] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_961828887 {n : ℕ} (hlo : 961828887 ≤ n) (hhi : n ≤ 962200916) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 962200916 [54, 0, 8, 24, 46, 8, 6, 10, 2, 14, 22, 4, 22, 4, 44, 4, 16, 34, 0, 0, 20, 18, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_962200917 {n : ℕ} (hlo : 962200917 ≤ n) (hhi : n ≤ 962355946) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 962355946 [22, 30, 4, 12, 20, 14, 44, 2, 8, 4] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro n hlo hhi
  by_cases h949962937 : n ≤ 950332692
  · exact covered_949962937 (by omega) h949962937
  by_cases h950332693 : n ≤ 950702540
  · exact covered_950332693 (by omega) h950332693
  by_cases h950702541 : n ≤ 951072363
  · exact covered_950702541 (by omega) h950702541
  by_cases h951072364 : n ≤ 951442272
  · exact covered_951072364 (by omega) h951072364
  by_cases h951442273 : n ≤ 951812241
  · exact covered_951442273 (by omega) h951442273
  by_cases h951812242 : n ≤ 952182324
  · exact covered_951812242 (by omega) h951812242
  by_cases h952182325 : n ≤ 952552431
  · exact covered_952182325 (by omega) h952182325
  by_cases h952552432 : n ≤ 952922586
  · exact covered_952552432 (by omega) h952552432
  by_cases h952922587 : n ≤ 953292848
  · exact covered_952922587 (by omega) h952922587
  by_cases h953292849 : n ≤ 953663199
  · exact covered_953292849 (by omega) h953292849
  by_cases h953663200 : n ≤ 954033597
  · exact covered_953663200 (by omega) h953663200
  by_cases h954033598 : n ≤ 954403947
  · exact covered_954033598 (by omega) h954033598
  by_cases h954403948 : n ≤ 954774455
  · exact covered_954403948 (by omega) h954403948
  by_cases h954774456 : n ≤ 955145123
  · exact covered_954774456 (by omega) h954774456
  by_cases h955145124 : n ≤ 955515791
  · exact covered_955145124 (by omega) h955145124
  by_cases h955515792 : n ≤ 955886510
  · exact covered_955515792 (by omega) h955515792
  by_cases h955886511 : n ≤ 956257410
  · exact covered_955886511 (by omega) h955886511
  by_cases h956257411 : n ≤ 956628374
  · exact covered_956257411 (by omega) h956257411
  by_cases h956628375 : n ≤ 956999306
  · exact covered_956628375 (by omega) h956628375
  by_cases h956999307 : n ≤ 957370367
  · exact covered_956999307 (by omega) h956999307
  by_cases h957370368 : n ≤ 957741527
  · exact covered_957370368 (by omega) h957370368
  by_cases h957741528 : n ≤ 958112726
  · exact covered_957741528 (by omega) h957741528
  by_cases h958112727 : n ≤ 958484024
  · exact covered_958112727 (by omega) h958112727
  by_cases h958484025 : n ≤ 958855379
  · exact covered_958484025 (by omega) h958484025
  by_cases h958855380 : n ≤ 959226845
  · exact covered_958855380 (by omega) h958855380
  by_cases h959226846 : n ≤ 959598309
  · exact covered_959226846 (by omega) h959226846
  by_cases h959598310 : n ≤ 959969865
  · exact covered_959598310 (by omega) h959598310
  by_cases h959969866 : n ≤ 960341520
  · exact covered_959969866 (by omega) h959969866
  by_cases h960341521 : n ≤ 960713231
  · exact covered_960341521 (by omega) h960341521
  by_cases h960713232 : n ≤ 961085076
  · exact covered_960713232 (by omega) h960713232
  by_cases h961085077 : n ≤ 961456940
  · exact covered_961085077 (by omega) h961085077
  by_cases h961456941 : n ≤ 961828886
  · exact covered_961456941 (by omega) h961456941
  by_cases h961828887 : n ≤ 962200916
  · exact covered_961828887 (by omega) h961828887
  exact covered_962200917 (by omega) hhi
