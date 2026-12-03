import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-!
# Prime windows from 830,523,710 through 842,114,024
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_830523710 {n : ℕ} (hlo : 830523710 ≤ n) (hhi : n ≤ 830869348) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 830869348 [40, 36, 16, 6, 10, 28, 10, 10, 30, 8, 0, 2, 2, 12, 46, 36, 24, 2, 94, 26, 2, 2, 12, 26] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_830869349 {n : ℕ} (hlo : 830869349 ≤ n) (hhi : n ≤ 831215089) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 831215089 [26, 10, 36, 20, 10, 18, 16, 4, 32, 48, 2, 4, 2, 18, 0, 46, 18, 12, 0, 6, 20, 62, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_831215090 {n : ℕ} (hlo : 831215090 ≤ n) (hhi : n ≤ 831560922) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 831560922 [10, 2, 0, 26, 12, 10, 38, 0, 56, 6, 14, 6, 6, 10, 42, 26, 24, 6, 4, 6, 2, 26, 46, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_831560923 {n : ℕ} (hlo : 831560923 ≤ n) (hhi : n ≤ 831906828) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 831906828 [6, 8, 4, 0, 28, 36, 26, 0, 8, 12, 8, 24, 12, 0, 16, 2, 12, 36, 24, 4, 46, 20, 6, 40] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_831906829 {n : ℕ} (hlo : 831906829 ≤ n) (hhi : n ≤ 832252750) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 832252750 [20, 12, 4, 50, 26, 10, 48, 26, 4, 22, 6, 28, 48, 0, 0, 6, 10, 24, 2, 24, 8, 24, 46, 42] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_832252751 {n : ℕ} (hlo : 832252751 ≤ n) (hhi : n ≤ 832598832) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 832598832 [2, 8, 2, 2, 0, 2, 0, 10, 22, 32, 18, 46, 6, 4, 26, 12, 28, 20, 12, 34, 2, 14, 4, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_832598833 {n : ℕ} (hlo : 832598833 ≤ n) (hhi : n ≤ 832944922) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 832944922 [2, 18, 28, 14, 10, 14, 24, 16, 8, 28, 30, 44, 14, 34, 0, 6, 18, 12, 44, 6, 12, 32, 28, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_832944923 {n : ℕ} (hlo : 832944923 ≤ n) (hhi : n ≤ 833291137) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 833291137 [28, 2, 0, 2, 4, 60, 16, 2, 10, 0, 34, 8, 6, 0, 6, 12, 36, 44, 4, 54, 4, 2, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_833291138 {n : ℕ} (hlo : 833291138 ≤ n) (hhi : n ≤ 833637390) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 833637390 [4, 12, 16, 20, 50, 0, 40, 8, 16, 6, 44, 24, 24, 28, 0, 6, 0, 20, 4, 24, 34, 6, 14, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_833637391 {n : ℕ} (hlo : 833637391 ≤ n) (hhi : n ≤ 833983731) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 833983731 [0, 32, 16, 6, 42, 2, 24, 8, 4, 4, 4, 40, 44, 0, 0, 4, 12, 6, 0, 66, 20, 28, 0, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_833983732 {n : ℕ} (hlo : 833983732 ≤ n) (hhi : n ≤ 834330154) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 834330154 [24, 8, 50, 22, 70, 22, 34, 4, 2, 30, 20, 6, 4, 8, 4, 8, 10, 0, 0, 2, 0, 4, 18, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_834330155 {n : ℕ} (hlo : 834330155 ≤ n) (hhi : n ≤ 834676590) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 834676590 [26, 20, 4, 0, 12, 22, 8, 6, 26, 88, 0, 8, 60, 32, 0, 22, 0, 24, 12, 32, 2, 2, 30, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_834676591 {n : ℕ} (hlo : 834676591 ≤ n) (hhi : n ≤ 835023103) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 835023103 [18, 4, 20, 2, 76, 2, 4, 54, 8, 16, 4, 12, 12, 16, 12, 24, 8, 6, 82, 20, 24, 22, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_835023104 {n : ℕ} (hlo : 835023104 ≤ n) (hhi : n ≤ 835369705) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 835369705 [10, 12, 4, 84, 4, 18, 20, 6, 80, 24, 10, 10, 84, 0, 18, 6, 0, 6, 0, 4, 2, 2, 14, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_835369706 {n : ℕ} (hlo : 835369706 ≤ n) (hhi : n ≤ 835716366) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 835716366 [38, 34, 0, 2, 6, 8, 22, 10, 46, 10, 58, 0, 28, 36, 54, 0, 2, 28, 12, 8, 0, 40, 2, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_835716367 {n : ℕ} (hlo : 835716367 ≤ n) (hhi : n ≤ 836063113) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 836063113 [2, 20, 0, 10, 22, 20, 22, 4, 0, 26, 18, 46, 30, 4, 24, 30, 0, 6, 26, 28, 16, 8, 54, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_836063114 {n : ℕ} (hlo : 836063114 ≤ n) (hhi : n ≤ 836409844) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 836409844 [8, 32, 8, 80, 6, 4, 2, 4, 4, 12, 4, 26, 66, 54, 6, 20, 34, 8, 48, 24, 18, 68, 2, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_836409845 {n : ℕ} (hlo : 836409845 ≤ n) (hhi : n ≤ 836756763) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 836756763 [22, 0, 10, 2, 28, 50, 6, 14, 0, 10, 20, 6, 26, 2, 18, 18, 16, 26, 10, 26, 6, 20, 0, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_836756764 {n : ℕ} (hlo : 836756764 ≤ n) (hhi : n ≤ 837103675) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 837103675 [24, 14, 34, 50, 18, 6, 14, 6, 2, 24, 26, 18, 32, 30, 78, 2, 6, 22, 6, 84, 6, 10, 8, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_837103676 {n : ℕ} (hlo : 837103676 ≤ n) (hhi : n ≤ 837450693) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 837450693 [8, 8, 64, 24, 16, 2, 6, 50, 12, 14, 12, 2, 10, 48, 14, 28, 2, 42, 18, 0, 22, 16, 18, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_837450694 {n : ℕ} (hlo : 837450694 ≤ n) (hhi : n ≤ 837797818) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 837797818 [8, 50, 6, 40, 2, 4, 4, 20, 22, 22, 10, 12, 14, 6, 0, 12, 0, 24, 38, 4, 8, 56, 12, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_837797819 {n : ℕ} (hlo : 837797819 ≤ n) (hhi : n ≤ 838145004) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 838145004 [10, 26, 12, 50, 16, 32, 28, 24, 8, 12, 50, 6, 4, 0, 10, 18, 12, 8, 22, 6, 2, 20, 0, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_838145005 {n : ℕ} (hlo : 838145005 ≤ n) (hhi : n ≤ 838492330) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 838492330 [0, 22, 0, 2, 2, 28, 24, 2, 6, 8, 16, 6, 10, 10, 14, 0, 4, 6, 2, 0, 6, 24, 14, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_838492331 {n : ℕ} (hlo : 838492331 ≤ n) (hhi : n ≤ 838839667) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 838839667 [4, 6, 14, 4, 8, 4, 40, 50, 34, 12, 46, 4, 8, 0, 12, 2, 10, 6, 18, 42, 32, 20, 2, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_838839668 {n : ℕ} (hlo : 838839668 ≤ n) (hhi : n ≤ 839187036) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 839187036 [14, 4, 68, 0, 26, 6, 2, 58, 36, 4, 46, 20, 16, 18, 18, 14, 0, 6, 52, 6, 12, 4, 20, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_839187037 {n : ℕ} (hlo : 839187037 ≤ n) (hhi : n ≤ 839534499) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 839534499 [36, 38, 32, 10, 6, 4, 60, 16, 8, 42, 4, 20, 0, 40, 20, 6, 36, 0, 18, 4, 0, 4, 18, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_839534500 {n : ℕ} (hlo : 839534500 ≤ n) (hhi : n ≤ 839882137) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 839882137 [38, 14, 12, 4, 8, 2, 12, 4, 4, 16, 16, 16, 2, 2, 18, 12, 0, 6, 0, 10, 0, 10, 6, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_839882138 {n : ℕ} (hlo : 839882138 ≤ n) (hhi : n ≤ 840229755) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 840229755 [22, 2, 2, 12, 44, 52, 4, 0, 4, 34, 4, 4, 32, 66, 6, 2, 28, 0, 26, 12, 18, 14, 8, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_840229756 {n : ℕ} (hlo : 840229756 ≤ n) (hhi : n ≤ 840577420) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 840577420 [44, 42, 20, 16, 8, 16, 76, 2, 16, 10, 12, 2, 6, 24, 0, 52, 2, 18, 6, 6, 4, 50, 4, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_840577421 {n : ℕ} (hlo : 840577421 ≤ n) (hhi : n ≤ 840925228) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 840925228 [22, 2, 2, 0, 10, 4, 38, 4, 0, 4, 34, 10, 16, 10, 14, 6, 24, 18, 12, 0, 6, 66, 8, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_840925229 {n : ℕ} (hlo : 840925229 ≤ n) (hhi : n ≤ 841273089) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 841273089 [16, 24, 16, 0, 20, 6, 8, 6, 20, 28, 16, 0, 14, 14, 0, 6, 16, 2, 18, 4, 14, 80, 20, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_841273090 {n : ℕ} (hlo : 841273090 ≤ n) (hhi : n ≤ 841621050) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 841621050 [18, 4, 2, 2, 6, 6, 22, 4, 2, 28, 18, 10, 8, 0, 14, 12, 22, 8, 4, 66, 8, 2, 24, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_841621051 {n : ℕ} (hlo : 841621051 ≤ n) (hhi : n ≤ 841969065) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 841969065 [12, 32, 4, 32, 26, 20, 12, 16, 20, 6, 10, 4, 4, 6, 16, 0, 12, 2, 0, 12, 4, 4, 62, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_841969066 {n : ℕ} (hlo : 841969066 ≤ n) (hhi : n ≤ 842114024) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 842114024 [2, 14, 44, 12, 20, 18, 50, 76, 30, 8] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro n hlo hhi
  by_cases h830523710 : n ≤ 830869348
  · exact covered_830523710 (by omega) h830523710
  by_cases h830869349 : n ≤ 831215089
  · exact covered_830869349 (by omega) h830869349
  by_cases h831215090 : n ≤ 831560922
  · exact covered_831215090 (by omega) h831215090
  by_cases h831560923 : n ≤ 831906828
  · exact covered_831560923 (by omega) h831560923
  by_cases h831906829 : n ≤ 832252750
  · exact covered_831906829 (by omega) h831906829
  by_cases h832252751 : n ≤ 832598832
  · exact covered_832252751 (by omega) h832252751
  by_cases h832598833 : n ≤ 832944922
  · exact covered_832598833 (by omega) h832598833
  by_cases h832944923 : n ≤ 833291137
  · exact covered_832944923 (by omega) h832944923
  by_cases h833291138 : n ≤ 833637390
  · exact covered_833291138 (by omega) h833291138
  by_cases h833637391 : n ≤ 833983731
  · exact covered_833637391 (by omega) h833637391
  by_cases h833983732 : n ≤ 834330154
  · exact covered_833983732 (by omega) h833983732
  by_cases h834330155 : n ≤ 834676590
  · exact covered_834330155 (by omega) h834330155
  by_cases h834676591 : n ≤ 835023103
  · exact covered_834676591 (by omega) h834676591
  by_cases h835023104 : n ≤ 835369705
  · exact covered_835023104 (by omega) h835023104
  by_cases h835369706 : n ≤ 835716366
  · exact covered_835369706 (by omega) h835369706
  by_cases h835716367 : n ≤ 836063113
  · exact covered_835716367 (by omega) h835716367
  by_cases h836063114 : n ≤ 836409844
  · exact covered_836063114 (by omega) h836063114
  by_cases h836409845 : n ≤ 836756763
  · exact covered_836409845 (by omega) h836409845
  by_cases h836756764 : n ≤ 837103675
  · exact covered_836756764 (by omega) h836756764
  by_cases h837103676 : n ≤ 837450693
  · exact covered_837103676 (by omega) h837103676
  by_cases h837450694 : n ≤ 837797818
  · exact covered_837450694 (by omega) h837450694
  by_cases h837797819 : n ≤ 838145004
  · exact covered_837797819 (by omega) h837797819
  by_cases h838145005 : n ≤ 838492330
  · exact covered_838145005 (by omega) h838145005
  by_cases h838492331 : n ≤ 838839667
  · exact covered_838492331 (by omega) h838492331
  by_cases h838839668 : n ≤ 839187036
  · exact covered_838839668 (by omega) h838839668
  by_cases h839187037 : n ≤ 839534499
  · exact covered_839187037 (by omega) h839187037
  by_cases h839534500 : n ≤ 839882137
  · exact covered_839534500 (by omega) h839534500
  by_cases h839882138 : n ≤ 840229755
  · exact covered_839882138 (by omega) h839882138
  by_cases h840229756 : n ≤ 840577420
  · exact covered_840229756 (by omega) h840229756
  by_cases h840577421 : n ≤ 840925228
  · exact covered_840577421 (by omega) h840577421
  by_cases h840925229 : n ≤ 841273089
  · exact covered_840925229 (by omega) h840925229
  by_cases h841273090 : n ≤ 841621050
  · exact covered_841273090 (by omega) h841273090
  by_cases h841621051 : n ≤ 841969065
  · exact covered_841621051 (by omega) h841621051
  exact covered_841969066 (by omega) hhi
