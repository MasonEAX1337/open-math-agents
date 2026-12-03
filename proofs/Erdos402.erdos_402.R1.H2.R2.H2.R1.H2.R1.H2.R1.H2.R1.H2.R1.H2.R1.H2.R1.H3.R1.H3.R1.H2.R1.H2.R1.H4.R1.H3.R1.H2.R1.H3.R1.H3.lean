import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1

/-!
# Prime windows from 807,599,109 through 819,028,536
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_807599109 {n : ℕ} (hlo : 807599109 ≤ n) (hhi : n ≤ 807939953) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 807939953 [0, 8, 6, 16, 16, 14, 18, 54, 0, 6, 6, 26, 4, 18, 32, 4, 66, 4, 66, 10, 0, 28, 2, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_807939954 {n : ℕ} (hlo : 807939954 ≤ n) (hhi : n ≤ 808280912) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 808280912 [6, 16, 10, 2, 24, 32, 26, 0, 28, 12, 2, 0, 4, 6, 62, 2, 40, 8, 8, 20, 30, 32, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_808280913 {n : ℕ} (hlo : 808280913 ≤ n) (hhi : n ≤ 808621883) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 808621883 [28, 0, 10, 20, 42, 14, 36, 20, 10, 2, 4, 6, 32, 30, 2, 24, 16, 18, 76, 26, 0, 46, 8, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_808621884 {n : ℕ} (hlo : 808621884 ≤ n) (hhi : n ≤ 808963006) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 808963006 [10, 24, 26, 30, 10, 14, 14, 6, 12, 0, 12, 0, 28, 54, 8, 14, 22, 14, 2, 0, 14, 8, 4, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_808963007 {n : ℕ} (hlo : 808963007 ≤ n) (hhi : n ≤ 809304175) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 809304175 [26, 4, 40, 16, 6, 20, 6, 6, 0, 0, 50, 6, 46, 12, 4, 14, 0, 26, 10, 14, 14, 18, 18, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_809304176 {n : ℕ} (hlo : 809304176 ≤ n) (hhi : n ≤ 809645393) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 809645393 [20, 18, 16, 14, 42, 34, 28, 6, 42, 36, 14, 24, 0, 12, 8, 0, 32, 16, 44, 2, 0, 20, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_809645394 {n : ℕ} (hlo : 809645394 ≤ n) (hhi : n ≤ 809986715) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 809986715 [0, 4, 2, 52, 10, 18, 0, 34, 20, 10, 6, 20, 10, 24, 2, 22, 14, 32, 38, 6, 14, 26, 0, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_809986716 {n : ℕ} (hlo : 809986716 ≤ n) (hhi : n ≤ 810328078) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 810328078 [12, 2, 0, 32, 10, 4, 6, 12, 6, 2, 4, 6, 0, 86, 20, 0, 16, 32, 20, 30, 26, 82, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_810328079 {n : ℕ} (hlo : 810328079 ≤ n) (hhi : n ≤ 810669518) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 810669518 [40, 22, 4, 4, 22, 8, 26, 4, 0, 30, 0, 18, 20, 10, 14, 28, 2, 0, 62, 4, 42, 22, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_810669519 {n : ℕ} (hlo : 810669519 ≤ n) (hhi : n ≤ 811011068) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 811011068 [4, 48, 16, 22, 4, 16, 24, 18, 10, 36, 0, 6, 12, 18, 22, 2, 12, 16, 6, 8, 4, 2, 14, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_811011069 {n : ℕ} (hlo : 811011069 ≤ n) (hhi : n ≤ 811352674) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 811352674 [6, 2, 6, 2, 0, 4, 60, 22, 20, 34, 2, 12, 30, 22, 8, 34, 2, 12, 26, 14, 16, 8, 20, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_811352675 {n : ℕ} (hlo : 811352675 ≤ n) (hhi : n ≤ 811694260) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 811694260 [8, 6, 14, 30, 8, 30, 10, 20, 48, 36, 10, 0, 36, 30, 56, 10, 30, 2, 28, 12, 26, 46, 44, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_811694261 {n : ℕ} (hlo : 811694261 ≤ n) (hhi : n ≤ 812035982) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 812035982 [10, 4, 2, 18, 4, 2, 40, 8, 24, 4, 12, 18, 2, 76, 60, 16, 18, 28, 2, 24, 2, 2, 34, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_812035983 {n : ℕ} (hlo : 812035983 ≤ n) (hhi : n ≤ 812377780) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 812377780 [24, 2, 46, 16, 0, 8, 0, 10, 54, 24, 6, 24, 2, 58, 12, 8, 14, 2, 2, 50, 16, 6, 14, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_812377781 {n : ℕ} (hlo : 812377781 ≤ n) (hhi : n ≤ 812719600) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 812719600 [34, 14, 12, 14, 6, 28, 8, 26, 16, 26, 48, 0, 22, 50, 10, 28, 0, 28, 12, 22, 18, 8, 64, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_812719601 {n : ℕ} (hlo : 812719601 ≤ n) (hhi : n ≤ 813061501) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 813061501 [4, 20, 60, 4, 10, 92, 88, 2, 12, 4, 0, 6, 20, 6, 28, 4, 12, 34, 0, 8, 10, 54, 14, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_813061502 {n : ℕ} (hlo : 813061502 ≤ n) (hhi : n ≤ 813403556) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 813403556 [16, 16, 16, 2, 10, 6, 62, 2, 12, 24, 16, 0, 8, 34, 2, 8, 0, 8, 2, 16, 6, 44, 4, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_813403557 {n : ℕ} (hlo : 813403557 ≤ n) (hhi : n ≤ 813745609) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 813745609 [40, 46, 10, 40, 6, 8, 112, 18, 20, 0, 10, 2, 30, 0, 28, 14, 4, 6, 4, 26, 36, 20, 2, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_813745610 {n : ℕ} (hlo : 813745610 ≤ n) (hhi : n ≤ 814087765) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 814087765 [8, 42, 14, 10, 60, 8, 12, 0, 16, 54, 2, 4, 6, 8, 34, 32, 10, 2, 12, 46, 0, 8, 26, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_814087766 {n : ℕ} (hlo : 814087766 ≤ n) (hhi : n ≤ 814429949) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 814429949 [28, 14, 78, 26, 22, 42, 16, 16, 14, 0, 4, 36, 8, 36, 12, 48, 8, 26, 2, 8, 4, 0, 8, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_814429950 {n : ℕ} (hlo : 814429950 ≤ n) (hhi : n ≤ 814772258) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 814772258 [0, 16, 62, 0, 20, 12, 16, 22, 24, 12, 2, 22, 30, 6, 0, 4, 2, 20, 8, 6, 38, 10, 8, 62] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_814772259 {n : ℕ} (hlo : 814772259 ≤ n) (hhi : n ≤ 815114587) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 815114587 [10, 12, 10, 40, 2, 22, 18, 0, 16, 54, 24, 12, 30, 20, 10, 8, 16, 6, 38, 62, 4, 12, 64, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_815114588 {n : ℕ} (hlo : 815114588 ≤ n) (hhi : n ≤ 815457020) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 815457020 [26, 0, 20, 42, 52, 14, 52, 32, 16, 8, 4, 2, 0, 6, 6, 12, 2, 2, 4, 32, 14, 8, 66, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_815457021 {n : ℕ} (hlo : 815457021 ≤ n) (hhi : n ≤ 815799566) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 815799566 [0, 8, 70, 4, 18, 4, 64, 4, 8, 0, 10, 6, 2, 0, 28, 16, 0, 10, 24, 4, 24, 38, 4, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_815799567 {n : ℕ} (hlo : 815799567 ≤ n) (hhi : n ≤ 816142154) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 816142154 [6, 2, 12, 28, 32, 0, 4, 10, 2, 78, 6, 4, 36, 6, 12, 14, 22, 6, 8, 10, 24, 38, 40, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_816142155 {n : ℕ} (hlo : 816142155 ≤ n) (hhi : n ≤ 816484798) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 816484798 [76, 24, 8, 10, 12, 32, 4, 38, 12, 12, 22, 0, 42, 24, 8, 2, 0, 34, 12, 2, 26, 46, 0, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_816484799 {n : ℕ} (hlo : 816484799 ≤ n) (hhi : n ≤ 816827570) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 816827570 [4, 2, 16, 36, 32, 0, 2, 2, 64, 32, 4, 12, 42, 8, 0, 24, 10, 0, 38, 2, 4, 2, 0, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_816827571 {n : ℕ} (hlo : 816827571 ≤ n) (hhi : n ≤ 817170379) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 817170379 [12, 20, 30, 26, 12, 4, 8, 42, 8, 0, 6, 12, 6, 28, 14, 20, 56, 36, 22, 6, 16, 6, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_817170380 {n : ℕ} (hlo : 817170380 ≤ n) (hhi : n ≤ 817513282) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 817513282 [8, 0, 20, 4, 16, 18, 8, 2, 24, 4, 2, 40, 32, 10, 6, 4, 0, 16, 54, 58, 2, 2, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_817513283 {n : ℕ} (hlo : 817513283 ≤ n) (hhi : n ≤ 817856255) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 817856255 [22, 20, 4, 24, 20, 18, 22, 18, 16, 6, 6, 0, 6, 2, 0, 12, 4, 0, 16, 48, 14, 34, 0, 58] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_817856256 {n : ℕ} (hlo : 817856256 ≤ n) (hhi : n ≤ 818199262) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 818199262 [18, 4, 16, 2, 12, 58, 2, 2, 18, 24, 22, 32, 30, 18, 28, 14, 2, 8, 22, 32, 24, 38, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_818199263 {n : ℕ} (hlo : 818199263 ≤ n) (hhi : n ≤ 818542420) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 818542420 [4, 8, 28, 46, 0, 26, 0, 0, 6, 16, 0, 6, 8, 28, 2, 8, 0, 26, 22, 12, 22, 0, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_818542421 {n : ℕ} (hlo : 818542421 ≤ n) (hhi : n ≤ 818885585) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 818885585 [4, 22, 10, 20, 6, 10, 14, 60, 48, 8, 16, 32, 16, 6, 20, 0, 22, 12, 20, 26, 38, 4, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_818885586 {n : ℕ} (hlo : 818885586 ≤ n) (hhi : n ≤ 819028536) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 819028536 [72, 20, 12, 20, 42, 22, 68, 14, 6, 10] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro n hlo hhi
  by_cases h807599109 : n ≤ 807939953
  · exact covered_807599109 (by omega) h807599109
  by_cases h807939954 : n ≤ 808280912
  · exact covered_807939954 (by omega) h807939954
  by_cases h808280913 : n ≤ 808621883
  · exact covered_808280913 (by omega) h808280913
  by_cases h808621884 : n ≤ 808963006
  · exact covered_808621884 (by omega) h808621884
  by_cases h808963007 : n ≤ 809304175
  · exact covered_808963007 (by omega) h808963007
  by_cases h809304176 : n ≤ 809645393
  · exact covered_809304176 (by omega) h809304176
  by_cases h809645394 : n ≤ 809986715
  · exact covered_809645394 (by omega) h809645394
  by_cases h809986716 : n ≤ 810328078
  · exact covered_809986716 (by omega) h809986716
  by_cases h810328079 : n ≤ 810669518
  · exact covered_810328079 (by omega) h810328079
  by_cases h810669519 : n ≤ 811011068
  · exact covered_810669519 (by omega) h810669519
  by_cases h811011069 : n ≤ 811352674
  · exact covered_811011069 (by omega) h811011069
  by_cases h811352675 : n ≤ 811694260
  · exact covered_811352675 (by omega) h811352675
  by_cases h811694261 : n ≤ 812035982
  · exact covered_811694261 (by omega) h811694261
  by_cases h812035983 : n ≤ 812377780
  · exact covered_812035983 (by omega) h812035983
  by_cases h812377781 : n ≤ 812719600
  · exact covered_812377781 (by omega) h812377781
  by_cases h812719601 : n ≤ 813061501
  · exact covered_812719601 (by omega) h812719601
  by_cases h813061502 : n ≤ 813403556
  · exact covered_813061502 (by omega) h813061502
  by_cases h813403557 : n ≤ 813745609
  · exact covered_813403557 (by omega) h813403557
  by_cases h813745610 : n ≤ 814087765
  · exact covered_813745610 (by omega) h813745610
  by_cases h814087766 : n ≤ 814429949
  · exact covered_814087766 (by omega) h814087766
  by_cases h814429950 : n ≤ 814772258
  · exact covered_814429950 (by omega) h814429950
  by_cases h814772259 : n ≤ 815114587
  · exact covered_814772259 (by omega) h814772259
  by_cases h815114588 : n ≤ 815457020
  · exact covered_815114588 (by omega) h815114588
  by_cases h815457021 : n ≤ 815799566
  · exact covered_815457021 (by omega) h815457021
  by_cases h815799567 : n ≤ 816142154
  · exact covered_815799567 (by omega) h815799567
  by_cases h816142155 : n ≤ 816484798
  · exact covered_816142155 (by omega) h816142155
  by_cases h816484799 : n ≤ 816827570
  · exact covered_816484799 (by omega) h816484799
  by_cases h816827571 : n ≤ 817170379
  · exact covered_816827571 (by omega) h816827571
  by_cases h817170380 : n ≤ 817513282
  · exact covered_817170380 (by omega) h817170380
  by_cases h817513283 : n ≤ 817856255
  · exact covered_817513283 (by omega) h817513283
  by_cases h817856256 : n ≤ 818199262
  · exact covered_817856256 (by omega) h817856256
  by_cases h818199263 : n ≤ 818542420
  · exact covered_818199263 (by omega) h818199263
  by_cases h818542421 : n ≤ 818885585
  · exact covered_818542421 (by omega) h818542421
  exact covered_818885586 (by omega) hhi
