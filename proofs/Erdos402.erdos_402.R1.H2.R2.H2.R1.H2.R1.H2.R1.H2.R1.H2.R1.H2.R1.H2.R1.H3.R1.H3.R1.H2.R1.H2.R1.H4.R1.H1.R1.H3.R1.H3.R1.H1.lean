import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

/-!
# Prime windows from 256,137,495 through 262,580,777
-/

-- Credit: @MasonEAX1337

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_256137495 {n : ℕ} (hlo : 256137495 ≤ n) (hhi : n ≤ 256329419) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 256329419 [0, 14, 18, 4, 26, 6, 60, 64, 0, 6, 0, 12, 18, 8, 30, 38, 8, 2, 8, 2, 8, 14, 12, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_256329420 {n : ℕ} (hlo : 256329420 ≤ n) (hhi : n ≤ 256521422) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 256521422 [6, 16, 2, 22, 34, 22, 32, 6, 24, 22, 2, 34, 2, 0, 0, 8, 8, 16, 6, 2, 46, 2, 2, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_256521423 {n : ℕ} (hlo : 256521423 ≤ n) (hhi : n ≤ 256713535) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 256713535 [22, 0, 2, 4, 6, 10, 22, 12, 18, 6, 24, 0, 20, 12, 0, 10, 2, 6, 38, 20, 26, 4, 4, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_256713536 {n : ℕ} (hlo : 256713536 ≤ n) (hhi : n ≤ 256905703) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 256905703 [50, 48, 2, 12, 8, 10, 30, 0, 20, 12, 12, 0, 12, 10, 10, 6, 2, 8, 10, 6, 8, 8, 0, 22] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_256905704 {n : ℕ} (hlo : 256905704 ≤ n) (hhi : n ≤ 257097781) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 257097781 [8, 22, 70, 10, 18, 28, 36, 36, 24, 106, 26, 22, 26, 10, 28, 0, 2, 20, 28, 30, 22, 2, 20, 36] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_257097782 {n : ℕ} (hlo : 257097782 ≤ n) (hhi : n ≤ 257290054) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 257290054 [10, 28, 10, 4, 44, 16, 6, 14, 18, 4, 18, 12, 36, 6, 8, 14, 22, 0, 26, 8, 22, 0, 34, 24] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_257290055 {n : ℕ} (hlo : 257290055 ≤ n) (hhi : n ≤ 257482408) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 257482408 [2, 10, 22, 0, 16, 16, 46, 24, 24, 2, 6, 22, 8, 16, 40, 2, 20, 0, 8, 4, 6, 58, 4, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_257482409 {n : ℕ} (hlo : 257482409 ≤ n) (hhi : n ≤ 257674795) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 257674795 [74, 48, 2, 16, 0, 34, 54, 6, 0, 6, 0, 0, 6, 30, 24, 2, 8, 2, 34, 12, 40, 2, 16, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_257674796 {n : ℕ} (hlo : 257674796 ≤ n) (hhi : n ≤ 257867249) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 257867249 [38, 18, 20, 0, 4, 2, 12, 12, 62, 18, 24, 10, 12, 0, 0, 8, 2, 38, 16, 26, 8, 0, 100, 20] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_257867250 {n : ℕ} (hlo : 257867250 ≤ n) (hhi : n ≤ 258059797) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 258059797 [22, 24, 26, 66, 14, 0, 4, 12, 16, 2, 4, 42, 2, 6, 58, 8, 28, 0, 4, 18, 2, 46, 0, 0] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_258059798 {n : ℕ} (hlo : 258059798 ≤ n) (hhi : n ≤ 258252430) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 258252430 [8, 16, 10, 12, 14, 4, 34, 30, 2, 6, 28, 14, 24, 34, 0, 46, 2, 20, 12, 16, 24, 2, 10, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_258252431 {n : ℕ} (hlo : 258252431 ≤ n) (hhi : n ≤ 258445169) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 258445169 [8, 34, 0, 22, 8, 30, 4, 10, 8, 18, 16, 14, 28, 2, 10, 28, 0, 16, 0, 10, 6, 26, 8, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_258445170 {n : ℕ} (hlo : 258445170 ≤ n) (hhi : n ≤ 258637888) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 258637888 [40, 4, 22, 18, 4, 8, 4, 50, 6, 28, 12, 14, 6, 0, 30, 26, 26, 128, 12, 22, 0, 14, 16, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_258637889 {n : ℕ} (hlo : 258637889 ≤ n) (hhi : n ≤ 258830708) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 258830708 [8, 6, 20, 16, 10, 6, 16, 4, 8, 6, 22, 2, 24, 16, 2, 48, 38, 2, 38, 26, 10, 6, 68, 34] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_258830709 {n : ℕ} (hlo : 258830709 ≤ n) (hhi : n ≤ 259023602) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 259023602 [6, 2, 12, 8, 76, 4, 22, 20, 10, 0, 8, 18, 22, 2, 40, 10, 2, 56, 2, 0, 14, 38, 46, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_259023603 {n : ℕ} (hlo : 259023603 ≤ n) (hhi : n ≤ 259216559) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 259216559 [24, 14, 16, 12, 16, 34, 16, 4, 0, 80, 4, 8, 0, 0, 10, 4, 20, 2, 60, 2, 22, 14, 14, 74] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_259216560 {n : ℕ} (hlo : 259216560 ≤ n) (hhi : n ≤ 259409587) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 259409587 [10, 12, 20, 22, 4, 0, 4, 46, 18, 38, 0, 60, 22, 36, 8, 6, 8, 20, 26, 4, 2, 68, 8, 10] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_259409588 {n : ℕ} (hlo : 259409588 ≤ n) (hhi : n ≤ 259602715) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 259602715 [8, 4, 30, 44, 4, 28, 34, 12, 18, 12, 0, 12, 8, 22, 36, 4, 0, 10, 6, 4, 68, 0, 16, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_259602716 {n : ℕ} (hlo : 259602716 ≤ n) (hhi : n ≤ 259795936) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 259795936 [2, 42, 62, 34, 16, 6, 22, 0, 22, 54, 6, 2, 0, 6, 12, 14, 6, 2, 16, 0, 10, 12, 2, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_259795937 {n : ℕ} (hlo : 259795937 ≤ n) (hhi : n ≤ 259989208) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 259989208 [16, 8, 0, 52, 16, 28, 2, 42, 6, 8, 6, 10, 0, 60, 8, 8, 6, 16, 6, 20, 4, 2, 54, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_259989209 {n : ℕ} (hlo : 259989209 ≤ n) (hhi : n ≤ 260182514) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 260182514 [4, 40, 28, 2, 18, 28, 2, 12, 24, 32, 46, 30, 6, 18, 8, 50, 2, 0, 46, 14, 48, 2, 10, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_260182515 {n : ℕ} (hlo : 260182515 ≤ n) (hhi : n ≤ 260375917) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 260375917 [18, 14, 22, 18, 22, 4, 10, 40, 14, 0, 6, 6, 18, 24, 30, 36, 2, 4, 2, 30, 20, 32, 22, 28] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_260375918 {n : ℕ} (hlo : 260375918 ≤ n) (hhi : n ≤ 260569321) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 260569321 [22, 70, 16, 20, 42, 14, 10, 0, 8, 30, 10, 44, 48, 10, 6, 44, 26, 2, 80, 2, 22, 2, 30, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_260569322 {n : ℕ} (hlo : 260569322 ≤ n) (hhi : n ≤ 260762800) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 260762800 [16, 8, 16, 36, 40, 26, 6, 6, 12, 18, 48, 16, 14, 4, 42, 4, 60, 8, 38, 50, 32, 40, 0, 18] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_260762801 {n : ℕ} (hlo : 260762801 ≤ n) (hhi : n ≤ 260956451) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 260956451 [10, 34, 34, 2, 40, 12, 20, 2, 52, 20, 10, 2, 6, 12, 12, 2, 6, 4, 6, 8, 4, 6, 46, 8] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_260956452 {n : ℕ} (hlo : 260956452 ≤ n) (hhi : n ≤ 261150149) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 261150149 [52, 10, 0, 10, 8, 30, 8, 0, 14, 0, 48, 72, 4, 2, 24, 0, 10, 0, 2, 40, 32, 18, 20, 4] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_261150150 {n : ℕ} (hlo : 261150150 ≤ n) (hhi : n ≤ 261343909) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 261343909 [6, 44, 24, 20, 46, 18, 2, 12, 18, 50, 4, 6, 2, 6, 16, 2, 28, 0, 16, 26, 50, 0, 16, 16] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_261343910 {n : ℕ} (hlo : 261343910 ≤ n) (hhi : n ≤ 261537772) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 261537772 [28, 40, 26, 42, 2, 10, 0, 6, 24, 28, 12, 2, 28, 12, 14, 8, 6, 16, 2, 2, 14, 18, 20, 6] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_261537773 {n : ℕ} (hlo : 261537773 ≤ n) (hhi : n ≤ 261731735) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 261731735 [8, 0, 4, 74, 16, 16, 12, 16, 2, 0, 12, 28, 0, 30, 20, 0, 14, 20, 8, 4, 12, 10, 2, 2] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_261731736 {n : ℕ} (hlo : 261731736 ≤ n) (hhi : n ≤ 261925616) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 261925616 [22, 12, 4, 92, 18, 16, 4, 48, 10, 20, 4, 12, 12, 20, 24, 50, 30, 22, 6, 38, 28, 2, 78, 46] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_261925617 {n : ℕ} (hlo : 261925617 ≤ n) (hhi : n ≤ 262119686) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 262119686 [0, 16, 22, 2, 10, 10, 0, 0, 28, 6, 8, 34, 12, 24, 12, 10, 30, 20, 20, 32, 34, 2, 0, 52] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_262119687 {n : ℕ} (hlo : 262119687 ≤ n) (hhi : n ≤ 262313717) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 262313717 [24, 92, 18, 14, 46, 40, 34, 30, 6, 36, 24, 8, 40, 12, 2, 20, 26, 24, 14, 20, 32, 20, 10, 14] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_262313718 {n : ℕ} (hlo : 262313718 ≤ n) (hhi : n ≤ 262507963) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 262507963 [18, 14, 10, 46, 18, 10, 28, 18, 10, 18, 2, 4, 6, 12, 0, 2, 2, 8, 16, 2, 8, 38, 18, 12] (by decide +kernel) hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered_262507964 {n : ℕ} (hlo : 262507964 ≤ n) (hhi : n ≤ 262580777) :
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1 :=
  walk_sound 262580777 [34, 56, 24, 38, 4, 18, 10, 12, 18] (by decide +kernel) hlo hhi

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro n hlo hhi
  by_cases h256137495 : n ≤ 256329419
  · exact covered_256137495 (by omega) h256137495
  by_cases h256329420 : n ≤ 256521422
  · exact covered_256329420 (by omega) h256329420
  by_cases h256521423 : n ≤ 256713535
  · exact covered_256521423 (by omega) h256521423
  by_cases h256713536 : n ≤ 256905703
  · exact covered_256713536 (by omega) h256713536
  by_cases h256905704 : n ≤ 257097781
  · exact covered_256905704 (by omega) h256905704
  by_cases h257097782 : n ≤ 257290054
  · exact covered_257097782 (by omega) h257097782
  by_cases h257290055 : n ≤ 257482408
  · exact covered_257290055 (by omega) h257290055
  by_cases h257482409 : n ≤ 257674795
  · exact covered_257482409 (by omega) h257482409
  by_cases h257674796 : n ≤ 257867249
  · exact covered_257674796 (by omega) h257674796
  by_cases h257867250 : n ≤ 258059797
  · exact covered_257867250 (by omega) h257867250
  by_cases h258059798 : n ≤ 258252430
  · exact covered_258059798 (by omega) h258059798
  by_cases h258252431 : n ≤ 258445169
  · exact covered_258252431 (by omega) h258252431
  by_cases h258445170 : n ≤ 258637888
  · exact covered_258445170 (by omega) h258445170
  by_cases h258637889 : n ≤ 258830708
  · exact covered_258637889 (by omega) h258637889
  by_cases h258830709 : n ≤ 259023602
  · exact covered_258830709 (by omega) h258830709
  by_cases h259023603 : n ≤ 259216559
  · exact covered_259023603 (by omega) h259023603
  by_cases h259216560 : n ≤ 259409587
  · exact covered_259216560 (by omega) h259216560
  by_cases h259409588 : n ≤ 259602715
  · exact covered_259409588 (by omega) h259409588
  by_cases h259602716 : n ≤ 259795936
  · exact covered_259602716 (by omega) h259602716
  by_cases h259795937 : n ≤ 259989208
  · exact covered_259795937 (by omega) h259795937
  by_cases h259989209 : n ≤ 260182514
  · exact covered_259989209 (by omega) h259989209
  by_cases h260182515 : n ≤ 260375917
  · exact covered_260182515 (by omega) h260182515
  by_cases h260375918 : n ≤ 260569321
  · exact covered_260375918 (by omega) h260375918
  by_cases h260569322 : n ≤ 260762800
  · exact covered_260569322 (by omega) h260569322
  by_cases h260762801 : n ≤ 260956451
  · exact covered_260762801 (by omega) h260762801
  by_cases h260956452 : n ≤ 261150149
  · exact covered_260956452 (by omega) h260956452
  by_cases h261150150 : n ≤ 261343909
  · exact covered_261150150 (by omega) h261150150
  by_cases h261343910 : n ≤ 261537772
  · exact covered_261343910 (by omega) h261343910
  by_cases h261537773 : n ≤ 261731735
  · exact covered_261537773 (by omega) h261537773
  by_cases h261731736 : n ≤ 261925616
  · exact covered_261731736 (by omega) h261731736
  by_cases h261925617 : n ≤ 262119686
  · exact covered_261925617 (by omega) h261925617
  by_cases h262119687 : n ≤ 262313717
  · exact covered_262119687 (by omega) h262119687
  by_cases h262313718 : n ≤ 262507963
  · exact covered_262313718 (by omega) h262313718
  exact covered_262507964 (by omega) hhi
