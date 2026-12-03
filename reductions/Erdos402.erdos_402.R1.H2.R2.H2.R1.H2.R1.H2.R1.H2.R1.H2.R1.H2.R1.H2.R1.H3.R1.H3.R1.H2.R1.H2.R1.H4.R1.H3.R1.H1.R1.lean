import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-!
# Combine the checked consecutive prime-window blocks
-/

-- Credit: @MasonEAX1337

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 596017933 ≤ n → n ≤ 625705137 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H2 : Prop :=
  ∀ n : ℕ, 625705138 ≤ n → n ≤ 656126718 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H3 : Prop :=
  ∀ n : ℕ, 656126719 ≤ n → n ≤ 687257439 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H4 : Prop :=
  ∀ n : ℕ, 687257440 ≤ n → n ≤ 719123717 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases h625705137 : n ≤ 625705137
  · exact h1 n (by omega) h625705137
  by_cases h656126718 : n ≤ 656126718
  · exact h2 n (by omega) h656126718
  by_cases h687257439 : n ≤ 687257439
  · exact h3 n (by omega) h687257439
  exact h4 n (by omega) hhi

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
