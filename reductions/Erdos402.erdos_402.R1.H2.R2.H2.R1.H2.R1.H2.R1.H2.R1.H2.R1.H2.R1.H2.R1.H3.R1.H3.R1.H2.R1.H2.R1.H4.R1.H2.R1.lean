import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-!
# Combine the checked consecutive prime-window blocks
-/

-- Credit: @MasonEAX1337

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 296026830 ≤ n → n ≤ 384470404 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H2 : Prop :=
  ∀ n : ℕ, 384470405 ≤ n → n ≤ 484467034 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H3 : Prop :=
  ∀ n : ℕ, 484467035 ≤ n → n ≤ 596017932 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 n hlo hhi
  by_cases h384470404 : n ≤ 384470404
  · exact h1 n (by omega) h384470404
  by_cases h484467034 : n ≤ 484467034
  · exact h2 n (by omega) h484467034
  exact h3 n (by omega) hhi

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
