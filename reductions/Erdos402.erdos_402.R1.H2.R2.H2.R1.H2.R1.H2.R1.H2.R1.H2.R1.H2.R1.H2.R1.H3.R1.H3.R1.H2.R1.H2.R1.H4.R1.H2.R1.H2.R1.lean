import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1

/-!
# Combine the checked consecutive prime-window blocks
-/

-- Credit: @MasonEAX1337

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 384470405 ≤ n → n ≤ 408381109 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H2 : Prop :=
  ∀ n : ℕ, 408381110 ≤ n → n ≤ 433024078 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H3 : Prop :=
  ∀ n : ℕ, 433024079 ≤ n → n ≤ 458379280 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H4 : Prop :=
  ∀ n : ℕ, 458379281 ≤ n → n ≤ 484467034 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases h408381109 : n ≤ 408381109
  · exact h1 n (by omega) h408381109
  by_cases h433024078 : n ≤ 433024078
  · exact h2 n (by omega) h433024078
  by_cases h458379280 : n ≤ 458379280
  · exact h3 n (by omega) h458379280
  exact h4 n (by omega) hhi

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
