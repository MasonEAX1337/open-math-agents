import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1

-- Credit: @MasonEAX1337

/-!
# A bound using the full prime support

If every quotient by a pairwise gcd is smaller than the cardinality of the set,
each prime valuation has fewer than `Nat.clog p A.card` possible values.
Separate the cases according to whether that product of bounds reaches the cardinality.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.gcd id = 1 → (∏ p ∈ A.biUnion Nat.primeFactors, Nat.clog p A.card) < A.card →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

def H2 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    (∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      p ≠ q ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r ∧
      (∃ a ∈ A, p ∣ a) ∧ (∃ b ∈ A, q ∣ b) ∧ (∃ c ∈ A, r ∣ c) ∧ (∃ d ∈ A, s ∣ d)) →
    A.card ≤ (∏ p ∈ A.biUnion Nat.primeFactors, Nat.clog p A.card) →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro hsmall hlarge A hzero hne hnorm hsmooth hfour
  by_cases hbox : (∏ p ∈ A.biUnion Nat.primeFactors, Nat.clog p A.card) < A.card
  · exact hsmall A hzero hnorm hbox
  · exact hlarge A hzero hne hnorm hsmooth hfour (le_of_not_gt hbox)

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1
