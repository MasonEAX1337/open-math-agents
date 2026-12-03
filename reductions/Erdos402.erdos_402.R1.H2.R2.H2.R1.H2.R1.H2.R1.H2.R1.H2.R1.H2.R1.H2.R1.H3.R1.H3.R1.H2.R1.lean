import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Data.Nat.Prime.Basic

-- Credit: @MasonEAX1337

/-!
# A larger finite range for the smooth Graham bound

The close-prime criterion covers every cardinality from one million
through 10,000,000. The remaining subproblem starts above this range.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000001 ≤ n → n ≤ 10000000 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H2 : Prop :=
  ∀ (A : Finset ℕ), 10000000 < A.card → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    (∃ p q r s t : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧
      p ≠ q ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r ∧
      t ≠ p ∧ t ≠ q ∧ t ≠ r ∧ t ≠ s ∧
      (∃ a ∈ A, p ∣ a) ∧ (∃ b ∈ A, q ∣ b) ∧ (∃ c ∈ A, r ∣ c) ∧
      (∃ d ∈ A, s ∣ d) ∧ (∃ e ∈ A, t ∣ e)) →
    A.card ≤ (∏ p ∈ A.biUnion Nat.primeFactors, Nat.clog p A.card) →
    (∀ m : ℕ, 0 < m → A.card ≤ m + 1 → (A.filter (m.Coprime ·)).card ≤ m.totient) →
    (∃ a ∈ A, 2 ∣ a) →
    (∀ p : ℕ, p.Prime → A.card ≤ p → p < 2 * A.card →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x < A.card ∧ y < A.card ∧ x + y = p ∧
        (∀ q : ℕ, q.Prime → (q ∣ x ∨ q ∣ y) → 2 * q < A.card)) →
    (∀ p : ℕ, p.Prime → A.card ≤ p → p < 2 * A.card →
      A.card - p / 2 ≤ ((A ×ˢ A).filter (fun z =>
      z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)).card ∧
      (∃ x y d e : ℕ, 0 < x ∧ x < y ∧ y < A.card ∧ x + y = p ∧
      0 < d ∧ 0 < e ∧ d ≠ e ∧ d * x ∈ A ∧ d * y ∈ A ∧ e * x ∈ A ∧ e * y ∈ A)) →
    ¬(2 * A.card - 1).Prime →
    ¬(2 * A.card - 3).Prime →
    (12 ≤ A.card → ¬(2 * A.card - 5).Prime) →
    (∀ p k : ℕ, p.Prime → A.card ≤ p → p < 2 * A.card →
      2 ≤ k → k * (k - 1) ≤ A.card → 2 * A.card ≤ p + k + 1 → False) →
    (∀ p : ℕ, p.Prime → A.card ≤ p → p < 2*A.card →
      A.card^2 < 2*(p/2+1)^2 → (2*A.card-p-1)^2 ≤ 2*(p+1-A.card) →
      (∃ k : ℕ, p+1-A.card ≤ k*(k+1) ∧ k*(k+1) < A.card) ∧
      (∀ y ∈ Finset.Icc (p/2+1) (A.card-1),
        ((A.image (fun z => z/y)).filter (fun d => d*(p-y) ∈ A ∧ d*y ∈ A)).card ≤ 2) ∧
      (∀ q ∈ Finset.Icc (p+1-A.card) (A.card-1), A.card ≤ 2*q → ¬q.Prime)) →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro hcert htail A hbig hzero hne hnorm hsmooth hfactors hbox hresidues
    heven hPair hcount hprev hnoThree hnoFive hwindow hsaturated
  by_cases hhi : A.card ≤ 10000000
  · obtain ⟨p,k,hp,hlo,hlt,hk,hwidth,hgap⟩ := hcert A.card hbig hhi
    exact (hwindow p k hp hlo hlt hk hwidth hgap).elim
  · exact htail A (lt_of_not_ge hhi) hzero hne hnorm hsmooth hfactors hbox hresidues
      heven hPair hcount hprev hnoThree hnoFive hwindow hsaturated

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
