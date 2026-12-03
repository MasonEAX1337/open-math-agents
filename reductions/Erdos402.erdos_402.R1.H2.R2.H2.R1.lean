import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2

-- Credit: @MasonEAX1337

/-!
# The smooth case with at least two prime divisors

Retain the case where a third prime divides an element and isolate the case where all
elements are supported on the two known primes.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ) (p q : ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    p.Prime → q.Prime → p ≠ q →
    (∀ a ∈ A, ∀ r : ℕ, r.Prime → r ∣ a → r = p ∨ r = q) →
    2 * p < A.card → 2 * q < A.card →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

def H2 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ r ≠ p ∧ r ≠ q ∧
      (∃ a ∈ A, p ∣ a) ∧ (∃ b ∈ A, q ∣ b) ∧ (∃ c ∈ A, r ∣ c)) →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H2_R2.H2 := by
  intro htwo hthree A hzero hne hnorm hsmooth ⟨p, q, hp, hq, hpq, hdivp, hdivq⟩
  by_cases hthird : ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ≠ q ∧ ∃ c ∈ A, r ∣ c
  · obtain ⟨r, hr, hrp, hrq, hdivr⟩ := hthird
    exact hthree A hzero hne hnorm hsmooth ⟨p, q, r, hp, hq, hr, hpq, hrp, hrq,
      hdivp, hdivq, hdivr⟩
  obtain ⟨a, ha, hpa⟩ := hdivp
  obtain ⟨b, hb, hqb⟩ := hdivq
  apply htwo A p q hzero hne hnorm hp hq hpq ?_ (hsmooth a ha p hp hpa)
    (hsmooth b hb q hq hqb)
  intro c hc r hr hrc
  by_contra! hd
  exact hthird ⟨r, hr, hd.1, hd.2, c, hc, hrc⟩

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1
