import OMAReductions.R_Erdos402_erdos_402_R1
import Mathlib.Data.Nat.Factors

-- Credit: @MasonEAX1337
/-!
# The prime divisors in the smooth case of Graham's gcd theorem

Separate sets of powers of a common prime from sets with at least two prime divisors.
If no prime divides any element, the elements are powers of two with exponent zero.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2

def H1 : Prop :=
  ∀ (A : Finset ℕ) (p : ℕ), p.Prime → A.Nonempty →
    (∀ a ∈ A, ∃ e : ℕ, a = p ^ e) →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

def H2 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ (∃ a ∈ A, p ∣ a) ∧ (∃ b ∈ A, q ∣ b)) →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1.H2 := by
  intro hpowers hmultiple A hzero hne hnormalized hsmooth
  by_cases htwo :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ (∃ a ∈ A, p ∣ a) ∧ (∃ b ∈ A, q ∣ b)
  · exact hmultiple A hzero hne hnormalized hsmooth htwo
  have powers (p : ℕ) (hunique : ∀ a ∈ A, ∀ q : ℕ, q.Prime → q ∣ a → q = p) :
      ∀ a ∈ A, ∃ e : ℕ, a = p ^ e := by
    intro a ha
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (fun h => hzero (h ▸ ha))
      (fun {q} hq hqa => hunique a ha q hq hqa)⟩
  by_cases hprime : ∃ p : ℕ, p.Prime ∧ ∃ a ∈ A, p ∣ a
  · obtain ⟨p, hp, hdiv⟩ := hprime
    apply hpowers A p hp hne (powers p ?_)
    intro a ha q hq hqa
    by_contra hqp
    exact htwo ⟨p, q, hp, hq, Ne.symm hqp, hdiv, a, ha, hqa⟩
  · apply hpowers A 2 Nat.prime_two hne (powers 2 ?_)
    intro a ha q hq hqa
    exact (hprime ⟨q, hq, a, ha, hqa⟩).elim

end OMA.R_Erdos402_erdos_402_R1_H2_R2
