import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1

-- Credit: @MasonEAX1337

/-!
# The smooth case with at least three prime divisors

Isolate the case supported on the three known primes. If there is any further prime
divisor, the remaining case has four distinct primes.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ) (p q r : ℕ), 0 ∉ A → A.gcd id = 1 →
    p.Prime → q.Prime → r.Prime → p ≠ q → r ≠ p → r ≠ q →
    (∀ a ∈ A, ∀ s : ℕ, s.Prime → s ∣ a → s = p ∨ s = q ∨ s = r) →
    2 * p < A.card → 2 * q < A.card → 2 * r < A.card →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

def H2 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    (∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      p ≠ q ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r ∧
      (∃ a ∈ A, p ∣ a) ∧ (∃ b ∈ A, q ∣ b) ∧ (∃ c ∈ A, r ∣ c) ∧ (∃ d ∈ A, s ∣ d)) →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1.H2 := by
  intro hthree hfour A hzero hne hnorm hsmooth ⟨p, q, r, hp, hq, hr, hpq, hrp, hrq,
    hdivp, hdivq, hdivr⟩
  by_cases hfourth : ∃ s : ℕ, s.Prime ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r ∧ ∃ d ∈ A, s ∣ d
  · obtain ⟨s, hs, hsp, hsq, hsr, hdivs⟩ := hfourth
    exact hfour A hzero hne hnorm hsmooth
      ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrp, hrq, hsp, hsq, hsr, hdivp, hdivq, hdivr, hdivs⟩
  obtain ⟨a, ha, hpa⟩ := hdivp
  obtain ⟨b, hb, hqb⟩ := hdivq
  obtain ⟨c, hc, hrc⟩ := hdivr
  apply hthree A p q r hzero hnorm hp hq hr hpq hrp hrq ?_
    (hsmooth a ha p hp hpa) (hsmooth b hb q hq hqb) (hsmooth c hc r hr hrc)
  intro d hd s hs hsd
  by_contra! hn
  exact hfourth ⟨s, hs, hn.1, hn.2.1, hn.2.2, d, hd, hsd⟩

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1
