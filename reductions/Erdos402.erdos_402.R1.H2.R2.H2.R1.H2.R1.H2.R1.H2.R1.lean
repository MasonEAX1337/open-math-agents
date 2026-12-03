import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @MasonEAX1337

/-!
# The smooth case with at least four prime divisors

Isolate sets supported on four primes. The residual case has five distinct
prime divisors and a valuation box at least as large as the set.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ) (p q r s : ℕ), 0 ∉ A → A.gcd id = 1 →
    p.Prime → q.Prime → r.Prime → s.Prime →
    p ≠ q → r ≠ p → r ≠ q → s ≠ p → s ≠ q → s ≠ r →
    (∀ a ∈ A, ∀ t : ℕ, t.Prime → t ∣ a → t = p ∨ t = q ∨ t = r ∨ t = s) →
    2 * p < A.card → 2 * q < A.card → 2 * r < A.card → 2 * s < A.card →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

def H2 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    (∃ p q r s t : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧
      p ≠ q ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r ∧
      t ≠ p ∧ t ≠ q ∧ t ≠ r ∧ t ≠ s ∧
      (∃ a ∈ A, p ∣ a) ∧ (∃ b ∈ A, q ∣ b) ∧ (∃ c ∈ A, r ∣ c) ∧
      (∃ d ∈ A, s ∣ d) ∧ (∃ e ∈ A, t ∣ e)) →
    A.card ≤ (∏ p ∈ A.biUnion Nat.primeFactors, Nat.clog p A.card) →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hfour hfive A hzero hne hnorm hsmooth
    ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrp, hrq, hsp, hsq, hsr, hdivp, hdivq, hdivr, hdivs⟩ hbox
  by_cases hfifth :
      ∃ t : ℕ, t.Prime ∧ t ≠ p ∧ t ≠ q ∧ t ≠ r ∧ t ≠ s ∧ ∃ e ∈ A, t ∣ e
  · obtain ⟨t, ht, htp, htq, htr, hts, hdivt⟩ := hfifth
    exact hfive A hzero hne hnorm hsmooth
      ⟨p, q, r, s, t, hp, hq, hr, hs, ht, hpq, hrp, hrq, hsp, hsq, hsr, htp, htq, htr, hts,
        hdivp, hdivq, hdivr, hdivs, hdivt⟩ hbox
  obtain ⟨a, ha, hpa⟩ := hdivp
  obtain ⟨b, hb, hqb⟩ := hdivq
  obtain ⟨c, hc, hrc⟩ := hdivr
  obtain ⟨d, hd, hsd⟩ := hdivs
  apply hfour A p q r s hzero hnorm hp hq hr hs hpq hrp hrq hsp hsq hsr ?_
    (hsmooth a ha p hp hpa) (hsmooth b hb q hq hqb) (hsmooth c hc r hr hrc) (hsmooth d hd s hs hsd)
  intro e he t ht hte
  by_contra! hn
  exact hfifth ⟨t, ht, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, e, he, hte⟩

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
