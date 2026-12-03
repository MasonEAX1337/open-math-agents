import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @MasonEAX1337

/-!
# Counting prime sums of reduced quotients

If a smooth set of size `n` is a counterexample, each prime `p` in `[n, 2*n)`
requires at least `n - p / 2` pairs whose quotients by their gcd sum to `p`.
There are too few possible ordered quotients for all these pairs to be distinct
after division by the gcd. This builds on Lemma 2.1 of Balasubramanian and
Soundararajan, *On a conjecture of R. L. Graham* (1996).
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ) (p : ℕ), 0 ∉ A →
    (∀ a ∈ A, ∀ q : ℕ, q.Prime → q ∣ a → 2 * q < A.card) →
    p.Prime → A.card ≤ p → p < 2 * A.card →
    (((A ×ˢ A).filter (fun z =>
      z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)).card < A.card - p / 2 ∨
      ¬ ∃ x y d e : ℕ, 0 < x ∧ x < y ∧ y < A.card ∧ x + y = p ∧
      0 < d ∧ 0 < e ∧ d ≠ e ∧ d * x ∈ A ∧ d * y ∈ A ∧ e * x ∈ A ∧ e * y ∈ A) →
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
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hlocal hremaining A hzero hne hnorm hsmooth hfactors hbox hresidues heven
  classical
  by_cases hfail : ∃ p : ℕ, p.Prime ∧ A.card ≤ p ∧ p < 2 * A.card ∧
      (((A ×ˢ A).filter (fun z =>
      z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)).card < A.card - p / 2 ∨
      ¬ ∃ x y d e : ℕ, 0 < x ∧ x < y ∧ y < A.card ∧ x + y = p ∧
      0 < d ∧ 0 < e ∧ d ≠ e ∧ d * x ∈ A ∧ d * y ∈ A ∧ e * x ∈ A ∧ e * y ∈ A)
  · obtain ⟨p, hp, hlo, hhi, hobstruction⟩ := hfail
    exact hlocal A p hzero hsmooth hp hlo hhi hobstruction
  have hcount (p : ℕ) (hp : p.Prime) (hlo : A.card ≤ p) (hhi : p < 2 * A.card) :
      A.card - p / 2 ≤ ((A ×ˢ A).filter (fun z =>
      z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)).card ∧
      (∃ x y d e : ℕ, 0 < x ∧ x < y ∧ y < A.card ∧ x + y = p ∧
      0 < d ∧ 0 < e ∧ d ≠ e ∧ d * x ∈ A ∧ d * y ∈ A ∧ e * x ∈ A ∧ e * y ∈ A) := by
    have hn := not_or.mp (fun h => hfail ⟨p, hp, hlo, hhi, h⟩)
    exact ⟨le_of_not_gt hn.1, not_not.mp hn.2⟩
  have hPair (p : ℕ) (hp : p.Prime) (hlo : A.card ≤ p) (hhi : p < 2 * A.card) :
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x < A.card ∧ y < A.card ∧ x + y = p ∧
        (∀ q : ℕ, q.Prime → (q ∣ x ∨ q ∣ y) → 2 * q < A.card) := by
    obtain ⟨x, y, d, e, hx, hxy, hy, hsum, _, _, _, hdx, hdy, _, _⟩ := (hcount p hp hlo hhi).2
    refine ⟨x, y, hx, hx.trans hxy, hxy.trans hy, hy, hsum, ?_⟩
    intro q hq hdvd
    exact hdvd.elim (fun h => hsmooth _ hdx q hq (dvd_mul_of_dvd_right h d))
      (fun h => hsmooth _ hdy q hq (dvd_mul_of_dvd_right h d))
  apply hremaining A hzero hne hnorm hsmooth hfactors hbox hresidues heven hPair hcount
  intro hp
  have hn := hne.card_pos
  obtain ⟨x, y, _, _, hx, hy, hsum, _⟩ := hPair (2 * A.card - 1) hp (by omega) (by omega)
  omega

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
