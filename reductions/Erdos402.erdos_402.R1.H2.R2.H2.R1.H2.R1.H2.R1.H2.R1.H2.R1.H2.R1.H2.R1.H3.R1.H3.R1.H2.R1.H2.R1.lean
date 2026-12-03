import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic

-- Credit: @MasonEAX1337

/-!
# The smooth Graham bound through 100,000,000

The finite interval is split into three consecutive certificate blocks.
Each block verifies the same close-prime criterion using the endpoints
of its intervals. The remaining subproblem begins above 100,000,000.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 10000001 ≤ n → n ≤ 29589334 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H2 : Prop :=
  ∀ n : ℕ, 29589335 ≤ n → n ≤ 59589320 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H3 : Prop :=
  ∀ n : ℕ, 59589321 ≤ n → n ≤ 100000000 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧
      k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H4 : Prop :=
  ∀ (A : Finset ℕ), 100000000 < A.card → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 htail A hbig hzero hne hnorm hsmooth hfactors hbox hresidues
    heven hPair hcount hprev hnoThree hnoFive hwindow hsaturated
  have close {p k : ℕ} (hp : p.Prime) (hlo : A.card ≤ p) (hlt : p < 2*A.card)
      (hk : 2 ≤ k) (hwidth : k*(k-1) ≤ A.card) (hgap : 2*A.card ≤ p+k+1) : False :=
    hwindow p k hp hlo hlt hk hwidth hgap
  by_cases h29589334 : A.card ≤ 29589334
  · obtain ⟨p,k,hp,hlo,hlt,hk,hwidth,hgap⟩ := h1 A.card (by omega) h29589334
    exact (close hp hlo hlt hk hwidth hgap).elim
  by_cases h59589320 : A.card ≤ 59589320
  · obtain ⟨p,k,hp,hlo,hlt,hk,hwidth,hgap⟩ := h2 A.card (by omega) h59589320
    exact (close hp hlo hlt hk hwidth hgap).elim
  by_cases h100000000 : A.card ≤ 100000000
  · obtain ⟨p,k,hp,hlo,hlt,hk,hwidth,hgap⟩ := h3 A.card (by omega) h100000000
    exact (close hp hlo hlt hk hwidth hgap).elim
  exact htail A (lt_of_not_ge h100000000) hzero hne hnorm hsmooth hfactors hbox hresidues
    heven hPair hcount hprev hnoThree hnoFive hwindow hsaturated

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
