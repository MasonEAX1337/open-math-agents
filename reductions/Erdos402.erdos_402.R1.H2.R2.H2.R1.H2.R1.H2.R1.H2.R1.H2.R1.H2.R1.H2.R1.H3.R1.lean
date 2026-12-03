import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Divisors

-- Credit: @MasonEAX1337

/-!
# The finite range of the smooth case

The prime window covers almost every cardinality in the finite range. The five
exceptions can be treated by the exact inequalities for divisors of opposite
reduced quotients, after normalizing the two distinct scaling factors.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ) (a b d e : ℕ), 0 < a → 0 < b → a.Coprime b →
    A.card ^ 2 < 2 * a ^ 2 → 0 < d → 0 < e → d ≠ e →
    d * b ∈ A → d * a ∈ A → e * b ∈ A → e * a ∈ A →
    (∀ u ∈ (a).divisors, ∀ v ∈ (a).divisors,
        u < v → u.Coprime v → A.card * u ≤ (a) * v) →
    (∀ u ∈ (b).divisors, ∀ v ∈ (b).divisors,
        u < v → u.Coprime v → A.card * u ≤ (b) * v) →
    ∃ x ∈ A, ∃ y ∈ A, (x.gcd y : ℚ) ≤ (x / A.card : ℚ)

def H2 : Prop :=
  ∀ n : ℕ, 23 ≤ n → n ≤ 1000000 →
    (∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2 * n ∧
      2 ≤ k ∧ k * (k - 1) ≤ n ∧ 2 * n ≤ p + k + 1) ∨
    (∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < 2 * n ∧ n ^ 2 < 2 * (p / 2 + 1) ^ 2 ∧
      ∀ y ∈ Finset.Icc (p / 2 + 1) (n - 1),
        (y.Prime ∧ n ≤ 2 * y) ∨ ((p - y).Prime ∧ n ≤ 2 * (p - y)) ∨
        ((∀ u ∈ (y).divisors, ∀ v ∈ (y).divisors,
        u < v → u.Coprime v → n * u ≤ (y) * v) ∧
         (∀ u ∈ (p - y).divisors, ∀ v ∈ (p - y).divisors,
        u < v → u.Coprime v → n * u ≤ (p - y) * v)))

def H3 : Prop :=
  ∀ (A : Finset ℕ), 1000000 < A.card → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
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
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro hexact hfinite hremaining A hzero hne hnorm hsmooth hfactors hbox hresidues
    heven hPair hcount hprev hnoThree hnoFive hwindow
  have hlow : 23 ≤ A.card := by
    obtain ⟨p, q, r, s, t, hp, hq, hr, hs, ht, hpq, hrp, hrq, hsp, hsq, hsr,
      htp, htq, htr, hts, ⟨a, ha, hpa⟩, ⟨b, hb, hqb⟩, ⟨c, hc, hrc⟩,
      ⟨d, hd, hsd⟩, ⟨e, he, hte⟩⟩ := hfactors
    by_contra! hsmall
    let P : Finset ℕ := {p, q, r, s, t}
    have hP : P.card = 5 := by
      simp [P, Finset.card_insert_of_notMem, hpq, Ne.symm hrp, Ne.symm hrq,
        Ne.symm hsp, Ne.symm hsq, Ne.symm hsr, Ne.symm htp, Ne.symm htq, Ne.symm htr,
        Ne.symm hts]
    have hprimeSmall : ∀ z ∈ Finset.range 11, z.Prime → z ∈ ({2,3,5,7} : Finset ℕ) := by decide
    have hsub : P ⊆ ({2,3,5,7} : Finset ℕ) := by
      intro z hz
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hprimeSmall _ (Finset.mem_range.mpr (by have := hsmooth a ha z hp hpa; omega)) hp
      · exact hprimeSmall _ (Finset.mem_range.mpr (by have := hsmooth b hb z hq hqb; omega)) hq
      · exact hprimeSmall _ (Finset.mem_range.mpr (by have := hsmooth c hc z hr hrc; omega)) hr
      · exact hprimeSmall _ (Finset.mem_range.mpr (by have := hsmooth d hd z hs hsd; omega)) hs
      · exact hprimeSmall _ (Finset.mem_range.mpr (by have := hsmooth e he z ht hte; omega)) ht
    have hle := Finset.card_le_card hsub
    have h4 : ({2,3,5,7} : Finset ℕ).card = 4 := by decide
    omega
  by_cases hhi : A.card ≤ 1000000
  · rcases hfinite A.card hlow hhi with hwin | htest
    · obtain ⟨p, k, hp, hlo, hlt, hk, hwidth, hgap⟩ := hwin
      exact (hwindow p k hp hlo hlt hk hwidth hgap).elim
    · obtain ⟨p, hp, hpLo, hpHi, hpSq, htests⟩ := htest
      obtain ⟨x, y, d, e, hx, hxy, hy, hsum, hd, he, hde, hdx, hdy, hex, hey⟩ :=
        (hcount p hp hpLo hpHi).2
      have hmem : y ∈ Finset.Icc (p / 2 + 1) (A.card - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have htest := htests y hmem
      rw [show p - y = x by omega] at htest
      rcases htest with ⟨hpy, hlarge⟩ | ⟨hpx, hlarge⟩ | ⟨hA, hB⟩
      · exact (hsmooth _ hdy y hpy (dvd_mul_of_dvd_right (dvd_refl y) d)).not_ge hlarge |>.elim
      · exact (hsmooth _ hdx x hpx (dvd_mul_of_dvd_right (dvd_refl x) d)).not_ge hlarge |>.elim
      · have hcop : y.Coprime x := by
          have hg : y.gcd x ∣ p :=
            hsum ▸ Nat.dvd_add (Nat.gcd_dvd_right y x) (Nat.gcd_dvd_left y x)
          rcases (Nat.dvd_prime hp).mp hg with h | h
          · exact h
          · have hle := Nat.gcd_le_right y hx
            omega
        have hsq : A.card ^ 2 < 2 * y ^ 2 :=
          hpSq.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _))
        exact hexact A y x d e (hx.trans hxy) hx hcop hsq hd he hde hdx hdy hex hey hA hB
  · exact hremaining A (lt_of_not_ge hhi) hzero hne hnorm hsmooth hfactors hbox hresidues
      heven hPair hcount hprev hnoThree hnoFive hwindow

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
