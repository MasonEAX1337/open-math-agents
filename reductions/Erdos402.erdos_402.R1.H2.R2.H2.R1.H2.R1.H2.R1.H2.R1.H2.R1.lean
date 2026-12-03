import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Bertrand

-- Credit: @MasonEAX1337

/-!
# Residue collisions in the smooth case

A sufficiently large modulus forces the desired pair when a residue collision
survives cancellation of the common gcd. In particular, a counterexample has at
most `m.totient` elements coprime to every modulus `m ≥ A.card - 1`.
Bertrand's postulate also shows that an all-odd smooth set has a witness.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (A B : Finset ℕ) (m : ℕ), 0 ∉ A → B ⊆ A → 0 < m → A.card ≤ m + 1 →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → a % m = b % m → m.Coprime (a.gcd b)) →
    (B.image (· % m)).card < B.card →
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
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

private theorem image_card_mod_le_totient {B : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hc : ∀ a ∈ B, m.Coprime a) : (B.image (· % m)).card ≤ m.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_le_card
  intro r hr
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hm), ?_⟩
  rw [Nat.Coprime, Nat.gcd_comm m, ← Nat.gcd_rec]
  exact hc a ha

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hresidue hremaining A hzero hne hnorm hsmooth hfactors hbox
  by_cases hgood : ∃ (B : Finset ℕ) (m : ℕ), B ⊆ A ∧ 0 < m ∧ A.card ≤ m + 1 ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → a % m = b % m → m.Coprime (a.gcd b)) ∧
      (B.image (· % m)).card < B.card
  · obtain ⟨B, m, hBA, hm, hlarge, hc, hlt⟩ := hgood
    exact hresidue A B m hzero hBA hm hlarge hc hlt
  have hcount (m : ℕ) (hm : 0 < m) (hlarge : A.card ≤ m + 1) :
      (A.filter (m.Coprime ·)).card ≤ m.totient := by
    let B := A.filter (m.Coprime ·)
    by_contra! hh
    have hco : ∀ a ∈ B, m.Coprime a := fun a ha => (Finset.mem_filter.mp ha).2
    refine hgood ⟨B, m, Finset.filter_subset _ _, hm, hlarge, ?_, ?_⟩
    · intro a ha b _ _ _
      exact (hco a ha).of_dvd_right (Nat.gcd_dvd_left a b)
    · exact (image_card_mod_le_totient hm hco).trans_lt hh
  have heven : ∃ a ∈ A, 2 ∣ a := by
    by_contra! hall
    have hn : 5 ≤ A.card := by
      obtain ⟨p, q, r, s, t, hp, hq, hr, hs, ht, hpq, hrp, hrq, hsp, hsq, hsr,
        htp, htq, htr, hts, ⟨a, ha, hpa⟩, _, _, _, _⟩ := hfactors
      have hsmall := hsmooth a ha p hp hpa
      have htwo := hp.two_le
      omega
    obtain ⟨p, hp, hpLo, hpHi⟩ := Nat.exists_prime_lt_and_le_two_mul (A.card / 2) (by omega)
    have hlarge : A.card ≤ 2 * p := by omega
    have h2p : (2 : ℕ).Coprime p := by
      apply (Nat.coprime_primes Nat.prime_two hp).mpr
      omega
    have hco : ∀ a ∈ A, (2 * p).Coprime a := by
      intro a ha
      have h2a := Nat.prime_two.coprime_iff_not_dvd.mpr (hall a ha)
      have hpa : p.Coprime a := hp.coprime_iff_not_dvd.mpr
        (fun h => (hsmooth a ha p hp h).not_ge hlarge)
      exact h2a.mul_left hpa
    have hfilter : A.filter ((2 * p).Coprime ·) = A := Finset.filter_eq_self.mpr hco
    have hle := hcount (2 * p) (by omega) (by omega)
    rw [hfilter, Nat.totient_mul h2p, Nat.totient_two, Nat.totient_prime hp, one_mul] at hle
    omega
  exact hremaining A hzero hne hnorm hsmooth hfactors hbox hcount heven

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
