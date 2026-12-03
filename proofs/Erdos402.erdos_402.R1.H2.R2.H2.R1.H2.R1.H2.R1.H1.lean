import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The prime valuation box for the Graham gcd bound

Normalization provides an element whose valuation is zero at each prime. If an
element reaches the cutoff exponent, pairing it with that zero-valuation element
gives the required quotient. Otherwise the valuation vectors inject the elements
of the set into the product of the shorter ranges.
-/

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro A hzero hnorm hvolume
  by_contra hbad
  have nonzero {a : ℕ} (ha : a ∈ A) : a ≠ 0 := fun hz => hzero (hz ▸ ha)
  let P := A.biUnion Nat.primeFactors
  let valuations (a : ℕ) (p : P) := a.factorization p
  let box : Finset (P → ℕ) := Fintype.piFinset (fun p : P => Finset.range (Nat.clog p A.card))
  have hmaps : Set.MapsTo valuations (↑A : Set ℕ) ↑box := by
    intro a ha
    refine Fintype.mem_piFinset.mpr (fun p => Finset.mem_range.mpr ?_)
    obtain ⟨x, hx, hp⟩ := Finset.mem_biUnion.mp p.property
    have hpPrime := (Nat.mem_primeFactors.mp hp).1
    have hnotdiv : ∃ b ∈ A, ¬ (p : ℕ) ∣ b := by
      by_contra! hall
      have hdvd : (p : ℕ) ∣ A.gcd id := Finset.dvd_gcd hall
      exact hpPrime.not_dvd_one (hnorm ▸ hdvd)
    obtain ⟨b, hb, hpb⟩ := hnotdiv
    by_contra! hexp
    have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (nonzero ha))
    have hga := Nat.gcd_dvd_left a b
    have hquot : 0 < a / a.gcd b :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (nonzero ha)) hga) hg
    have hgzero : (a.gcd b).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => hpb (hd.trans (Nat.gcd_dvd_right a b)))
    have hpow : (p : ℕ) ^ Nat.clog p A.card ∣ a / a.gcd b := by
      apply (hpPrime.pow_dvd_iff_le_factorization hquot.ne').mpr
      simpa [Nat.factorization_div hga, Finsupp.tsub_apply, hgzero, valuations] using hexp
    have hquot' : A.card ≤ a / a.gcd b :=
      (Nat.le_pow_clog hpPrime.one_lt A.card).trans (Nat.le_of_dvd hquot hpow)
    have hmul := Nat.mul_le_mul_left (a.gcd b) hquot'
    rw [Nat.mul_div_cancel' hga] at hmul
    have hcard : (0 : ℚ) < A.card := by
      exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
    exact hbad ⟨a, ha, b, hb, (le_div_iff₀ hcard).mpr (by exact_mod_cast hmul)⟩
  have hinj : Set.InjOn valuations (↑A : Set ℕ) := by
    intro a ha b hb heq
    apply Nat.eq_of_factorization_eq (nonzero ha) (nonzero hb)
    intro p
    by_cases hp : p ∈ P
    · exact congrFun heq ⟨p, hp⟩
    have hz {x : ℕ} (hx : x ∈ A) : x.factorization p = 0 := by
      by_contra hne
      have hmem := Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hne
      exact hp (Finset.mem_biUnion.mpr ⟨x, hx, hmem⟩)
    rw [hz ha, hz hb]
  have hle := Finset.card_le_card_of_injOn valuations hmaps hinj
  have hcard : box.card = (∏ p ∈ P, Nat.clog p A.card) := by
    simp only [box, Fintype.card_piFinset, Finset.card_range]
    exact Finset.prod_attach P (fun p => Nat.clog p A.card)
  exact hvolume.not_ge (hcard ▸ hle)
