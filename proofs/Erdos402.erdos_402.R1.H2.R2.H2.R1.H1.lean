import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1
import Mathlib

/-!
# Graham's gcd bound for the smooth case supported on two primes

Under the assumption that there is no witness, bound the variation of each prime
exponent using the factorization of the ratio with the gcd removed. Counting points
in the resulting rectangle gives a contradiction except for cardinalities 10 through
12 with primes 2 and 3. In those cases the rectangle has twelve points, but three
disjoint pairs are forbidden, leaving at most nine.
-/

namespace OMA.GrahamTwoPrimes

private def Witness (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

private theorem gap_lt_of_no_witness {A : Finset ℕ} (hzero : 0 ∉ A)
    (hbad : ¬ Witness A) {a b p k : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hp : p.Prime)
    (hcutoff : A.card ≤ p ^ k) : a.factorization p - b.factorization p < k := by
  by_contra! hgap
  have ha0 : a ≠ 0 := fun hz => hzero (hz ▸ ha)
  have hb0 : b ≠ 0 := fun hz => hzero (hz ▸ hb)
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha0)
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hratio : 0 < a / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hga) hg
  have hgb : g.factorization p ≤ b.factorization p :=
    (Nat.factorization_le_iff_dvd hg.ne' hb0).mpr (Nat.gcd_dvd_right a b) p
  have hpdiv : p ^ k ∣ a / g := by
    apply (hp.pow_dvd_iff_le_factorization hratio.ne').mpr
    rw [Nat.factorization_div hga, Finsupp.tsub_apply]
    omega
  have hmul : g * A.card ≤ a := calc
    g * A.card ≤ g * (a / g) :=
      Nat.mul_le_mul_left g (hcutoff.trans (Nat.le_of_dvd hratio hpdiv))
    _ = a := Nat.mul_div_cancel' hga
  have hcard : (0 : ℚ) < A.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
  exact hbad ⟨a, ha, b, hb, (le_div_iff₀ hcard).mpr (by exact_mod_cast hmul)⟩

private theorem witness_of_small_exponent_box
    (A : Finset ℕ) (hzero : 0 ∉ A) (hne : A.Nonempty)
    (p q u v : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hprimes : ∀ a ∈ A, ∀ r : ℕ, r.Prime → r ∣ a → r = p ∨ r = q)
    (hu : A.card ≤ p ^ u) (hv : A.card ≤ q ^ v) (hvolume : u * v < A.card) :
    Witness A := by
  by_contra hbad
  obtain ⟨b, hb, hminp⟩ := Finset.exists_min_image A (fun a => a.factorization p) hne
  obtain ⟨c, hc, hminq⟩ := Finset.exists_min_image A (fun a => a.factorization q) hne
  let coords (a : ℕ) :=
    (a.factorization p - b.factorization p, a.factorization q - c.factorization q)
  have hle : A.card ≤ (Finset.range u ×ˢ Finset.range v).card := by
    apply Finset.card_le_card_of_injOn coords
    · intro a ha
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (gap_lt_of_no_witness hzero hbad ha hb hp hu),
         Finset.mem_range.mpr (gap_lt_of_no_witness hzero hbad ha hc hq hv)⟩
    · intro a ha d hd hsame
      have hap := hminp a ha
      have hdp := hminp d hd
      have haq := hminq a ha
      have hdq := hminq d hd
      have hpcoord := congrArg Prod.fst hsame
      have hqcoord := congrArg Prod.snd hsame
      dsimp [coords] at hap hdp haq hdq hpcoord hqcoord
      apply Nat.factorization_inj (fun hz => hzero (hz ▸ ha)) (fun hz => hzero (hz ▸ hd))
      ext r
      by_cases hrp : r = p
      · subst r
        omega
      by_cases hrq : r = q
      · subst r
        omega
      have outside (x : ℕ) (hx : x ∈ A) : x.factorization r = 0 := by
        by_contra hnonzero
        have hr := Nat.prime_of_mem_primeFactors (Nat.support_factorization x ▸
          Finsupp.mem_support_iff.mpr hnonzero)
        have hrd := Nat.dvd_of_mem_primeFactors (Nat.support_factorization x ▸
          Finsupp.mem_support_iff.mpr hnonzero)
        exact (hprimes x hx r hr hrd).elim hrp hrq
      rw [outside a ha, outside d hd]
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hle
  omega


private theorem cutoffs_large (n : ℕ) (hn : 33 ≤ n) :
    ∃ u v : ℕ, n ≤ 2 ^ u ∧ n ≤ 3 ^ v ∧ u * v < n := by
  have pow_le (j : ℕ) (hj : 2 ≤ j) : 2 ^ (j + 1) ≤ 3 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      simp only [pow_succ 2 (j + 1), pow_succ 3 j]
      omega
  have volume_le (j : ℕ) (hj : 5 ≤ j) : (j + 1) * j ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      have hlin : j + 2 ≤ 2 * j := by omega
      have hmul := Nat.mul_le_mul_right (j + 1) hlin
      nlinarith only [hmul, Nat.mul_le_mul_left 2 ih]
  let k := Nat.clog 2 n
  have h5 : 5 < k := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by norm_num; omega)
  have hk : k - 1 + 1 = k := by omega
  have hn2 : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  have hpow : 2 ^ (k - 1) < n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨k, k - 1, hn2, hn2.trans ?_, ?_⟩
  · calc
      2 ^ k = 2 ^ (k - 1 + 1) := congrArg (2 ^ ·) hk.symm
      _ ≤ 3 ^ (k - 1) := pow_le _ (by omega)
  · simpa only [hk] using (volume_le (k - 1) (by omega)).trans_lt hpow

private theorem uniform_cutoffs (n : ℕ) (hmin : 7 ≤ n) (hsmall : n ≤ 9 ∨ 13 ≤ n) :
    ∃ u v : ℕ, n ≤ 2 ^ u ∧ n ≤ 3 ^ v ∧ u * v < n := by
  by_cases h8 : n ≤ 8
  · exact ⟨3, 2, h8, by omega, by omega⟩
  by_cases h9 : n ≤ 9
  · exact ⟨4, 2, by omega, h9, by omega⟩
  by_cases h16 : n ≤ 16
  · exact ⟨4, 3, h16, by omega, by omega⟩
  by_cases h27 : n ≤ 27
  · exact ⟨5, 3, by omega, h27, by omega⟩
  by_cases h32 : n ≤ 32
  · exact ⟨5, 4, h32, by omega, by omega⟩
  exact cutoffs_large n (by omega)


private theorem pow_two_mul_pow_three {a : ℕ} (ha : a ≠ 0)
    (hprimes : ∀ r : ℕ, r.Prime → r ∣ a → r = 2 ∨ r = 3) :
    a = 2 ^ a.factorization 2 * 3 ^ a.factorization 3 := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have h2 : 2 ^ a.factorization 2 ≠ 0 := pow_ne_zero _ (by decide)
  have h3 : 3 ^ a.factorization 3 ≠ 0 := pow_ne_zero _ (by decide)
  apply Nat.eq_of_factorization_eq ha (mul_ne_zero h2 h3)
  intro r
  rw [Nat.factorization_mul h2 h3, Finsupp.add_apply]
  rcases eq_or_ne r 2 with rfl | hr2
  · simp [Nat.factorization_pow, hp2.factorization, hp3.factorization]
  rcases eq_or_ne r 3 with rfl | hr3
  · simp [Nat.factorization_pow, hp2.factorization, hp3.factorization]
  have hzero : a.factorization r = 0 := by
    by_contra hnonzero
    have hrmem := Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hnonzero
    exact (hprimes r (Nat.prime_of_mem_primeFactors hrmem)
      (Nat.dvd_of_mem_primeFactors hrmem)).elim hr2 hr3
  simp [hzero, Nat.factorization_pow, hp2.factorization, hp3.factorization,
    hr2, hr3]

private def candidates : Finset ℕ := {1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72}

private def representatives : Finset ℕ := {1, 2, 3, 4, 6, 8, 9, 18, 72}

private def collapse (a : ℕ) : ℕ := if a ∈ ({12, 24, 36} : Finset ℕ) then a / 12 else a

private theorem mem_candidates (i j : ℕ) (hi : i < 4) (hj : j < 3) :
    2 ^ i * 3 ^ j ∈ candidates := by
  interval_cases i <;> interval_cases j <;> decide

private theorem low_factorization (A : Finset ℕ) (hnorm : A.gcd id = 1) (p : ℕ)
    (hp : p.Prime) : ∃ b ∈ A, b.factorization p = 0 := by
  suffices ∃ b ∈ A, ¬ p ∣ b from
    let ⟨b, hb, hndvd⟩ := this
    ⟨b, hb, Nat.factorization_eq_zero_of_not_dvd hndvd⟩
  by_contra! hall
  have hdvd : p ∣ A.gcd id := Finset.dvd_gcd hall
  exact hp.not_dvd_one (hnorm ▸ hdvd)

private theorem witness_small_two_three (A : Finset ℕ) (hzero : 0 ∉ A)
    (hnorm : A.gcd id = 1)
    (hprimes : ∀ a ∈ A, ∀ r : ℕ, r.Prime → r ∣ a → r = 2 ∨ r = 3)
    (hcard : 10 ≤ A.card) (hcardmax : A.card ≤ 12) : Witness A := by
  by_contra hbad
  obtain ⟨b, hb, hbp⟩ := low_factorization A hnorm 2 (by decide)
  obtain ⟨c, hc, hcq⟩ := low_factorization A hnorm 3 (by decide)
  have hsub : A ⊆ candidates := by
    intro a ha
    have hp := gap_lt_of_no_witness hzero hbad ha hb (p := 2) (k := 4) (by decide) (by omega)
    have hq := gap_lt_of_no_witness hzero hbad ha hc (p := 3) (k := 3) (by decide) (by omega)
    rw [hbp, Nat.sub_zero] at hp
    rw [hcq, Nat.sub_zero] at hq
    rw [pow_two_mul_pow_three (fun hz => hzero (hz ▸ ha)) (hprimes a ha)]
    exact mem_candidates _ _ hp hq
  have forbid (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hprod : a = 12 * b) : False := by
    have hgcd : a.gcd b = b := Nat.gcd_eq_right_iff_dvd.mpr
      ⟨12, by simpa [Nat.mul_comm] using hprod⟩
    have hmul : a.gcd b * A.card ≤ a := by
      rw [hgcd, hprod, Nat.mul_comm 12 b]
      exact Nat.mul_le_mul_left _ hcardmax
    have hpos : (0 : ℚ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    exact hbad ⟨a, ha, b, hb, (le_div_iff₀ hpos).mpr (by exact_mod_cast hmul)⟩
  have hmaps : ∀ a ∈ candidates, collapse a ∈ representatives := by decide
  have hcollision : ∀ a ∈ candidates, ∀ b ∈ candidates,
      collapse a = collapse b → a = b ∨ a = 12 * b ∨ b = 12 * a := by decide
  have hle : A.card ≤ representatives.card := by
    apply Finset.card_le_card_of_injOn collapse
    · exact fun a ha => hmaps a (hsub ha)
    · intro a ha b hb hab
      rcases hcollision a (hsub ha) b (hsub hb) hab with heq | hab | hba
      · exact heq
      · exact (forbid a b ha hb hab).elim
      · exact (forbid b a hb ha hba).elim
  have h9 : representatives.card = 9 := by decide
  omega

private theorem witness_sorted (A : Finset ℕ) (hzero : 0 ∉ A) (hne : A.Nonempty)
    (hnorm : A.gcd id = 1) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hprimes : ∀ a ∈ A, ∀ r : ℕ, r.Prime → r ∣ a → r = p ∨ r = q)
    (hmin : 2 * q < A.card) : Witness A := by
  have h3 : 3 ≤ q := by have := hp.two_le; omega
  have h7 : 7 ≤ A.card := by omega
  by_cases hsize : A.card ≤ 9 ∨ 13 ≤ A.card
  · obtain ⟨u, v, hu, hv, hvol⟩ := uniform_cutoffs A.card h7 hsize
    exact witness_of_small_exponent_box A hzero hne p q u v hp hq hprimes
      (hu.trans (Nat.pow_le_pow_left hp.two_le _)) (hv.trans (Nat.pow_le_pow_left h3 _)) hvol
  by_cases hlarge : 4 ≤ q
  · exact witness_of_small_exponent_box A hzero hne p q 4 2 hp hq hprimes
      ((show A.card ≤ 2 ^ 4 by omega).trans (Nat.pow_le_pow_left hp.two_le _))
      ((show A.card ≤ 4 ^ 2 by omega).trans (Nat.pow_le_pow_left hlarge _))
      (by omega)
  have : p = 2 := by have := hp.two_le; omega
  have : q = 3 := by omega
  subst p
  subst q
  exact witness_small_two_three A hzero hnorm hprimes (by omega) (by omega)

theorem witness_of_two_primes (A : Finset ℕ) (hzero : 0 ∉ A) (hne : A.Nonempty)
    (hnorm : A.gcd id = 1) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hnepq : p ≠ q)
    (hprimes : ∀ a ∈ A, ∀ r : ℕ, r.Prime → r ∣ a → r = p ∨ r = q)
    (hsmoothp : 2 * p < A.card) (hsmoothq : 2 * q < A.card) : Witness A := by
  rcases lt_or_gt_of_ne hnepq with hlt | hgt
  · exact witness_sorted A hzero hne hnorm p q hp hq hlt hprimes hsmoothq
  · exact witness_sorted A hzero hne hnorm q p hq hp hgt
      (fun a ha r hr hd => (hprimes a ha r hr hd).symm) hsmoothp

end OMA.GrahamTwoPrimes

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1.H1 := by
  intro A p q hzero hne hnorm hp hq hpq hsupport hcutp hcutq
  exact OMA.GrahamTwoPrimes.witness_of_two_primes A hzero hne hnorm p q hp hq hpq
    hsupport hcutp hcutq
