import OMAReductions.R_oeis_a124867_R1

-- Reduction of the unbounded case of A124867 to binary Goldbach.
-- Credit: @MasonEAX1337

namespace OMA.R_oeis_a124867_R1_H2_R1

/-- Binary Goldbach in the range used by the reduction. -/
def H1 : Prop :=
  ∀ m : ℕ, 1012 ≤ m → m % 2 = 0 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

/-- The diagonal exception requires an alternative representation only
for even numbers that are twice a prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1012 ≤ 2 * p →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p

lemma distinctPair (goldbach : H1) (diagonal : H2) (m : ℕ)
    (hm : 1012 ≤ m) (heven : m % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = m := by
  obtain ⟨p, q, hp, hq, hsum⟩ := goldbach m hm heven
  rcases lt_trichotomy p q with hpq | heq | hqp
  · exact ⟨p, q, hp, hq, hpq, hsum⟩
  · have hm' : 2 * p = m := by omega
    simpa only [hm'] using diagonal p hp (by omega)
  · exact ⟨q, p, hq, hp, hqp, by omega⟩

lemma addDistinctPrime {n s a b : ℕ}
    (hs : s.Prime) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hsa : s ≠ a) (hsb : s ≠ b) (htotal : s + a + b = n) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      p + q + r = n := by
  by_cases h : s < a
  · exact ⟨s, a, b, hs, ha, hb, h, hab, htotal⟩
  by_cases h' : s < b
  · exact ⟨a, s, b, ha, hs, hb, by omega, h', by omega⟩
  · exact ⟨a, b, s, ha, hb, hs, hab, by omega, by omega⟩

/-- For an odd total choose 3, 5 or 7 so that repeating the chosen prime
would leave a multiple of 3 greater than 3. -/
lemma choosePrime (n : ℕ) :
    ∃ s : ℕ, s.Prime ∧ s ≤ 7 ∧ s % 2 = 1 ∧ (n - 2 * s) % 3 = 0 := by
  by_cases h0 : n % 3 = 0
  · exact ⟨3, Nat.prime_three, by decide, by decide, by omega⟩
  by_cases h1 : n % 3 = 1
  · exact ⟨5, Nat.prime_five, by decide, by decide, by omega⟩
  · exact ⟨7, Nat.prime_seven, by decide, by decide, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a124867_R1.H2 := by
  intro goldbach diagonal n _ hn
  have pair := distinctPair goldbach diagonal
  by_cases heven : n % 2 = 0
  · obtain ⟨a, b, ha, hb, hab, hsum⟩ := pair (n - 2) (by omega) (by omega)
    have ha2 : a ≠ 2 := by
      intro h
      have hb2 : b ≠ 2 := by omega
      have hodd := hb.eq_two_or_odd.resolve_left hb2
      omega
    exact addDistinctPrime Nat.prime_two ha hb hab (Ne.symm ha2) (by omega) (by omega)
  · obtain ⟨s, hs, hsBound, hsOdd, hsMod⟩ := choosePrime n
    obtain ⟨a, b, ha, hb, hab, hsum⟩ := pair (n - s) (by omega) (by omega)
    have notPrime : ¬ (n - 2 * s).Prime := by
      intro h
      have hd : 3 ∣ n - 2 * s := Nat.dvd_iff_mod_eq_zero.mpr hsMod
      have heq := (h.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hd
      omega
    have hsa : s ≠ a := by
      intro h
      exact notPrime (by rwa [show n - 2 * s = b by omega])
    have hsb : s ≠ b := by
      intro h
      exact notPrime (by rwa [show n - 2 * s = a by omega])
    exact addDistinctPrime hs ha hb hab hsa hsb (by omega)

end OMA.R_oeis_a124867_R1_H2_R1
