import OMAReductions.R_oeis_a124867_R1

/-!
For odd totals, choose a small prime so the even remainder is a multiple
of four, while repeating the chosen prime would leave a multiple of three
or five. A Goldbach pair for a large multiple of four is automatically
distinct. The distinct-pair hypothesis is therefore needed only for
remainders congruent to two modulo four arising from even totals.
-/

namespace OMA.R_oeis_a124867_R1_H2_R1

/-- Ordinary binary Goldbach for sufficiently large multiples of four. -/
def H1 : Prop :=
  ∀ m : ℕ, 1012 ≤ m → m % 4 = 0 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

/-- Distinct binary Goldbach for the other even residue class. -/
def H2 : Prop :=
  ∀ m : ℕ, 1016 ≤ m → m % 4 = 2 →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = m

theorem multipleOfFourPair (goldbach : H1) (m : ℕ)
    (hm : 1012 ≤ m) (hmod : m % 4 = 0) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = m := by
  obtain ⟨p, q, hp, hq, hsum⟩ := goldbach m hm hmod
  rcases lt_trichotomy p q with lt | eq | gt
  · exact ⟨p, q, hp, hq, lt, hsum⟩
  · subst q
    rcases hp.eq_two_or_odd with two | odd <;> omega
  · exact ⟨q, p, hq, hp, gt, by omega⟩

private theorem addDistinctPrime {n s a b : ℕ}
    (hs : s.Prime) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hsa : s ≠ a) (hsb : s ≠ b) (htotal : s + a + b = n) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      p + q + r = n := by
  by_cases h : s < a
  · exact ⟨s, a, b, hs, ha, hb, h, hab, htotal⟩
  by_cases h' : s < b
  · exact ⟨a, s, b, ha, hs, hb, by omega, h', by omega⟩
  · exact ⟨a, b, s, ha, hb, hs, hab, by omega, by omega⟩

set_option maxRecDepth 12000 in
private theorem residuePrime :
    ∀ v : Fin 60, v.val % 2 = 1 →
      ∃ s : Fin 42, s.val.Prime ∧ s.val % 4 = v.val % 4 ∧
        (v.val % 3 = (2 * s.val) % 3 ∨ v.val % 5 = (2 * s.val) % 5) := by
  decide +kernel

private theorem choosePrime (n : ℕ) (hodd : n % 2 = 1) :
    ∃ s : ℕ, s.Prime ∧ s ≤ 41 ∧ s % 4 = n % 4 ∧
      (n % 3 = (2 * s) % 3 ∨ n % 5 = (2 * s) % 5) := by
  let v : Fin 60 := ⟨n % 60, Nat.mod_lt _ (by decide)⟩
  have hv : v.val % 2 = 1 := by dsimp [v]; omega
  obtain ⟨s, hs, hs4, hs35⟩ := residuePrime v hv
  refine ⟨s.val, hs, by omega, ?_, ?_⟩
  · dsimp [v] at hs4
    omega
  · dsimp [v] at hs35
    omega

private theorem initialOdd :
    ∀ i : Fin 17,
      let p : ℕ := (![7, 5, 7, 13, 5, 5, 7, 11, 11, 13, 5, 5, 7, 11, 5, 7, 17] :
        Fin 17 → ℕ) i
      let q := 1019 + 2 * i.val - 3 - p
      p.Prime ∧ q.Prime ∧ 3 < p ∧ p < q ∧ 3 + p + q = 1019 + 2 * i.val := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a124867_R1.H2 := by
  intro goldbach distinct n _ hn
  by_cases heven : n % 2 = 0
  · have pair : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = n - 2 := by
      by_cases hm : (n - 2) % 4 = 0
      · exact multipleOfFourPair goldbach (n - 2) (by omega) hm
      · exact distinct (n - 2) (by omega) (by omega)
    obtain ⟨a, b, ha, hb, hab, hsum⟩ := pair
    have ha2 : a ≠ 2 := by
      intro eq
      have hb2 : b ≠ 2 := by omega
      have hodd := hb.eq_two_or_odd.resolve_left hb2
      omega
    exact addDistinctPrime Nat.prime_two ha hb hab (Ne.symm ha2) (by omega) (by omega)
  · by_cases small : n ≤ 1052
    · let i : Fin 17 := ⟨(n - 1019) / 2, by omega⟩
      have hni : 1019 + 2 * i.val = n := by dsimp [i]; omega
      obtain ⟨hp, hq, hp3, hpq, hsum⟩ := initialOdd i
      exact ⟨3, _, _, Nat.prime_three, hp, hq, hp3, hpq, hsum.trans hni⟩
    · obtain ⟨s, hs, hs41, hs4, hs35⟩ := choosePrime n (by omega)
      obtain ⟨a, b, ha, hb, hab, hsum⟩ :=
        multipleOfFourPair goldbach (n - s) (by omega) (by omega)
      have notPrime : ¬ (n - 2 * s).Prime := by
        intro h
        rcases hs35 with h3 | h5
        · have hd : 3 ∣ n - 2 * s := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          have heq := (h.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hd
          omega
        · have hd : 5 ∣ n - 2 * s := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          have heq := (h.dvd_iff_eq (by decide : (5 : ℕ) ≠ 1)).mp hd
          omega
      have hsa : s ≠ a := by
        intro h
        exact notPrime (by rwa [show n - 2 * s = b by omega])
      have hsb : s ≠ b := by
        intro h
        exact notPrime (by rwa [show n - 2 * s = a by omega])
      exact addDistinctPrime hs ha hb hab hsa hsb (by omega)

end OMA.R_oeis_a124867_R1_H2_R1
