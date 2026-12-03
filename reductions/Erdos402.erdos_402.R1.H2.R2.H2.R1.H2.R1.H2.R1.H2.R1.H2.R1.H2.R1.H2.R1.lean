import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @MasonEAX1337

/-!
# A prime three below twice the cardinality

The complementary-pair count forces two scaled copies of the consecutive
quotients `A.card - 2` and `A.card - 1` when `2 * A.card - 3` is prime.
This step rules out such a repeat under the counterexample bounds. A second
step treats a wider prime window by bounding the divisors of both quotients.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ) (d e : ℕ), 5 ≤ A.card → 0 < d → 0 < e → d ≠ e →
    d * (A.card - 2) ∈ A → d * (A.card - 1) ∈ A →
    e * (A.card - 2) ∈ A → e * (A.card - 1) ∈ A →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

def H2 : Prop :=
  ∀ (A : Finset ℕ) (a b d e k : ℕ), 2 ≤ k → k * (k - 1) ≤ A.card →
    0 < b → b < a → a < A.card → A.card ≤ b + k → a.Coprime b →
    A.card ^ 2 < 2 * a ^ 2 → 0 < d → 0 < e → d ≠ e →
    d * b ∈ A → d * a ∈ A → e * b ∈ A → e * a ∈ A →
    ∃ x ∈ A, ∃ y ∈ A, (x.gcd y : ℚ) ≤ (x / A.card : ℚ)

def H3 : Prop :=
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
    ¬(2 * A.card - 3).Prime →
    (12 ≤ A.card → ¬(2 * A.card - 5).Prime) →
    (∀ p k : ℕ, p.Prime → A.card ≤ p → p < 2 * A.card →
      2 ≤ k → k * (k - 1) ≤ A.card → 2 * A.card ≤ p + k + 1 → False) →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

-- The crossed gcd identity is adapted from @retiredrats' merged
-- Erdős 402 equality reduction, which credits commit 129ae869e.
private theorem gcd_exponent {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (q : ℕ) :
    (a.gcd b).factorization q = min (a.factorization q) (b.factorization q) := by
  rw [Nat.factorization_gcd ha hb, Finsupp.inf_apply]

/-- With the two row-wise coprimality conditions, a common prime factor of
the crossed products must come from one of the two crossed pairs. -/
theorem cross_gcd {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hab : a.Coprime b) (huv : u.Coprime v) :
    (a * u).gcd (b * v) = v.gcd a * u.gcd b := by
  apply Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hu)).ne'
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left a hv) (Nat.gcd_pos_of_pos_left b hu)).ne'
  intro q
  have hAB : min (a.factorization q) (b.factorization q) = 0 := by
    rw [← gcd_exponent ha.ne' hb.ne', hab.gcd_eq_one]
    simp
  have hUV : min (u.factorization q) (v.factorization q) = 0 := by
    rw [← gcd_exponent hu.ne' hv.ne', huv.gcd_eq_one]
    simp
  rw [gcd_exponent (Nat.mul_pos ha hu).ne' (Nat.mul_pos hb hv).ne',
    Nat.factorization_mul ha.ne' hu.ne', Nat.factorization_mul hb.ne' hv.ne',
    Nat.factorization_mul (Nat.gcd_pos_of_pos_left a hv).ne'
      (Nat.gcd_pos_of_pos_left b hu).ne']
  simp only [Finsupp.add_apply, gcd_exponent hv.ne' ha.ne', gcd_exponent hu.ne' hb.ne']
  omega

theorem normalized_crossed_bounds (A : Finset ℕ) {a b d e : ℕ}
    (hbad : ¬ ∃ x ∈ A, ∃ y ∈ A, (x.gcd y : ℚ) ≤ (x / A.card : ℚ))
    (hd : 0 < d) (he : 0 < e) (hne : d ≠ e)
    (hdx : d * b ∈ A) (hdy : d * a ∈ A) (hex : e * b ∈ A) (hey : e * a ∈ A) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ v < A.card ∧ u.Coprime v ∧
      a * u < A.card * (a * u).gcd (b * v) ∧ b * v < A.card * (a * u).gcd (b * v) ∧
      a * v < A.card * (a * v).gcd (b * u) ∧ b * u < A.card * (a * v).gcd (b * u) := by
  have hnpos : 0 < (A.card : ℚ) := by exact_mod_cast (Finset.card_pos.mpr ⟨_, hdx⟩)
  have bound {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : a < A.card * a.gcd b := by
    have hlt : (a / A.card : ℚ) < a.gcd b := by
      exact lt_of_not_ge (fun h => hbad ⟨a, ha, b, hb, h⟩)
    have h := (div_lt_iff₀ hnpos).mp hlt
    exact_mod_cast (by simpa [mul_comm] using h : (a : ℚ) < (A.card : ℚ) * (a.gcd b : ℚ))
  have ordered {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hlt : d < e)
      (hdx : d * b ∈ A) (hdy : d * a ∈ A)
      (hex : e * b ∈ A) (hey : e * a ∈ A) : ∃ u v : ℕ, 0 < u ∧ u < v ∧ v < A.card ∧ u.Coprime v ∧
      a * u < A.card * (a * u).gcd (b * v) ∧ b * v < A.card * (a * u).gcd (b * v) ∧
      a * v < A.card * (a * v).gcd (b * u) ∧ b * u < A.card * (a * v).gcd (b * u) := by
    let g := d.gcd e
    let u := d / g
    let v := e / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
    have hgu : g * u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
    have hgv : g * v = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
    have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)) hg
    have huv : u < v := Nat.lt_of_mul_lt_mul_left (by rwa [hgu, hgv])
    have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
    have normalize {s t : ℕ} (hs : g * s ∈ A) (ht : g * t ∈ A) :
        s < A.card * s.gcd t := by
      have h := bound hs ht
      rw [Nat.gcd_mul_left] at h
      exact Nat.lt_of_mul_lt_mul_left (by simpa [Nat.mul_left_comm] using h : g * s < g * (A.card * s.gcd t))
    have hdu : g * (a * u) ∈ A := by simpa only [Nat.mul_left_comm g a, hgu, Nat.mul_comm a d] using hdy
    have hdl : g * (b * u) ∈ A := by simpa only [Nat.mul_left_comm g b, hgu, Nat.mul_comm b d] using hdx
    have heu : g * (a * v) ∈ A := by simpa only [Nat.mul_left_comm g a, hgv, Nat.mul_comm a e] using hey
    have hel : g * (b * v) ∈ A := by simpa only [Nat.mul_left_comm g b, hgv, Nat.mul_comm b e] using hex
    have hv : v < A.card := by
      have h := bound hex hdx
      change e * b < A.card * (e * b).gcd (d * b) at h
      rw [Nat.gcd_mul_right, Nat.gcd_comm e d] at h
      have h' : v * (g * b) < A.card * (g * b) := by
        simpa only [← Nat.mul_assoc, Nat.mul_comm v g, hgv] using h
      exact Nat.lt_of_mul_lt_mul_right h'
    refine ⟨u, v, hu, huv, hv, hcop, normalize hdu hel, ?_, normalize heu hdl, ?_⟩
    · rw [Nat.gcd_comm]
      exact normalize hel hdu
    · rw [Nat.gcd_comm]
      exact normalize hdl heu
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ordered hd he hlt hdx hdy hex hey
  · exact ordered he hd hlt hex hey hdx hdy

private theorem window_square {n p k : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k)
    (hbudget : k * (k - 1) ≤ n) (hgap : 2 * n ≤ p + k + 1) :
    n ^ 2 < 2 * (p / 2 + 1) ^ 2 := by
  have htwok : 2 * k ≤ n := by
    by_cases hlarge : 3 ≤ k
    · calc
        2 * k = k * 2 := Nat.mul_comm _ _
        _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
        _ ≤ n := hbudget
    · omega
  have hscaled : 3 * n ≤ 4 * (p / 2 + 1) := by omega
  have hsquared := Nat.pow_le_pow_left hscaled 2
  have hn2 : 0 < n ^ 2 := pow_pos (by omega) _
  nlinarith only [hsquared, hn2]

theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hclose hgeneral hremaining A hzero hne hnorm hsmooth hfactors hbox hresidues heven hPair hcount hprev
  have hn : 5 ≤ A.card := by
    obtain ⟨p, q, r, s, t, hprime, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨a, ha, hpa⟩, _, _, _, _⟩ := hfactors
    have hsmall := hsmooth a ha p hprime hpa
    have htwo := hprime.two_le
    omega
  by_cases hp : (2 * A.card - 3).Prime
  · obtain ⟨x, y, d, e, hx, hxy, hy, hsum, hd, he, hde, hdx, hdy, hex, hey⟩ :=
      (hcount (2 * A.card - 3) hp (by omega) (by omega)).2
    have hx' : x = A.card - 2 := by omega
    have hy' : y = A.card - 1 := by omega
    subst x
    subst y
    exact hclose A d e hn hd he hde hdx hdy hex hey
  · by_cases hnear : ∃ p k : ℕ, p.Prime ∧ A.card ≤ p ∧ p < 2 * A.card ∧
        2 ≤ k ∧ k * (k - 1) ≤ A.card ∧ 2 * A.card ≤ p + k + 1
    · obtain ⟨p, k, hprime, hlo, hhi, hk, hbudget, hgap⟩ := hnear
      have hsq := window_square hn hk hbudget hgap
      obtain ⟨x, y, d, e, hx, hxy, hy, hsum, hd, he, hde, hdx, hdy, hex, hey⟩ :=
        (hcount p hprime hlo hhi).2
      have hcop : y.Coprime x := by
        have hg : y.gcd x ∣ p :=
          hsum ▸ Nat.dvd_add (Nat.gcd_dvd_right y x) (Nat.gcd_dvd_left y x)
        rcases (Nat.dvd_prime hprime).mp hg with h | h
        · exact h
        · have hle := Nat.gcd_le_right y hx
          omega
      have hsquare : A.card ^ 2 < 2 * y ^ 2 :=
        hsq.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _))
      exact hgeneral A y x d e k hk hbudget hx hxy hy (by omega)
        hcop hsquare hd he hde hdx hdy hex hey
    · have hnoFive (hn : 12 ≤ A.card) : ¬(2 * A.card - 5).Prime := by
        intro hprime
        exact hnear ⟨2 * A.card - 5, 4, hprime, by omega, by omega, by decide,
          by omega, by omega⟩
      exact hremaining A hzero hne hnorm hsmooth hfactors hbox hresidues heven hPair hcount hprev hp
        hnoFive (fun p k hprime hlo hhi hk hbudget hgap =>
          hnear ⟨p, k, hprime, hlo, hhi, hk, hbudget, hgap⟩)

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
