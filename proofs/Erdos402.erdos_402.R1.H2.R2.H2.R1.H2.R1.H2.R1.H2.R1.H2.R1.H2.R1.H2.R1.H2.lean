import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# No repeats when both reduced quotients are close to the cardinality

Coprime divisors of a reduced quotient cannot be close enough to satisfy the
crossed bounds. The proof applies the divisor factorization of Lemma 2.3
of Balasubramanian and Soundararajan to a near-prime window.
-/

namespace OMA.GrahamNearPrime

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 (cross_gcd)

-- The factorization argument is adapted from @retiredrats'
-- Erdős 402 equality reduction (Apache 2.0).
private theorem crossed_component_bounds {a b n u v X Y Z X' Y' Z' : ℕ}
    (hU : u = X * Y * Z) (hV : v = X' * Y' * Z')
    (hG : (a * u).gcd (b * v) = X' * Y)
    (h : a * u < (a * u).gcd (b * v) * n ∧
      b * v < (a * u).gcd (b * v) * n) :
    a * X * Z < n * X' ∧ b * Y' * Z' < n * Y := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := Y)
    calc
      a * X * Z * Y = a * u := by rw [hU]; ac_rfl
      _ < (a * u).gcd (b * v) * n := h.1
      _ = n * X' * Y := by rw [hG]; ac_rfl
  · apply Nat.lt_of_mul_lt_mul_right (a := X')
    calc
      b * Y' * Z' * X' = b * v := by rw [hV]; ac_rfl
      _ < (a * u).gcd (b * v) * n := h.2
      _ = n * Y * X' := by rw [hG]; ac_rfl

/-- Lemma 2.3 in integral form. The quotient factors left after taking the
two gcds must be 1, since their product costs more than the squared budget
as soon as it reaches 2. -/
private theorem coprime_pair_factors {a b n u v : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hab : a.Coprime b) (huv : u.Coprime v) (hlarge : n ^ 2 < 2 * a ^ 2)
    (h : a * u < (a * u).gcd (b * v) * n ∧
      b * v < (a * u).gcd (b * v) * n)
    (h' : a * v < (a * v).gcd (b * u) * n ∧
      b * u < (a * v).gcd (b * u) * n) :
    u = u.gcd a * u.gcd b ∧ v = v.gcd a * v.gcd b ∧
    a * u.gcd a < n * v.gcd a ∧ a * v.gcd a < n * u.gcd a ∧
    b * u.gcd b < n * v.gcd b ∧ b * v.gcd b < n * u.gcd b := by
  let X := u.gcd a
  let Y := u.gcd b
  let X' := v.gcd a
  let Y' := v.gcd b
  have hX : 0 < X := Nat.gcd_pos_of_pos_left _ hu
  have hX' : 0 < X' := Nat.gcd_pos_of_pos_left _ hv
  obtain ⟨Z, hU⟩ : X * Y ∣ u :=
    (hab.gcd_both u u).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left u a) (Nat.gcd_dvd_left u b)
  obtain ⟨Z', hV⟩ : X' * Y' ∣ v :=
    (hab.gcd_both v v).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left v a) (Nat.gcd_dvd_left v b)
  have hZ : 0 < Z := by
    by_contra! h0
    have he := Nat.eq_zero_of_le_zero h0
    rw [hU, he, Nat.mul_zero] at hu
    omega
  have hZ' : 0 < Z' := by
    by_contra! h0
    have he := Nat.eq_zero_of_le_zero h0
    rw [hV, he, Nat.mul_zero] at hv
    omega
  obtain ⟨hAX, hBY'⟩ := crossed_component_bounds hU hV (cross_gcd ha hb hu hv hab huv) h
  obtain ⟨hAX', hBY⟩ := crossed_component_bounds hV hU (cross_gcd ha hb hv hu hab huv.symm) h'
  have hCost : a ^ 2 * (Z * Z') ≤ n ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hX hX')
    calc
      a ^ 2 * (Z * Z') * (X * X') = (a * X * Z) * (a * X' * Z') := by ring
      _ ≤ (n * X') * (n * X) := Nat.mul_le_mul hAX.le hAX'.le
      _ = n ^ 2 * (X * X') := by ring
  have hProduct : Z * Z' = 1 := by
    have hpos := Nat.mul_pos hZ hZ'
    by_contra hne
    have htwo : 2 ≤ Z * Z' := by omega
    have hmul := Nat.mul_le_mul_left (a ^ 2) htwo
    have hh : 2 * a ^ 2 ≤ n ^ 2 := (by simpa [Nat.mul_comm] using hmul.trans hCost)
    omega
  have hZOne : Z = 1 := Nat.dvd_one.mp ⟨Z', hProduct.symm⟩
  have hZ'One : Z' = 1 := Nat.dvd_one.mp ⟨Z, by simpa [Nat.mul_comm] using hProduct.symm⟩
  subst Z
  subst Z'
  simp only [Nat.mul_one] at hU hV hAX hAX' hBY hBY'
  exact ⟨hU, hV, hAX, hAX', hBY, hBY'⟩


private theorem fixed_component {n a x y k : ℕ} (ha : 0 < a) (hk : 2 ≤ k)
    (hgap : n ≤ a + k) (hbudget : k * (k - 2) ≤ a)
    (hdx : x ∣ a) (hdy : y ∣ a) (hcop : x.Coprime y)
    (hxy : a * x < n * y) (hyx : a * y < n * x) : x = 1 ∧ y = 1 := by
  have impossible {u v : ℕ} (hlt : u < v) (hdu : u ∣ a) (hdv : v ∣ a)
      (hc : u.Coprime v) (hcross : a * v < n * u) : False := by
    have hc' : a * (u + 1) < (a + k) * u :=
      (Nat.mul_le_mul_left a (Nat.succ_le_of_lt hlt)).trans_lt
        (hcross.trans_le (Nat.mul_le_mul_right u hgap))
    have hlt' : a < k * u := by nlinarith only [hc']
    have hsize : k ≤ v := by
      by_contra! hsmall
      have hle : u ≤ k - 2 := by omega
      exact hlt'.not_ge ((Nat.mul_le_mul_left k hle).trans hbudget)
    have hprod : u * v ≤ a := Nat.le_of_dvd ha (hc.mul_dvd_of_dvd_of_dvd hdu hdv)
    have hmul : k * u ≤ u * v := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left u hsize
    exact hlt'.not_ge (hmul.trans hprod)
  rcases lt_trichotomy x y with h | rfl | h
  · exact (impossible h hdx hdy hcop hyx).elim
  · have h : x = 1 := by simpa using hcop.gcd_eq_one
    exact ⟨h, h⟩
  · exact (impossible h hdy hdx hcop.symm hxy).elim

end OMA.GrahamNearPrime

open OMA.GrahamNearPrime in
theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro A a b d e k hk hkbudget hb hba haN hgap hab hlarge hd he hne hdb hda heb hea
  by_contra hbad
  obtain ⟨u, v, hu, huv, _, hcop, hau, hbv, hav, hbu⟩ :=
    OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.normalized_crossed_bounds A hbad hd he hne hdb hda heb hea
  have ha : 0 < a := hb.trans hba
  have hv : 0 < v := hu.trans huv
  have crossU : a*u < (a*u).gcd (b*v)*A.card ∧ b*v < (a*u).gcd (b*v)*A.card := by
    simpa [Nat.mul_comm A.card] using And.intro hau hbv
  have crossV : a*v < (a*v).gcd (b*u)*A.card ∧ b*u < (a*v).gcd (b*u)*A.card := by
    simpa [Nat.mul_comm A.card] using And.intro hav hbu
  obtain ⟨hU, hV, haUV, haVU, hbUV, hbVU⟩ := coprime_pair_factors ha hb hu hv hab hcop hlarge
    crossU crossV
  have hkbudget' : k * (k - 2) ≤ b := by
    have hh : k - 1 = (k - 2) + 1 := by omega
    rw [hh, Nat.mul_add, Nat.mul_one] at hkbudget
    omega
  obtain ⟨hUa, hVa⟩ := fixed_component ha hk (hgap.trans (Nat.add_le_add_right hba.le _))
    (hkbudget'.trans hba.le) (Nat.gcd_dvd_right u a) (Nat.gcd_dvd_right v a)
    (hcop.of_dvd_left (Nat.gcd_dvd_left u a) |>.of_dvd_right (Nat.gcd_dvd_left v a))
    haUV haVU
  obtain ⟨hUb, hVb⟩ := fixed_component hb hk hgap hkbudget'
    (Nat.gcd_dvd_right u b) (Nat.gcd_dvd_right v b)
    (hcop.of_dvd_left (Nat.gcd_dvd_left u b) |>.of_dvd_right (Nat.gcd_dvd_left v b))
    hbUV hbVU
  simp [hUa, hVa, hUb, hVb] at hU hV
  omega
