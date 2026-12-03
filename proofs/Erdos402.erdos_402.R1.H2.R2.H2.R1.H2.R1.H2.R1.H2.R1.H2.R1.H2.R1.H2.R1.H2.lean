import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# No repeats when both reduced quotients are close to the cardinality

Coprime divisors of a reduced quotient cannot be close enough to satisfy the
crossed bounds. The proof applies the divisor factorization of Lemma 2.3
of Balasubramanian and Soundararajan to a near-prime window.
-/

namespace OMA.GrahamNearPrime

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
  obtain ⟨hU, hV, haUV, haVU, hbUV, hbVU⟩ := OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.coprime_pair_factors ha hb hu hv hab hcop hlarge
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
