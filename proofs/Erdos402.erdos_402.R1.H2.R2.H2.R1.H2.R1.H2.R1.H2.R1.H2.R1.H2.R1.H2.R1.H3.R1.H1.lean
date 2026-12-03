import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Exact divisor tests for a repeated complementary pair

A repeat would give two coprime normalized scales. In each quotient, the
two scale factors are coprime divisors, and their ratio must lie within
the crossed bound. Excluding all such distinct divisors forces both
normalized scales to equal one.
-/

namespace OMA.GrahamExactDivisors

private theorem trivial_components {n z u v : ℕ} (hz : 0 < z)
    (hu : u ∣ z) (hv : v ∣ z) (hcop : u.Coprime v) (h₁ : z * u < n * v)
    (h₂ : z * v < n * u)
    (hcheck : ∀ x ∈ z.divisors, ∀ y ∈ z.divisors, x < y → x.Coprime y → n * x ≤ z * y) :
    u = 1 ∧ v = 1 := by
  have hu' := Nat.mem_divisors.mpr ⟨hu, hz.ne'⟩
  have hv' := Nat.mem_divisors.mpr ⟨hv, hz.ne'⟩
  rcases lt_trichotomy u v with h | rfl | h
  · exact (h₂.not_ge (hcheck u hu' v hv' h hcop)).elim
  · have h : u = 1 := by simpa using hcop.gcd_eq_one
    exact ⟨h, h⟩
  · exact (h₁.not_ge (hcheck v hv' u hu' h hcop.symm)).elim

end OMA.GrahamExactDivisors

open OMA.GrahamExactDivisors in
theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro A a b d e ha hb hab hlarge hd he hne hdb hda heb hea hA hB
  by_contra hbad
  obtain ⟨u, v, hu, huv, _, hcop, hau, hbv, hav, hbu⟩ :=
    OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.normalized_crossed_bounds A hbad hd he hne hdb hda heb hea
  have hv : 0 < v := hu.trans huv
  have crossU : a*u < (a*u).gcd (b*v)*A.card ∧ b*v < (a*u).gcd (b*v)*A.card := by
    simpa [Nat.mul_comm A.card] using And.intro hau hbv
  have crossV : a*v < (a*v).gcd (b*u)*A.card ∧ b*u < (a*v).gcd (b*u)*A.card := by
    simpa [Nat.mul_comm A.card] using And.intro hav hbu
  obtain ⟨hU, hV, haUV, haVU, hbUV, hbVU⟩ := OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.coprime_pair_factors
    ha hb hu hv hab hcop hlarge crossU crossV
  obtain ⟨hUa, hVa⟩ := trivial_components ha (Nat.gcd_dvd_right u a) (Nat.gcd_dvd_right v a)
    (hcop.of_dvd_left (Nat.gcd_dvd_left u a) |>.of_dvd_right (Nat.gcd_dvd_left v a))
    haUV haVU hA
  obtain ⟨hUb, hVb⟩ := trivial_components hb (Nat.gcd_dvd_right u b) (Nat.gcd_dvd_right v b)
    (hcop.of_dvd_left (Nat.gcd_dvd_left u b) |>.of_dvd_right (Nat.gcd_dvd_left v b))
    hbUV hbVU hB
  simp [hUa, hVa, hUb, hVb] at hU hV
  omega
