import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Consecutive reduced quotients cannot repeat near the bound

Remove the gcd of the two scaling factors. The crossed gcd identity then
forces the larger quotient to be coprime to each normalized scale. Each
scale consequently divides the smaller quotient. The two scales are
coprime, so their product divides that quotient, which contradicts one
of the crossed ratio bounds.
-/

namespace OMA.GrahamClosePrime

open OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 (cross_gcd)

private theorem scale_le_cross_gcd {n t g : ℕ} (hn : 0 < n) (ht : t < n)
    (hbound : (n - 1) * t < n * g) : t ≤ g := by
  by_contra! hgt
  have hm := Nat.mul_le_mul_left (n - 1) (Nat.succ_le_of_lt hgt)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one] at hm hbound
  nlinarith only [hm, hbound, ht, hgt]

private theorem no_normalized_repeat {n u v : ℕ} (hn : 5 ≤ n)
    (hu : 0 < u) (huv : u < v) (hv : v < n) (hcop : u.Coprime v)
    (hlargeU : (n - 1) * u < n * ((n - 1) * u).gcd ((n - 2) * v))
    (hlargeV : (n - 1) * v < n * ((n - 1) * v).gcd ((n - 2) * u))
    (hsmallV : (n - 2) * v < n * ((n - 1) * u).gcd ((n - 2) * v)) : False := by
  let a := n - 1
  let b := n - 2
  let x := u.gcd b
  let y := u.gcd a
  let X := v.gcd b
  let Y := v.gcd a
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hv0 : 0 < v := hu.trans huv
  have hab : a.Coprime b := by
    rw [show a = b + 1 by dsimp [a,b]; omega, Nat.coprime_self_add_left]
    simp
  have hcross : (a * u).gcd (b * v) = Y * x := cross_gcd ha hb hu hv0 hab hcop
  have hcross' : (a * v).gcd (b * u) = y * X := cross_gcd ha hb hv0 hu hab hcop.symm
  have hU : u ≤ Y * x := by
    rw [← hcross]
    exact scale_le_cross_gcd (by omega) (huv.trans hv) hlargeU
  have hV : v ≤ y * X := by
    rw [← hcross']
    exact scale_le_cross_gcd (by omega) hv hlargeV
  have hxu : x * y ∣ u :=
    (hab.symm.gcd_both u u).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left u b) (Nat.gcd_dvd_left u a)
  have hXv : X * Y ∣ v :=
    (hab.symm.gcd_both v v).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left v b) (Nat.gcd_dvd_left v a)
  have hleU : x * y ≤ u := Nat.le_of_dvd hu hxu
  have hleV : X * Y ≤ v := Nat.le_of_dvd hv0 hXv
  have hpieces : (Y * x) * (y * X) ≤ u * v := by
    calc
      (Y * x) * (y * X) = (x * y) * (X * Y) := by ac_rfl
      _ ≤ u * v := Nat.mul_le_mul hleU hleV
  have hUeq : Y * x = u := by
    by_contra hne
    have H := (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hU (Ne.symm hne)) hv0).trans_le
      (Nat.mul_le_mul_left (Y * x) hV)
    exact H.not_ge hpieces
  have hVeq : y * X = v := by
    by_contra hne
    have hlt : u * v < u * (y * X) :=
      Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hV (Ne.symm hne)) hu
    exact (hlt.trans_le (Nat.mul_le_mul_right (y * X) hU)).not_ge hpieces
  have hxpos : 0 < x := Nat.gcd_pos_of_pos_left _ hu
  have hXpos : 0 < X := Nat.gcd_pos_of_pos_left _ hv0
  have hyn : y = Y := by
    have h₁ : x * y ≤ x * Y := by simpa [← hUeq, Nat.mul_comm] using hleU
    have h₂ : X * Y ≤ X * y := by simpa [← hVeq, Nat.mul_comm] using hleV
    exact le_antisymm (Nat.le_of_mul_le_mul_left h₁ hxpos) (Nat.le_of_mul_le_mul_left h₂ hXpos)
  have hy1 : y = 1 := by
    have hdivV : y ∣ v := hyn ▸ Nat.gcd_dvd_left v a
    have hdiv := Nat.dvd_gcd (Nat.gcd_dvd_left u a) hdivV
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ hdiv)
  have hY1 : Y = 1 := hyn.symm.trans hy1
  have hxb : u ∣ b := by
    have hxu' : x = u := by simpa [hY1] using hUeq
    exact hxu' ▸ Nat.gcd_dvd_right u b
  have hXb : v ∣ b := by
    have hXv' : X = v := by simpa [hy1] using hVeq
    exact hXv' ▸ Nat.gcd_dvd_right v b
  have hdb : u * v ≤ b := Nat.le_of_dvd hb (hcop.mul_dvd_of_dvd_of_dvd hxb hXb)
  have hu2 : 2 * u ≤ b := calc
    2 * u = u * 2 := Nat.mul_comm _ _
    _ ≤ u * v := Nat.mul_le_mul_left _ (by omega)
    _ ≤ b := hdb
  have hlarge : n * u ≤ b * v := calc
    n * u = b * u + 2 * u := by rw [show n = b + 2 by dsimp [b]; omega, Nat.add_mul]
    _ ≤ b * u + b := Nat.add_le_add_left hu2 _
    _ = b * (u + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ b * v := Nat.mul_le_mul_left b (Nat.succ_le_of_lt huv)
  have hsmall : b * v < n * u := by
    change b * v < n * (a * u).gcd (b * v) at hsmallV
    simpa only [hcross, hUeq] using hsmallV
  exact hsmall.not_ge hlarge

theorem no_close_dilation (A : Finset ℕ) (hn : 5 ≤ A.card)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hne : d ≠ e)
    (hdx : d * (A.card - 2) ∈ A) (hdy : d * (A.card - 1) ∈ A)
    (hex : e * (A.card - 2) ∈ A) (hey : e * (A.card - 1) ∈ A) :
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ) := by
  by_contra hbad
  obtain ⟨u, v, hu, huv, hv, hcop, hau, hbv, hav, _⟩ :=
    OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.normalized_crossed_bounds A hbad hd he hne hdx hdy hex hey
  exact no_normalized_repeat hn hu huv hv hcop hau hav hbv

end OMA.GrahamClosePrime

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A d e hn hd he hne hdx hdy hex hey
  exact OMA.GrahamClosePrime.no_close_dilation A hn hd he hne hdx hdy hex hey
