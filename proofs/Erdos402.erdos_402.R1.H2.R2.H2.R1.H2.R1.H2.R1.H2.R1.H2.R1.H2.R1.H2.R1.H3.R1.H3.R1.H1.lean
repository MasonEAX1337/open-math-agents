import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# The crossed divisor deficit

The two normalized scales split into coprime divisors of the reduced
quotients. In the larger prime window, any unequal component pair
consists of consecutive divisors whose product is the whole quotient.
-/

namespace OMA.GrahamTightCrossed

/-- The deficit bounds the cofactor times the squared gap of the two divisors. -/
private theorem deficit_product {n q u v : ℕ} (hq : 0 < q) (huv : u < v)
    (hu : u ∣ q) (hv : v ∣ q) (hc : u.Coprime v) (hclose : q * v < n * u) :
    ∃ c : ℕ, 0 < c ∧ q = u * v * c ∧ c * q * (v - u)^2 < (n - q)^2 := by
  obtain ⟨c, hqc⟩ := hc.mul_dvd_of_dvd_of_dvd hu hv
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hu hq
  have hv0 : 0 < v := hu0.trans huv
  have hc0 : 0 < c := by
    contrapose! hq
    have : c = 0 := by omega
    simp [hqc, this]
  have hcancel : (v * v * c) * u < n * u := by
    calc
      (v * v * c) * u = q * v := by rw [hqc]; ring
      _ < n * u := hclose
  have hnv : v * v * c < n := Nat.lt_of_mul_lt_mul_right hcancel
  have hg : 0 < v - u := by omega
  have hadd : q + c * v * (v - u) = v * v * c := by
    rw [hqc]
    calc
      u * v * c + c * v * (v - u) = c * v * (u + (v - u)) := by ring
      _ = v * v * c := by rw [Nat.add_sub_of_le huv.le]; ring
  have hdef : c * v * (v - u) < n - q := by omega
  have hqLt : q < v * v * c := by
    have : 0 < c * v * (v - u) := by positivity
    omega
  have hsq₁ : c * q * (v - u)^2 < (c * v * (v - u))^2 := by
    calc
      c * q * (v - u)^2 < c * (v * v * c) * (v - u)^2 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hqLt hc0) (by positivity)
      _ = (c * v * (v - u))^2 := by ring
  exact ⟨c, hc0, hqc, hsq₁.trans (Nat.pow_lt_pow_left hdef (by decide))⟩

/-- Near the endpoint a close pair forces an exact product of consecutive integers. -/
private theorem consecutive_of_tight {n q u v : ℕ} (hq : 0 < q) (huv : u < v)
    (hu : u ∣ q) (hv : v ∣ q) (hc : u.Coprime v) (hclose : q * v < n * u)
    (htight : (n - q)^2 ≤ 2 * q) :
    q = u * (u + 1) ∧ v = u + 1 := by
  obtain ⟨c, hc0, hqc, hbound⟩ := deficit_product hq huv hu hv hc hclose
  have hg : 1 ≤ v - u := by omega
  have hg₂ : 1 ≤ (v - u)^2 := (show 0 < (v - u)^2 by positivity)
  have hcg : c * (v - u)^2 < 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    calc
      c * (v - u)^2 * q = c * q * (v - u)^2 := by ring
      _ < (n - q)^2 := hbound
      _ ≤ 2 * q := htight
  have hc1 : c = 1 := by
    have hcLe : c ≤ c * (v - u)^2 := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left c hg₂
    omega
  have hg1 : v - u = 1 := by
    rw [hc1, Nat.one_mul] at hcg
    have hgle : v - u ≤ (v - u)^2 := by
      simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left (v - u) hg
    omega
  have hvEq : v = u + 1 := by omega
  exact ⟨by simp [hqc, hc1, hvEq], hvEq⟩


private theorem ordered_crossed_bounds (A : Finset ℕ) {a b d e : ℕ}
    (hbad : ¬ ∃ x ∈ A, ∃ y ∈ A, (x.gcd y : ℚ) ≤ (x / A.card : ℚ))
    (hd : 0 < d) (hlt : d < e)
    (hdx : d * b ∈ A) (hdy : d * a ∈ A) (hex : e * b ∈ A) (hey : e * a ∈ A) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ d*v=e*u ∧
      a * u < A.card * (a * u).gcd (b * v) ∧ b * v < A.card * (a * u).gcd (b * v) ∧
      a * v < A.card * (a * v).gcd (b * u) ∧ b * u < A.card * (a * v).gcd (b * u) := by
  have hnpos : 0 < (A.card : ℚ) := by exact_mod_cast (Finset.card_pos.mpr ⟨_, hdx⟩)
  have bound {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : a < A.card * a.gcd b := by
    have hlt : (a / A.card : ℚ) < a.gcd b := by
      exact lt_of_not_ge (fun h => hbad ⟨a, ha, b, hb, h⟩)
    have h := (div_lt_iff₀ hnpos).mp hlt
    exact_mod_cast (by simpa [mul_comm] using h : (a : ℚ) < (A.card : ℚ) * (a.gcd b : ℚ))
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
  have hratio : d*v = e*u := by
    calc
      d*v = (g*u)*v := by rw [hgu]
      _ = (g*v)*u := by ring
      _ = e*u := by rw [hgv]
  refine ⟨u, v, hu, huv, hcop, hratio, normalize hdu hel, ?_, normalize heu hdl, ?_⟩
  · rw [Nat.gcd_comm]
    exact normalize hel hdu
  · rw [Nat.gcd_comm]
    exact normalize hdl heu

private theorem classify {n q u v : ℕ} (hq : 0 < q)
    (hu : u ∣ q) (hv : v ∣ q) (hcop : u.Coprime v)
    (h₁ : q * u < n * v) (h₂ : q * v < n * u)
    (htight : (n - q)^2 ≤ 2*q) :
    (u = 1 ∧ v = 1) ∨
      (∃ k : ℕ, q = k*(k+1) ∧ ((u = k ∧ v = k+1) ∨ (v = k ∧ u = k+1))) := by
  rcases lt_trichotomy u v with h | rfl | h
  · obtain ⟨heq, hv'⟩ := consecutive_of_tight hq h hu hv hcop h₂ htight
    exact Or.inr ⟨u, heq, Or.inl ⟨rfl, hv'⟩⟩
  · have h : u = 1 := by simpa using hcop.gcd_eq_one
    exact Or.inl ⟨h, h⟩
  · obtain ⟨heq, hu'⟩ := consecutive_of_tight hq h hv hu hcop.symm h₁ htight
    exact Or.inr ⟨v, heq, Or.inr ⟨rfl, hu'⟩⟩

end OMA.GrahamTightCrossed

open OMA.GrahamTightCrossed in
theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro A a b d e ha hb hab hodd hlarge hd hde hdb hda heb hea hA hB
  by_cases h : ∃ x ∈ A, ∃ y ∈ A, (x.gcd y : ℚ) ≤ (x / A.card : ℚ)
  · exact Or.inr h
  left
  obtain ⟨u, v, hu, huv, hcop, hratio, hau, hbv, hav, hbu⟩ :=
    ordered_crossed_bounds A h hd hde hdb hda heb hea
  have hv : 0 < v := hu.trans huv
  have crossU : a*u < (a*u).gcd (b*v)*A.card ∧ b*v < (a*u).gcd (b*v)*A.card := by
    simpa [Nat.mul_comm A.card] using And.intro hau hbv
  have crossV : a*v < (a*v).gcd (b*u)*A.card ∧ b*u < (a*v).gcd (b*u)*A.card := by
    simpa [Nat.mul_comm A.card] using And.intro hav hbu
  obtain ⟨hU, hV, haUV, haVU, hbUV, hbVU⟩ := OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.coprime_pair_factors
    ha hb hu hv hab hcop hlarge crossU crossV
  have ratioAt {k c c' : ℕ} (hf : u = c) (hf' : v = c')
      (hs : (c = k ∧ c' = k+1) ∨ (c' = k ∧ c = k+1)) :
      d*(k+1)=e*k := by
    rcases hs with ⟨hs, hs'⟩ | ⟨hs, hs'⟩
    · simpa [hf, hf', hs, hs'] using hratio
    · omega
  rcases classify ha (Nat.gcd_dvd_right u a) (Nat.gcd_dvd_right v a)
    (hcop.of_dvd_left (Nat.gcd_dvd_left u a) |>.of_dvd_right (Nat.gcd_dvd_left v a))
    haUV haVU hA with ⟨hUa, hVa⟩ | ⟨k, hk, hK⟩
  · rcases classify hb (Nat.gcd_dvd_right u b) (Nat.gcd_dvd_right v b)
      (hcop.of_dvd_left (Nat.gcd_dvd_left u b) |>.of_dvd_right (Nat.gcd_dvd_left v b))
      hbUV hbVU hB with ⟨hUb, hVb⟩ | ⟨l, hl, hL⟩
    · simp [hUa, hVa, hUb, hVb] at hU hV
      omega
    · exact ⟨l, Or.inr hl, ratioAt (by simpa [hUa] using hU) (by simpa [hVa] using hV) hL⟩
  · rcases classify hb (Nat.gcd_dvd_right u b) (Nat.gcd_dvd_right v b)
      (hcop.of_dvd_left (Nat.gcd_dvd_left u b) |>.of_dvd_right (Nat.gcd_dvd_left v b))
      hbUV hbVU hB with ⟨hUb, hVb⟩ | ⟨l, hl, _⟩
    · exact ⟨k, Or.inl hk, ratioAt (by simpa [hUb] using hU) (by simpa [hVb] using hV) hK⟩
    · have heA : Even a := by rw [hk]; exact Nat.even_mul_succ_self k
      have heB : Even b := by rw [hl]; exact Nat.even_mul_succ_self l
      exact (Nat.not_even_iff_odd.mpr hodd (heA.add heB)).elim
