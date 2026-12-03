import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reflected residues force repeated pairs of quotients

Encoding each residue together with its negative leaves at most `p / 2`
first representatives. Every later member of a class pairs with an earlier
one, whose reduced quotients sum to the prime modulus. The larger quotient
has too few possible values, so two distinct pairs have the same quotients.
-/

namespace OMA.GrahamReflectedResidues

private theorem compressed_range {p r : ℕ} (hr0 : 0 < r) (hrp : r < p) :
    min r (p - r) ∈ Finset.Icc 1 (p / 2) := by
  rw [Finset.mem_Icc]
  simp only [min_def]
  split <;> omega

private theorem compressed_collision {p r s : ℕ} (hr : r < p) (hs : s < p)
    (h : min r (p - r) = min s (p - s)) : r = s ∨ r + s = p := by
  simp only [min_def] at h
  split at h <;> split at h <;> omega

private theorem complement_of_collision (A : Finset ℕ) (hzero : 0 ∉ A) {p : ℕ} (hp : p.Prime)
    (hlo : A.card ≤ p) (havoid : ∀ a ∈ A, ¬p ∣ a)
    (hsmall : ∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < A.card)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hcode : min (a % p) (p - a % p) = min (b % p) (p - b % p)) :
    a / a.gcd b + b / a.gcd b = p := by
  let g := a.gcd b
  let x := a / g
  let y := b / g
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hax : g * x = a := Nat.mul_div_cancel' hga
  have hby : g * y = b := Nat.mul_div_cancel' hgb
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => hzero (h ▸ ha))
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => hzero (h ▸ hb))
  have hx : x < A.card := hsmall a ha b hb
  have hy : y < A.card := by simpa [g,y,Nat.gcd_comm] using hsmall b hb a ha
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha0
  have hx0 : 0 < x := Nat.div_pos (Nat.le_of_dvd ha0 hga) hg
  have hy0 : 0 < y := Nat.div_pos (Nat.le_of_dvd hb0 hgb) hg
  have hpc : p.Coprime g := (hp.coprime_iff_not_dvd.mpr (havoid a ha)).of_dvd_right hga
  rcases compressed_collision (Nat.mod_lt a hp.pos) (Nat.mod_lt b hp.pos) hcode with heq | hsum
  · have hm : g * x ≡ g * y [MOD p] := by
      rw [hax, hby]
      exact heq
    have hd := Nat.ModEq.cancel_left_of_coprime hpc hm
    have he := le_antisymm (hd.le_of_lt_add (by omega)) (hd.symm.le_of_lt_add (by omega))
    exact (hab (hax.symm.trans ((congrArg (g * ·) he).trans hby))).elim
  · have hdiv : p ∣ a + b := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [Nat.add_mod, hsum, Nat.mod_self]
    have hmul : p ∣ g * (x + y) := by rwa [Nat.mul_add, hax, hby]
    have hd : p ∣ x + y := hpc.dvd_of_dvd_mul_left hmul
    obtain ⟨k, hk⟩ := hd
    have hpositive : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hk
      omega
    have hklt : k < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have hk1 : k = 1 := by omega
    simpa [hk1] using hk

theorem complementary_card_lower_bound (A : Finset ℕ) (hzero : 0 ∉ A) {p : ℕ}
    (hp : p.Prime) (hlo : A.card ≤ p) (havoid : ∀ a ∈ A, ¬p ∣ a)
    (hsmall : ∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < A.card) :
    A.card - p / 2 ≤ ((A ×ˢ A).filter (fun z =>
      z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)).card := by
  classical
  let code (a : ℕ) := min (a % p) (p - a % p)
  let B := A.filter (fun a => ∃ b ∈ A, b < a ∧ code b = code a)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hrem {a : ℕ} (ha : a ∈ A) : 0 < a % p := by
    by_contra! h
    exact havoid a ha (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have hmap : Set.MapsTo code (↑(A \ B) : Set ℕ) ↑(Finset.Icc 1 (p / 2)) := by
    intro a ha
    exact compressed_range (hrem (Finset.mem_sdiff.mp ha).1) (Nat.mod_lt _ hp.pos)
  have hinj : Set.InjOn code (↑(A \ B) : Set ℕ) := by
    intro a ha b hb heq
    obtain ⟨haA, haB⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbA, hbB⟩ := Finset.mem_sdiff.mp hb
    by_contra hab
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact hbB (Finset.mem_filter.mpr ⟨hbA, a, haA, hlt, heq⟩)
    · exact haB (Finset.mem_filter.mpr ⟨haA, b, hbA, hlt, heq.symm⟩)
  have hfew : (A \ B).card ≤ p / 2 := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      (Finset.card_le_card_of_injOn code hmap hinj)
  have hmany : A.card - p / 2 ≤ B.card := by
    have h := Finset.card_sdiff_of_subset hBA
    omega
  have hchoose : ∀ a ∈ B, ∃ b ∈ A, b < a ∧ code b = code a :=
    fun a ha => (Finset.mem_filter.mp ha).2
  choose earlier hA hlt hcode using hchoose
  let paired (a : ℕ) : ℕ × ℕ := (if h : a ∈ B then earlier a h else 0, a)
  refine hmany.trans (Finset.card_le_card_of_injOn paired ?_ ?_)
  · intro a ha
    have hsum := complement_of_collision A hzero hp hlo havoid hsmall
      (hA a ha) (hBA ha) (hlt a ha).ne (hcode a ha)
    have hmem : (earlier a ha, a) ∈ (A ×ˢ A).filter (fun z =>
        z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA a ha, hBA ha⟩, hlt a ha, hsum⟩
    have heq : paired a = (earlier a ha, a) := by
      unfold paired
      rw [dif_pos (show a ∈ B from ha)]
    rwa [heq]
  · intro a _ b _ h
    exact congrArg Prod.snd h

theorem repeated_complement (A : Finset ℕ) (hzero : 0 ∉ A) {p : ℕ}
    (hcard : p / 2 < A.card)
    (hsmall : ∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < A.card)
    (hmany : A.card - p / 2 ≤ ((A ×ˢ A).filter (fun z =>
      z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)).card) :
    ∃ x y d e : ℕ, 0 < x ∧ x < y ∧ y < A.card ∧ x + y = p ∧
      0 < d ∧ 0 < e ∧ d ≠ e ∧ d * x ∈ A ∧ d * y ∈ A ∧ e * x ∈ A ∧ e * y ∈ A := by
  classical
  let C := (A ×ˢ A).filter (fun z => z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)
  let small (z : ℕ × ℕ) := z.1 / z.1.gcd z.2
  let large (z : ℕ × ℕ) := z.2 / z.1.gcd z.2
  have pair_info {z : ℕ × ℕ} (hz : z ∈ C) :
      z.1 ∈ A ∧ z.2 ∈ A ∧ z.1 < z.2 ∧ small z + large z = p := by
    obtain ⟨hA, hlt, hsum⟩ := Finset.mem_filter.mp hz
    obtain ⟨hfirst, hsecond⟩ := Finset.mem_product.mp hA
    exact ⟨hfirst, hsecond, hlt, hsum⟩
  have reduced_lt {z : ℕ × ℕ} (hz : z ∈ C) : small z < large z := by
    have hfirst : z.1.gcd z.2 * small z = z.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hsecond : z.1.gcd z.2 * large z = z.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
    by_contra! h
    have hle := Nat.mul_le_mul_left (z.1.gcd z.2) h
    rw [hfirst, hsecond] at hle
    exact (pair_info hz).2.2.1.not_ge hle
  have large_lt {z : ℕ × ℕ} (hz : z ∈ C) : large z < A.card := by
    obtain ⟨ha, hb, _, _⟩ := pair_info hz
    simpa [large, Nat.gcd_comm] using hsmall z.2 hb z.1 ha
  have hmap : Set.MapsTo large (↑C : Set (ℕ × ℕ)) ↑(Finset.Icc (p / 2 + 1) (A.card - 1)) := by
    intro z hz
    have hzlt := reduced_lt hz
    have hzn := large_lt hz
    have hsum := (pair_info hz).2.2.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hninj : ¬Set.InjOn large (↑C : Set (ℕ × ℕ)) := by
    intro hi
    have h := Finset.card_le_card_of_injOn large hmap hi
    rw [Nat.card_Icc] at h
    change A.card - p / 2 ≤ C.card at hmany
    omega
  unfold Set.InjOn at hninj
  push Not at hninj
  obtain ⟨z, hz, w, hw, hlarge, hne⟩ := hninj
  obtain ⟨ha, hb, _, hsumz⟩ := pair_info hz
  obtain ⟨hc, hd, _, hsumw⟩ := pair_info hw
  have hsmall_eq : small z = small w := by omega
  have hza : z.1.gcd z.2 * small z = z.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hzb : z.1.gcd z.2 * large z = z.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hwc : w.1.gcd w.2 * small z = w.1 := by
    rw [hsmall_eq]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hwd : w.1.gcd w.2 * large z = w.2 := by
    rw [hlarge]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hscale : z.1.gcd z.2 ≠ w.1.gcd w.2 := by
    intro h
    apply hne
    rw [h] at hza hzb
    exact Prod.ext (hza.symm.trans hwc) (hzb.symm.trans hwd)
  have hpos : 0 < small z := by
    by_contra! h
    have : small z = 0 := Nat.eq_zero_of_le_zero h
    simp [this] at hza
    exact hzero (hza ▸ ha)
  have hz0 : z.1 ≠ 0 := fun h => hzero (h ▸ ha)
  have hw0 : w.1 ≠ 0 := fun h => hzero (h ▸ hc)
  exact ⟨small z, large z, z.1.gcd z.2, w.1.gcd w.2, hpos, reduced_lt hz, large_lt hz,
    hsumz, Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hz0),
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hw0), hscale, hza.symm ▸ ha, hzb.symm ▸ hb, hwc.symm ▸ hc, hwd.symm ▸ hd⟩

end OMA.GrahamReflectedResidues

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A p hzero hsmooth hp hlo hhi hfailure
  by_contra hbad
  have hav {a : ℕ} (ha : a ∈ A) : ¬p ∣ a :=
    fun hd => (hsmooth a ha p hp hd).not_ge (hlo.trans (by omega))
  have hsmall {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : a / a.gcd b < A.card := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_left (a.gcd b) hh
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)] at hmul
    have hcard : (0 : ℚ) < A.card := by exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
    exact hbad ⟨a, ha, b, hb, (le_div_iff₀ hcard).mpr (by exact_mod_cast hmul)⟩
  have hmany := OMA.GrahamReflectedResidues.complementary_card_lower_bound A hzero hp hlo
    (fun _ ha => hav ha) (fun _ ha _ hb => hsmall ha hb)
  rcases hfailure with hfew | hnone
  · exact hfew.not_ge hmany
  · exact hnone (OMA.GrahamReflectedResidues.repeated_complement A hzero (by omega)
      (fun _ ha _ hb => hsmall ha hb) hmany)
