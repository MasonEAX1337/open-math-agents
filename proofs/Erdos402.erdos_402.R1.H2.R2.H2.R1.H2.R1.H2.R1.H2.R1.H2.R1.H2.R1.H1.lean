import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The reflected residue obstruction

Encoding each residue together with its negative leaves fewer slots than
there are elements. A collision with the same sign would force a large gcd
quotient. A collision with the opposite sign forces the two reduced
quotients to sum to the prime modulus.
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

theorem forced_complement (A : Finset ℕ) (hzero : 0 ∉ A) {p : ℕ} (hp : p.Prime)
    (hlo : A.card ≤ p) (hhi : p < 2 * A.card)
    (havoid : ∀ a ∈ A, ¬p ∣ a)
    (hsmall : ∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a / a.gcd b + b / a.gcd b = p := by
  classical
  let code (a : ℕ) := min (a % p) (p - a % p)
  have hrem {a : ℕ} (ha : a ∈ A) : 0 < a % p := by
    by_contra! h
    exact havoid a ha (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have hmap : Set.MapsTo code (↑A : Set ℕ) ↑(Finset.Icc 1 (p / 2)) :=
    fun a ha => compressed_range (hrem ha) (Nat.mod_lt _ hp.pos)
  have hninj : ¬ Set.InjOn code (↑A : Set ℕ) := by
    intro hinj
    have h := Finset.card_le_card_of_injOn code hmap hinj
    rw [Nat.card_Icc] at h
    omega
  unfold Set.InjOn at hninj
  push Not at hninj
  obtain ⟨a, ha, b, hb, hcode, hab⟩ := hninj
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
    exact ⟨a, ha, b, hb, hab, by simpa [hk1] using hk⟩

end OMA.GrahamReflectedResidues

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A p hzero hsmooth hp hlo hhi hnone
  by_contra hbad
  have hav {a : ℕ} (ha : a ∈ A) : ¬p ∣ a :=
    fun hd => (hsmooth a ha p hp hd).not_ge (hlo.trans (by omega))
  have hsmall {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : a / a.gcd b < A.card := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_left (a.gcd b) hh
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)] at hmul
    have hcard : (0 : ℚ) < A.card := by exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
    exact hbad ⟨a, ha, b, hb, (le_div_iff₀ hcard).mpr (by exact_mod_cast hmul)⟩
  obtain ⟨a, ha, b, hb, _, hsum⟩ := OMA.GrahamReflectedResidues.forced_complement A hzero hp hlo hhi
    (fun _ ha => hav ha) (fun _ ha _ hb => hsmall ha hb)
  refine hnone ⟨a / a.gcd b, b / a.gcd b, ?_, ?_, hsmall ha hb, ?_, hsum, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => hzero (h ▸ ha)))
      (Nat.gcd_dvd_left a b)) (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (fun h => hzero (h ▸ ha))))
  · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => hzero (h ▸ hb)))
      (Nat.gcd_dvd_right a b)) (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (fun h => hzero (h ▸ hb))))
  · simpa [Nat.gcd_comm] using hsmall hb ha
  · intro q hq hd
    exact hd.elim
      (fun h => hsmooth a ha q hq (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))))
      (fun h => hsmooth b hb q hq (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b))))
