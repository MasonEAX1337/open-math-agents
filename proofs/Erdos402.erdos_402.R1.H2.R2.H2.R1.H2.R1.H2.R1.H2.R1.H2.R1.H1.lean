import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.ModEq

/-!
# A residue collision forces a large gcd quotient

If every gcd quotient is smaller than the cardinality, congruent elements
with gcd coprime to the modulus have equal reduced quotients. This makes
reduction modulo the modulus injective on the specified subset.
-/

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A B m hzero hBA hm hlarge hc hcollapse
  by_contra hbad
  have ratio_lt {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : a / a.gcd b < A.card := by
    by_contra! hbig
    have hmul := Nat.mul_le_mul_left (a.gcd b) hbig
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)] at hmul
    have hcard : (0 : ℚ) < A.card := by exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
    exact hbad ⟨a, ha, b, hb, (le_div_iff₀ hcard).mpr (by exact_mod_cast hmul)⟩
  have hinj : Set.InjOn (· % m) (↑B : Set ℕ) := by
    intro a ha b hb hmod
    by_contra hne
    let g := a.gcd b
    have hga : g ∣ a := Nat.gcd_dvd_left a b
    have hgb : g ∣ b := Nat.gcd_dvd_right a b
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun hz => hzero (hz ▸ hBA ha))
    have hb0 : 0 < b := Nat.pos_of_ne_zero (fun hz => hzero (hz ▸ hBA hb))
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha0
    have haquot : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha0 hga) hg
    have hbquot : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb0 hgb) hg
    have haeq := Nat.mul_div_cancel' hga
    have hbeq := Nat.mul_div_cancel' hgb
    have hmod' : g * (a / g) ≡ g * (b / g) [MOD m] := by
      rwa [haeq, hbeq]
    have hred := Nat.ModEq.cancel_left_of_coprime (hc a ha b hb hne hmod) hmod'
    have hia : a / g < A.card := ratio_lt (hBA ha) (hBA hb)
    have hib : b / g < A.card := by
      simpa [g, Nat.gcd_comm] using ratio_lt (hBA hb) (hBA ha)
    have hre := le_antisymm (hred.le_of_lt_add (by omega)) (hred.symm.le_of_lt_add (by omega))
    exact hne (haeq.symm.trans ((congrArg (g * ·) hre).trans hbeq))
  exact hcollapse.ne (Finset.card_image_of_injOn hinj)
