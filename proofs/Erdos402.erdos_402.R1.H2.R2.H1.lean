import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Graham's gcd bound for powers of a common prime

The exponent set has at most one element for each integer between its extrema.
The ratio of the largest power to the smallest grows at least as fast as that interval.
-/
theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2.H1 := by
  intro A p hp hne hpowers
  let exponent (a : ℕ) := a.factorization p
  have reconstruct (a : ℕ) (ha : a ∈ A) : a = p ^ exponent a := by
    obtain ⟨e, rfl⟩ := hpowers a ha
    simp [exponent, Nat.factorization_pow_self hp]
  let B := A.image exponent
  have hB : B.Nonempty := hne.image _
  have hcard : B.card = A.card := Finset.card_image_of_injOn (by
    intro a ha b hb hab
    calc
      a = p ^ exponent a := reconstruct a ha
      _ = p ^ exponent b := by rw [hab]
      _ = b := (reconstruct b hb).symm)
  let lo := B.min' hB
  let hi := B.max' hB
  have hlo : lo ∈ B := Finset.min'_mem B hB
  have hhi : hi ∈ B := Finset.max'_mem B hB
  have hspan : lo ≤ hi := Finset.min'_le B hi hhi
  have hsub : B ⊆ Finset.Icc lo hi := fun e he =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le B e he, Finset.le_max' B e he⟩
  have hcount : A.card ≤ hi - lo + 1 := by
    have h := Finset.card_le_card hsub
    rw [hcard, Nat.card_Icc] at h
    omega
  have hgrowth (n : ℕ) : n + 1 ≤ p ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul := Nat.mul_le_mul_right (p ^ n) hp.two_le
      rw [pow_succ']
      omega
  obtain ⟨a, ha, haexp⟩ := Finset.mem_image.mp hhi
  obtain ⟨b, hb, hbexp⟩ := Finset.mem_image.mp hlo
  have hprod : a = b * p ^ (hi - lo) := by
    calc
      a = p ^ hi := by rw [← haexp]; exact reconstruct a ha
      _ = p ^ (lo + (hi - lo)) := congrArg (p ^ ·) (by omega)
      _ = b * p ^ (hi - lo) := by rw [pow_add, ← hbexp, ← reconstruct b hb]
  have hgcd : a.gcd b = b := Nat.gcd_eq_right_iff_dvd.mpr ⟨_, hprod⟩
  have hbound : b * A.card ≤ a := by
    rw [hprod]
    exact Nat.mul_le_mul_left _ (hcount.trans (hgrowth _))
  have hpos : (0 : ℚ) < A.card := by exact_mod_cast hne.card_pos
  refine ⟨a, ha, b, hb, ?_⟩
  rw [hgcd]
  exact (le_div_iff₀ hpos).mpr (by exact_mod_cast hbound)
