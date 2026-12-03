import Mathlib

/-!
# Weak circle preservation on the sphere

Source: https://mathoverflow.net/questions/117436/a-problem-about-spherical-transformation-circle-mapping
Credit: @MasonEAX1337

For n at least 3, the question asks whether a self-map of the unit n-sphere
that sends each round circle into a round circle also sends each round
(n-1)-sphere into a round (n-1)-sphere. The map is arbitrary.

A round k-sphere is the positive-radius sphere centered at c in an affine
(k+1)-plane through c, whose direction is the submodule E. The equality with
the coercion image puts the whole round sphere inside the ambient unit sphere.
The center c may be off the origin, so this includes small circles.
Both preservation conditions use inclusion of the image.
-/

namespace OMA.S_mo_117436

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

abbrev UnitSphere (n : ℕ) := ↥(Metric.sphere (0 : Ambient n) 1)

def IsRoundSphere {n : ℕ} (k : ℕ) (s : Set (UnitSphere n)) : Prop :=
  ∃ (c : Ambient n) (E : Submodule ℝ (Ambient n)) (r : ℝ),
    0 < r ∧ Module.finrank ℝ E = k + 1 ∧
      Subtype.val '' s = {x : Ambient n | x - c ∈ E ∧ dist x c = r}

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ f : UnitSphere n → UnitSphere n,
    (∀ C : Set (UnitSphere n), IsRoundSphere 1 C →
      ∃ D : Set (UnitSphere n), IsRoundSphere 1 D ∧ f '' C ⊆ D) →
    ∀ S : Set (UnitSphere n), IsRoundSphere (n - 1) S →
      ∃ T : Set (UnitSphere n), IsRoundSphere (n - 1) T ∧ f '' S ⊆ T := by
  sorry

end OMA.S_mo_117436
