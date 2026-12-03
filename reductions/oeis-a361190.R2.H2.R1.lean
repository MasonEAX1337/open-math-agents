import OMAReductions.R_oeis_a361190_R2

-- Credit: @MasonEAX1337

/-!
Positive lower bounds for the normalized return kernel at the origin transfer to
all fixed endpoints. The allowed increments give explicit finite paths into
and out of the origin. Concatenating them with a return walk costs a fixed
positive factor and shifts the number of embedded steps by a fixed amount.
-/

namespace OMA.R_oeis_a361190_R2_H2_R1
open Finset Filter
open scoped Topology

/-- The normalized return kernel at the origin is eventually bounded away from zero. -/
def H1 : Prop :=
  let stepW (x y : ℕ × ℕ) : ℝ :=
    if x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2 then
      let u := y.1 + 1 - x.1
      let l := x.2 + 2 - y.2
      ((u + l).choose u : ℝ) / (4 : ℝ) ^ (u + 1) / (2 : ℝ) ^ l
    else 0
  let K (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := Nat.rec
    (fun x y => if x = y then 1 else 0)
    (fun t tail x y =>
      ∑ i ∈ range (y.1 + t + 1), ∑ j ∈ range (x.2 + 3), stepW x (i, j) * tail (i, j) y) n
  let W (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ W n * K n (0, 0) (0, 0)

/-- The normalized kernels at fixed endpoints converge. -/
def H2 : Prop :=
  let stepW (x y : ℕ × ℕ) : ℝ :=
    if x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2 then
      let u := y.1 + 1 - x.1
      let l := x.2 + 2 - y.2
      ((u + l).choose u : ℝ) / (4 : ℝ) ^ (u + 1) / (2 : ℝ) ^ l
    else 0
  let K (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := Nat.rec
    (fun x y => if x = y then 1 else 0)
    (fun t tail x y =>
      ∑ i ∈ range (y.1 + t + 1), ∑ j ∈ range (x.2 + 3), stepW x (i, j) * tail (i, j) y) n
  let W (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))
  ∀ x y, ∃ c : ℝ, Tendsto (fun n => W n * K n x y) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_oeis_a361190_R2.H2 := by
  intro lower limits
  let stepW (x y : ℕ × ℕ) : ℝ :=
    if x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2 then
      let u := y.1 + 1 - x.1
      let l := x.2 + 2 - y.2
      ((u + l).choose u : ℝ) / (4 : ℝ) ^ (u + 1) / (2 : ℝ) ^ l
    else 0
  let K (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := Nat.rec
    (fun x y => if x = y then 1 else 0)
    (fun t tail x y =>
      ∑ i ∈ range (y.1 + t + 1), ∑ j ∈ range (x.2 + 3), stepW x (i, j) * tail (i, j) y) n
  let W (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))
  have zero (x y) : K 0 x y = if x = y then 1 else 0 := rfl
  have succ (n x y) : K (n + 1) x y =
      ∑ i ∈ range (y.1 + n + 1), ∑ j ∈ range (x.2 + 3), stepW x (i, j) * K n (i, j) y := rfl
  have step_nonneg (x y) : 0 ≤ stepW x y := by
    dsimp only [stepW]
    split <;> positivity
  have step_pos (x y) (h : x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2) : 0 < stepW x y := by
    simp only [stepW, if_pos h]
    have hp : 0 < ((Nat.choose (y.1 + 1 - x.1 + (x.2 + 2 - y.2)) (y.1 + 1 - x.1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right (y.1 + 1 - x.1) (x.2 + 2 - y.2))
    exact div_pos (div_pos hp (by positivity)) (by positivity)
  have nonneg (n x y) : 0 ≤ K n x y := by
    induction n generalizing x y with
    | zero => rw [zero]; split <;> norm_num
    | succ n ih =>
      rw [succ]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (step_nonneg _ _) (ih _ _)
  have support (n x y) (hx : y.1 + n < x.1) : K n x y = 0 := by
    cases n with
    | zero =>
      rw [zero, if_neg]
      rintro rfl
      omega
    | succ n =>
      rw [succ]
      apply sum_eq_zero
      intro i hi
      have hlt := mem_range.mp hi
      apply sum_eq_zero
      intro j hj
      have hz : stepW x (i, j) = 0 := by
        apply if_neg
        rintro ⟨h, _⟩
        dsimp at h
        omega
      rw [hz, zero_mul]
  have prepend (n : ℕ) (x z y : ℕ × ℕ) :
      stepW x z * K n z y ≤ K (n + 1) x y := by
    by_cases hi : z.1 ≤ y.1 + n
    · by_cases hj : z.2 ≤ x.2 + 2
      · rw [succ]
        calc
          _ ≤ ∑ j ∈ range (x.2 + 3), stepW x (z.1, j) * K n (z.1, j) y :=
            single_le_sum (f := fun j => stepW x (z.1, j) * K n (z.1, j) y)
              (fun j _ => mul_nonneg (step_nonneg _ _) (nonneg n (z.1, j) y))
              (mem_range.mpr (by omega : z.2 < x.2 + 3))
          _ ≤ _ := single_le_sum
            (fun i _ => sum_nonneg fun j _ => mul_nonneg (step_nonneg _ _) (nonneg n (i, j) y))
            (mem_range.mpr (by omega : z.1 < y.1 + n + 1))
      · have hz : stepW x z = 0 := if_neg (fun h => hj h.2)
        rw [hz, zero_mul]
        exact nonneg (n + 1) x y
    · rw [support n z y (by omega), mul_zero]
      exact nonneg (n + 1) x y
  have append_step (n : ℕ) (x z y : ℕ × ℕ) :
      K n x z * stepW z y ≤ K (n + 1) x y := by
    by_cases h : z.1 ≤ y.1 + 1 ∧ y.2 ≤ z.2 + 2
    · induction n generalizing x with
      | zero =>
        rw [zero]
        by_cases hx : x = z
        · subst x
          rw [if_pos rfl, one_mul]
          have ht := prepend 0 z y y
          rw [zero, if_pos rfl, mul_one] at ht
          exact ht
        · rw [if_neg hx, zero_mul]
          exact nonneg 1 x y
      | succ n ih =>
        rw [succ n x z, succ (n + 1) x y]
        simp only [sum_mul, mul_assoc]
        calc
          _ ≤ ∑ i ∈ range (z.1 + n + 1), ∑ j ∈ range (x.2 + 3),
              stepW x (i, j) * K (n + 1) (i, j) y :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (ih (i, j)) (step_nonneg _ _)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg
            (range_mono (by have hz := h.1; omega))
            (fun i _ _ => sum_nonneg fun j _ => mul_nonneg (step_nonneg _ _) (nonneg (n + 1) _ _))
    · have hz : stepW z y = 0 := if_neg h
      rw [hz, mul_zero]
      exact nonneg (n + 1) x y
  have left_route (a b : ℕ) : ∃ k : ℕ, ∃ d : ℝ, 0 < d ∧
      ∀ n y, d * K n (0, 0) y ≤ K (n + k) (a, b) y := by
    induction a generalizing b with
    | zero =>
      refine ⟨1, stepW (0, b) (0, 0), step_pos _ _ (by simp), ?_⟩
      exact fun n y => prepend n (0, b) (0, 0) y
    | succ a ih =>
      obtain ⟨k, d, hd, h⟩ := ih 0
      let e := stepW (a + 1, b) (a, 0)
      have he : 0 < e := step_pos _ _ (by simp)
      refine ⟨k + 1, e * d, mul_pos he hd, fun n y => ?_⟩
      rw [mul_assoc]
      calc
        _ ≤ e * K (n + k) (a, 0) y := mul_le_mul_of_nonneg_left (h n y) he.le
        _ ≤ _ := by simpa only [← Nat.add_assoc] using prepend (n + k) (a + 1, b) (a, 0) y
  have right_route (a b : ℕ) : ∃ k : ℕ, ∃ d : ℝ, 0 < d ∧
      ∀ n x, d * K n x (0, 0) ≤ K (n + k) x (a, b) := by
    induction b with
    | zero =>
      refine ⟨1, stepW (0, 0) (a, 0), step_pos _ _ (by simp), fun n x => ?_⟩
      rw [mul_comm]
      exact append_step n x (0, 0) (a, 0)
    | succ b ih =>
      obtain ⟨k, d, hd, h⟩ := ih
      let e := stepW (a, b) (a, b + 1)
      have he : 0 < e := step_pos _ _ (by simp)
      refine ⟨k + 1, e * d, mul_pos he hd, fun n x => ?_⟩
      rw [mul_assoc]
      calc
        _ ≤ e * K (n + k) x (a, b) := mul_le_mul_of_nonneg_left (h n x) he.le
        _ ≤ _ := by
          rw [mul_comm, ← Nat.add_assoc]
          exact append_step (n + k) x (a, b) (a, b + 1)
  have w_nonneg (n) : 0 ≤ W n := by dsimp only [W]; positivity
  have w_mono : Monotone W := by
    intro m n h
    apply Real.rpow_le_rpow (by positivity)
    · have hreal : (m : ℝ) ≤ n := by exact_mod_cast h
      linarith
    · have ha := Real.arctan_pos.mpr (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2))
      positivity
  change ∀ x y, ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => W n * K n x y) atTop (𝓝 c)
  rintro ⟨a, b⟩ ⟨u, v⟩
  obtain ⟨l, d, hd, hLeft⟩ := left_route a b
  obtain ⟨r, e, he, hRight⟩ := right_route u v
  obtain ⟨B, hB, hb⟩ := lower
  obtain ⟨c, hc⟩ := limits (a, b) (u, v)
  refine ⟨c, ?_, hc⟩
  have shifted := hc.comp (tendsto_add_atTop_nat (r + l))
  have eventual : ∀ᶠ n : ℕ in atTop, (d * e) * B ≤
      W (n + (r + l)) * K (n + (r + l)) (a, b) (u, v) := by
    filter_upwards [hb] with n hn
    have core : (d * e) * K n (0, 0) (0, 0) ≤ K (n + (r + l)) (a, b) (u, v) := by
      rw [mul_assoc, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left (hRight n (0, 0)) hd.le).trans (hLeft (n + r) (u, v))
    calc
      _ ≤ (d * e) * (W n * K n (0, 0) (0, 0)) := mul_le_mul_of_nonneg_left hn (mul_nonneg hd.le he.le)
      _ = W n * ((d * e) * K n (0, 0) (0, 0)) := by ring
      _ ≤ W n * K (n + (r + l)) (a, b) (u, v) := mul_le_mul_of_nonneg_left core (w_nonneg n)
      _ ≤ _ := mul_le_mul_of_nonneg_right (w_mono (Nat.le_add_right _ _)) (nonneg _ _ _)
  exact (mul_pos (mul_pos hd he) hB).trans_le (ge_of_tendsto shifted eventual)

end OMA.R_oeis_a361190_R2_H2_R1
