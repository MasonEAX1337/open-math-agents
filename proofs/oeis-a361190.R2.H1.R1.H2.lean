import OMAReductions.R_oeis_a361190_R2_H1_R1

-- Pad an excursion with one embedded step at each end.
-- Credit: @MasonEAX1337

open Finset

theorem OMA.solution : OMA.R_oeis_a361190_R2_H1_R1.H2 := by
  let w (x y : ℕ × ℕ) : ℝ :=
    if x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2 then
      let up := y.1 + 1 - x.1
      let west := x.2 + 2 - y.2
      ((up + west).choose up : ℝ) / (4 : ℝ) ^ (up + 1) / (2 : ℝ) ^ west
    else 0
  let K (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := Nat.rec
    (fun x y => if x = y then 1 else 0)
    (fun t tail x y =>
      ∑ i ∈ range (y.1 + t + 1), ∑ j ∈ range (x.2 + 3), w x (i, j) * tail (i, j) y) n
  have kzero (x y) : K 0 x y = if x = y then 1 else 0 := rfl
  have ksucc (n x y) :
      K (n + 1) x y =
        ∑ i ∈ range (y.1 + n + 1), ∑ j ∈ range (x.2 + 3), w x (i, j) * K n (i, j) y :=
    rfl
  have hw (x y) : 0 ≤ w x y := by
    dsimp only [w]
    split <;> positivity
  have hk (n x y) : 0 ≤ K n x y := by
    induction n generalizing x y with
    | zero => rw [kzero]; split <;> norm_num
    | succ n ih =>
      rw [ksucc]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hw _ _) (ih _ _)
  have left_support (n x y) (h : y.1 + n < x.1) : K n x y = 0 := by
    cases n with
    | zero =>
      rw [kzero, if_neg]
      rintro rfl
      omega
    | succ n =>
      rw [ksucc]
      apply sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      apply sum_eq_zero
      intro j hj
      have hz : w x (i, j) = 0 := by
        apply if_neg
        intro hstep
        exact (not_le_of_gt (show i + 1 < x.1 by omega)) hstep.1
      rw [hz, zero_mul]
  -- Appending the last step only counts paths whose penultimate first coordinate is zero.
  have right_pad (N n : ℕ) (x : ℕ × ℕ) :
      (∑ s ∈ range N, K n x (0, s) * w (0, s) (0, 0)) ≤ K (n + 1) x (0, 0) := by
    induction n generalizing x with
    | zero =>
      have bound : w x (0, 0) ≤ K (0 + 1) x (0, 0) := by
        rw [ksucc 0 x (0, 0)]
        simp only [Nat.zero_add, sum_range_one]
        calc
          w x (0, 0) = w x (0, 0) * K 0 (0, 0) (0, 0) := by
            rw [kzero, if_pos rfl, mul_one]
          _ ≤ _ := single_le_sum
            (f := fun j => w x (0, j) * K 0 (0, j) (0, 0))
            (fun j _ => mul_nonneg (hw x (0, j)) (hk 0 (0, j) (0, 0)))
            (mem_range.mpr (by omega) : 0 ∈ range (x.2 + 3))
      apply le_trans _ bound
      by_cases hx : x.1 = 0 ∧ x.2 < N
      · have eq : x = (0, x.2) := Prod.ext hx.1 rfl
        rw [sum_eq_single x.2]
        · rw [kzero, if_pos eq, one_mul, ← eq]
        · intro s hs hne
          have hxs : x ≠ (0, s) := by
            intro h
            exact hne (congrArg Prod.snd h).symm
          rw [kzero, if_neg hxs, zero_mul]
        · intro h
          exact (h (mem_range.mpr hx.2)).elim
      · have hz : (∑ s ∈ range N, K 0 x (0, s) * w (0, s) (0, 0)) = 0 := by
          apply sum_eq_zero
          intro s hs
          have hxs : x ≠ (0, s) := by
            intro h
            exact hx ⟨congrArg Prod.fst h, by simpa [h] using mem_range.mp hs⟩
          rw [kzero, if_neg hxs, zero_mul]
        rw [hz]
        exact hw _ _
    | succ n ih =>
      calc
        _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (x.2 + 3),
            w x (i, j) * ∑ s ∈ range N, K n (i, j) (0, s) * w (0, s) (0, 0) := by
          simp_rw [ksucc n x, Nat.zero_add, sum_mul, mul_assoc]
          rw [sum_comm]
          apply sum_congr rfl
          intro i hi
          rw [sum_comm]
          apply sum_congr rfl
          intro j hj
          rw [mul_sum]
        _ ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (x.2 + 3), w x (i, j) * K (n + 1) (i, j) (0, 0) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih (i, j)) (hw _ _)
        _ ≤ _ := by
          rw [ksucc (n + 1)]
          apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          intro i hi hnot
          exact sum_nonneg fun j _ => mul_nonneg (hw x (i, j)) (hk (n + 1) (i, j) (0, 0))
  change ∀ n N : ℕ,
    (∑ p ∈ (range N) ×ˢ (range N),
      w (0, 0) (p.1, 0) * K n (p.1, 0) (0, p.2) * w (0, p.2) (0, 0)) ≤
      K (n + 2) (0, 0) (0, 0)
  intro n N
  rw [sum_product]
  -- With n+1 steps left, the first coordinate cannot start above n+1.
  have limit : ∑ r ∈ range (min N (n + 2)), w (0, 0) (r, 0) * K (n + 1) (r, 0) (0, 0) =
      ∑ r ∈ range N, w (0, 0) (r, 0) * K (n + 1) (r, 0) (0, 0) := by
    apply sum_subset (range_mono (min_le_left _ _))
    intro r hr hsmall
    have this : (0 : ℕ) + (n + 1) < r := by
      have hr' := mem_range.mp hr
      have hn : min N (n + 2) ≤ r := Nat.le_of_not_gt (fun h => hsmall (mem_range.mpr h))
      omega
    rw [left_support (n + 1) (r, 0) (0, 0) this, mul_zero]
  calc
    _ ≤ ∑ r ∈ range N, w (0, 0) (r, 0) * K (n + 1) (r, 0) (0, 0) := by
      apply sum_le_sum
      intro r hr
      simp_rw [mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (right_pad N n (r, 0)) (hw _ _)
    _ = ∑ r ∈ range (min N (n + 2)), w (0, 0) (r, 0) * K (n + 1) (r, 0) (0, 0) := limit.symm
    _ ≤ ∑ r ∈ range (n + 2), w (0, 0) (r, 0) * K (n + 1) (r, 0) (0, 0) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right _ _))
        (fun r _ _ => mul_nonneg (hw (0, 0) (r, 0)) (hk (n + 1) (r, 0) (0, 0)))
    _ ≤ _ := by
      rw [ksucc (n + 1)]
      simp only [Nat.zero_add]
      exact sum_le_sum fun r _ => single_le_sum
        (f := fun j => w (0, 0) (r, j) * K (n + 1) (r, j) (0, 0))
        (fun j _ => mul_nonneg (hw (0, 0) (r, j)) (hk (n + 1) (r, j) (0, 0)))
        (mem_range.mpr (by decide : 0 < 3))
