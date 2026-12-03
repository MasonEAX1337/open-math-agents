import OMAReductions.R_oeis_a361190_R2

-- Reduction oeis-a361190.R2.H1.R1 of step oeis-a361190.R2.H1
-- Credit: @MasonEAX1337

/-!
The true entrance and departure weights are at most 4/(r+1) and 16/(s+1) times
the weights of the corresponding padded steps. Outside the square of side M,
at least one of r and s is at least M, so the product costs at most 64/(M+1).
This leaves the exact finite excursion expansion and the comparison with the
padded kernel as separate combinatorial steps.
-/

namespace OMA.R_oeis_a361190_R2_H1_R1

open Finset
open OMA.S_oeis_a361190

private lemma kernel_nonneg
    (w : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (hw : ∀ x y, 0 ≤ w x y) :
    ∀ n x y, 0 ≤ (Nat.rec (motive := fun _ => (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
      (fun x y => if x = y then 1 else 0)
      (fun t tail x y =>
        ∑ i ∈ range (y.1 + t + 1), ∑ j ∈ range (x.2 + 3), w x (i, j) * tail (i, j) y) n) x y := by
  intro n
  induction n with
  | zero =>
    intro x y
    change 0 ≤ (if x = y then (1 : ℝ) else 0)
    split <;> norm_num
  | succ n ih =>
    intro x y
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    exact mul_nonneg (hw _ _) (ih _ _)

private lemma choose_enter (r : ℕ) : r + 1 ≤ (r + 3).choose (r + 1) := by
  have hsym : (r + 3).choose (r + 1) = (r + 3).choose 2 := by
    rw [← Nat.choose_symm (show r + 1 ≤ r + 3 by omega)]
    congr 1
    omega
  rw [hsym, Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr
  simp only [show r + 3 - 1 = r + 2 by omega]
  nlinarith

private lemma tail_term_le (m r s : ℕ)
    (e d left right k : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ left) (hr : 0 ≤ right) (hk : 0 ≤ k)
    (he : e ≤ 4 / ((r : ℝ) + 1) * left)
    (hx : d ≤ 16 / ((s : ℝ) + 1) * right) (hrs : m ≤ r ∨ m ≤ s) :
    e * k * d ≤ (64 / ((m : ℝ) + 1)) * (left * k * right) := by
  have hden : (m : ℝ) + 1 ≤ ((r : ℝ) + 1) * ((s : ℝ) + 1) := by
    have r0 : 0 ≤ (r : ℝ) := by positivity
    have s0 : 0 ≤ (s : ℝ) := by positivity
    obtain h | h := hrs
    · have h' : (m : ℝ) ≤ r := by exact_mod_cast h
      nlinarith only [h', r0, s0, mul_nonneg r0 s0]
    · have h' : (m : ℝ) ≤ s := by exact_mod_cast h
      nlinarith only [h', r0, s0, mul_nonneg r0 s0]
  have hcoeff : 4 / ((r : ℝ) + 1) * (16 / ((s : ℝ) + 1)) ≤ 64 / ((m : ℝ) + 1) := by
    rw [div_mul_div_comm]
    norm_num
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  calc
    e * k * d ≤ (4 / ((r : ℝ) + 1) * left) * k * (16 / ((s : ℝ) + 1) * right) :=
      mul_le_mul (mul_le_mul_of_nonneg_right he hk) hx hd
        (mul_nonneg (mul_nonneg (by positivity) hl) hk)
    _ = (4 / ((r : ℝ) + 1) * (16 / ((s : ℝ) + 1))) * (left * k * right) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (mul_nonneg hl hk) hr)

private lemma truncate_square (M N : ℕ) (hMN : M ≤ N)
    (f g : ℕ × ℕ → ℝ) (B c : ℝ)
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) (hc : 0 ≤ c)
    (hcomp : ∀ p, p.1 ≥ M ∨ p.2 ≥ M → f p ≤ c * g p)
    (hbound : (∑ p ∈ (range N) ×ˢ (range N), g p) ≤ B) :
    (∑ p ∈ (range M) ×ˢ (range M), f p) ≤ (∑ p ∈ (range N) ×ˢ (range N), f p) ∧
      (∑ p ∈ (range N) ×ˢ (range N), f p) ≤
        (∑ p ∈ (range M) ×ˢ (range M), f p) + c * B := by
  let small := (range M) ×ˢ (range M)
  let big := (range N) ×ˢ (range N)
  have hsub : small ⊆ big := product_subset_product (range_mono hMN) (range_mono hMN)
  refine ⟨sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p), ?_⟩
  have hsplit := sum_sdiff hsub (f := f)
  have htail : ∑ p ∈ big \ small, f p ≤ c * B := by
    calc
      _ ≤ ∑ p ∈ big \ small, c * g p := by
        apply sum_le_sum
        intro p hp
        apply hcomp
        by_contra! hn
        exact (mem_sdiff.mp hp).2 (by simp [small, hn.1, hn.2])
      _ = c * ∑ p ∈ big \ small, g p := (mul_sum ..).symm
      _ ≤ c * ∑ p ∈ big, g p :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => hg p)) hc
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound hc
  change _ ≤ (∑ p ∈ small, f p) + c * B
  rw [← hsplit]
  linarith

/-- Exact finite expansion of the tilted excursion probability by first and last block boundaries. -/
def H1 : Prop :=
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
  ∀ n N : ℕ, 2 * n + 1 ≤ N →
    (∑ p ∈ (range N) ×ˢ (range N),
      (1 / (4 : ℝ) ^ (p.1 + 2)) * K n (p.1, 0) (0, p.2) * (1 / (2 : ℝ) ^ (p.2 + 2))) =
      (a (n + 1) : ℝ) / (2 : ℝ) ^ (6 * (n + 1))

/-- Padding by one unrestricted embedded step at each end bounds the total weighted contribution. -/
def H2 : Prop :=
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
  ∀ n N : ℕ,
    (∑ p ∈ (range N) ×ˢ (range N),
      w (0, 0) (p.1, 0) * K n (p.1, 0) (0, p.2) * w (0, p.2) (0, 0)) ≤
      K (n + 2) (0, 0) (0, 0)

theorem main : H1 → H2 → OMA.R_oeis_a361190_R2.H1 := by
  intro hexpand hpad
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
  change ∀ M n : ℕ,
    let S := ∑ r ∈ range M, ∑ s ∈ range M,
      (1 / (4 : ℝ) ^ (r + 2)) * K n (r, 0) (0, s) * (1 / (2 : ℝ) ^ (s + 2))
    S ≤ (a (n + 1) : ℝ) / (2 : ℝ) ^ (6 * (n + 1)) ∧
    (a (n + 1) : ℝ) / (2 : ℝ) ^ (6 * (n + 1)) ≤
      S + (64 / ((M : ℝ) + 1)) * K (n + 2) (0, 0) (0, 0)
  intro M n
  let N := max M (2 * n + 1)
  let f (p : ℕ × ℕ) : ℝ :=
    (1 / (4 : ℝ) ^ (p.1 + 2)) * K n (p.1, 0) (0, p.2) * (1 / (2 : ℝ) ^ (p.2 + 2))
  let g (p : ℕ × ℕ) : ℝ :=
    w (0, 0) (p.1, 0) * K n (p.1, 0) (0, p.2) * w (0, p.2) (0, 0)
  have hw (x y) : 0 ≤ w x y := by
    dsimp only [w]
    split <;> positivity
  have hk (x y) : 0 ≤ K n x y := kernel_nonneg w hw n x y
  have hf (p) : 0 ≤ f p :=
    mul_nonneg (mul_nonneg (by positivity) (hk _ _)) (by positivity)
  have hg (p) : 0 ≤ g p := mul_nonneg (mul_nonneg (hw _ _) (hk _ _)) (hw _ _)
  have enter_le (r : ℕ) : 1 / (4 : ℝ) ^ (r + 2) ≤
      4 / ((r : ℝ) + 1) * w (0, 0) (r, 0) := by
    have hbr : (r : ℝ) + 1 ≤ ((r + 3).choose (r + 1) : ℝ) := by
      exact_mod_cast choose_enter r
    have hr : 0 < (r : ℝ) + 1 := by positivity
    simp only [w, Nat.zero_le, and_self, if_true, Nat.sub_zero,
      show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [show 4 / ((r : ℝ) + 1) *
          (((r + 3).choose (r + 1) : ℝ) / 4 ^ (r + 2) / 4) =
        (((r + 3).choose (r + 1) : ℝ) / 4 ^ (r + 2)) / ((r : ℝ) + 1) by ring]
    exact (le_div_iff₀ hr).2 (by
      rw [div_mul_eq_mul_div, mul_comm (1 : ℝ)]
      simpa using (div_le_div_of_nonneg_right hbr (by positivity : 0 ≤ (4 : ℝ) ^ (r + 2))))
  have depart_le (s : ℕ) : 1 / (2 : ℝ) ^ (s + 2) ≤
      16 / ((s : ℝ) + 1) * w (0, s) (0, 0) := by
    have hs : 0 < (s : ℝ) + 1 := by positivity
    simp only [w, Nat.zero_le, and_self, if_true, Nat.sub_zero, Nat.zero_add,
      show 1 + (s + 2) = s + 3 by omega, show (4 : ℝ) ^ 2 = 16 by norm_num,
      Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat]
    rw [show 16 / ((s : ℝ) + 1) * (((s : ℝ) + 3) / 16 / 2 ^ (s + 2)) =
        (((s : ℝ) + 3) / 2 ^ (s + 2)) / ((s : ℝ) + 1) by ring]
    exact (le_div_iff₀ hs).2 (by
      rw [div_mul_eq_mul_div, mul_comm (1 : ℝ)]
      simpa using (div_le_div_of_nonneg_right (by linarith : (s : ℝ) + 1 ≤ (s : ℝ) + 3)
        (by positivity : 0 ≤ (2 : ℝ) ^ (s + 2))))
  have hcomp (p : ℕ × ℕ) (hp : M ≤ p.1 ∨ M ≤ p.2) :
      f p ≤ (64 / ((M : ℝ) + 1)) * g p := by
    exact tail_term_le M p.1 p.2 _ _ _ _ _ (by positivity) (hw _ _) (hw _ _) (hk _ _)
      (enter_le _) (depart_le _) hp
  have hsum : (∑ p ∈ (range N) ×ˢ (range N), f p) =
      (a (n + 1) : ℝ) / (2 : ℝ) ^ (6 * (n + 1)) :=
    hexpand n N (le_max_right _ _)
  have hrect : (∑ r ∈ range M, ∑ s ∈ range M, f (r, s)) =
      ∑ p ∈ (range M) ×ˢ (range M), f p := (sum_product ..).symm
  change (∑ r ∈ range M, ∑ s ∈ range M, f (r, s)) ≤ _ ∧
    _ ≤ (∑ r ∈ range M, ∑ s ∈ range M, f (r, s)) + _
  rw [hrect, ← hsum]
  exact truncate_square M N (le_max_left _ _) f g _ _ hf hg (by positivity) hcomp (hpad n N)

end OMA.R_oeis_a361190_R2_H1_R1
