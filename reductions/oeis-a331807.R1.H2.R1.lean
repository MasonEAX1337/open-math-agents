import OMAReductions.R_oeis_a331807_R1
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Credit: @MasonEAX1337

/-!
A collision in base n has coordinates t, k with k dividing n * t.
The divisor pair fixes its digit, so collision digits can be generated
without scanning all earlier bases. The sieve discards digits with a prime factor below the larger of 20 and
twice the square root of n plus one.

The finite range can be checked directly. For the remaining composite bases,
it suffices for the prime count to exceed the screened collision count.
-/

namespace OMA.R_oeis_a331807_R1_H2_R1

def H1 : Prop :=
  let width := fun m : ℕ => max 3 (Nat.sqrt m / 7)
  ∀ n : Fin 256, 24 ≤ (n : ℕ) → ¬ (n : ℕ).Prime →
    ∃ b : Fin (n : ℕ),
      (b : ℕ) ^ 2 < 4 * (n : ℕ) * width n ∧ ((n : ℕ) * (n + b) + 1).Prime ∧
      ∀ (t : Fin (width n)) (k : Fin (n : ℕ)),
        0 < (t : ℕ) → 0 < (k : ℕ) → (k : ℕ) + 2 ≤ n →
        (n : ℕ) * t = (k : ℕ) * (k + (b : ℕ) + t) → ¬ ((n : ℕ) - k).Prime →
        (b : ℕ) + 2 * k + t < (n : ℕ) - k →
        4 * ((n : ℕ) - k) * width ((n : ℕ) - k) ≤ ((b : ℕ) + 2 * k + t) ^ 2

def H2 : Prop :=
  let width := fun m : ℕ => max 3 (Nat.sqrt m / 7)
  ∀ n : ℕ, 256 ≤ n → ¬ n.Prime →
    let primeDigits := (Finset.range n).filter fun b =>
      b ^ 2 < 4 * n * width n ∧ (n * (n + b) + 1).Prime
    let collisionDigits :=
      (Finset.Ioo 0 (width n)).biUnion fun t =>
        ((n * t).divisors.filter fun k =>
          0 < k ∧ k + 2 ≤ n ∧ k + t ≤ n * t / k ∧ ¬ (n - k).Prime ∧
            n * t / k + k < n - k ∧
            (n * t / k + k) ^ 2 < 4 * (n - k) * width (n - k)).image
          fun k => n * t / k - (k + t)
    let screened := collisionDigits.filter fun b =>
      ∀ q : Fin (max 20 (2 * Nat.sqrt n + 1)), (q : ℕ).Prime → ¬ (q : ℕ) ∣ n * (n + b) + 1
    screened.card < primeDigits.card

private theorem avoids_small_divisors {n b : ℕ} (hn : 24 ≤ n) (hp : (n * (n + b) + 1).Prime) :
    ∀ q : Fin (max 20 (2 * Nat.sqrt n + 1)), (q : ℕ).Prime → ¬ (q : ℕ) ∣ n * (n + b) + 1 := by
  intro q hq hd
  have hlt : (q : ℕ) < n * (n + b) + 1 := by
    have hsmall := q.isLt
    have hroot := Nat.sqrt_le_self n
    have hcap : max 20 (2 * Nat.sqrt n + 1) ≤ 2 * n + 1 := by omega
    exact hsmall.trans_le (hcap.trans (by
      have hmul : 2 * n ≤ n * (n + b) := by
        rw [Nat.mul_comm 2 n]
        exact Nat.mul_le_mul_left n (by omega)
      omega))
  rcases (Nat.dvd_prime hp).mp hd with hone | heq
  · exact hq.ne_one hone
  · exact hlt.ne heq

theorem main : H1 → H2 → OMA.R_oeis_a331807_R1.H2 := by
  intro small large
  let width := fun m : ℕ => max 3 (Nat.sqrt m / 7)
  change ∀ n : ℕ, 24 ≤ n → ¬ n.Prime →
    ∃ b < n, b ^ 2 < 4 * n * width n ∧ (n * (n + b) + 1).Prime ∧
      ∀ t k : ℕ, 0 < t → t < width n → 0 < k → k + 2 ≤ n →
        n * t = k * (k + b + t) → ¬ (n - k).Prime →
        b + 2 * k + t < n - k →
        4 * (n - k) * width (n - k) ≤ (b + 2 * k + t) ^ 2
  intro n hn hc
  by_cases h : n < 256
  · obtain ⟨b, hbw, hbp, hsafe⟩ := small ⟨n, h⟩ hn hc
    refine ⟨b, b.isLt, hbw, hbp, ?_⟩
    intro t k ht htt hk hkn heq hnc he
    exact hsafe ⟨t, htt⟩ ⟨k, by change k < n; omega⟩ ht hk hkn heq hnc he
  · let primeDigits := (Finset.range n).filter fun b =>
      b ^ 2 < 4 * n * width n ∧ (n * (n + b) + 1).Prime
    let collisionDigits :=
      (Finset.Ioo 0 (width n)).biUnion fun t =>
        ((n * t).divisors.filter fun k =>
          0 < k ∧ k + 2 ≤ n ∧ k + t ≤ n * t / k ∧ ¬ (n - k).Prime ∧
            n * t / k + k < n - k ∧
            (n * t / k + k) ^ 2 < 4 * (n - k) * width (n - k)).image
          fun k => n * t / k - (k + t)
    let screened := collisionDigits.filter fun b =>
      ∀ q : Fin (max 20 (2 * Nat.sqrt n + 1)), (q : ℕ).Prime → ¬ (q : ℕ) ∣ n * (n + b) + 1
    have hcount : screened.card < primeDigits.card := large n (by omega) hc
    obtain ⟨b, hp, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
    obtain ⟨hbn, hbw, hbp⟩ := Finset.mem_filter.mp hp
    refine ⟨b, Finset.mem_range.mp hbn, hbw, hbp, ?_⟩
    intro t k ht htt hk hkn heq hnc he
    by_contra! hw
    apply hgood
    have hd : k ∈ (n * t).divisors :=
      Nat.mem_divisors.mpr ⟨⟨k + b + t, heq⟩, (Nat.mul_pos (by omega) ht).ne'⟩
    have hm : n * t / k = k + b + t := by
      rw [heq, Nat.mul_div_cancel_left _ hk]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ioo.mpr ⟨ht, htt⟩, ?_⟩,
      avoids_small_divisors hn hbp⟩
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_filter.mpr ⟨hd, hk, hkn, by omega, hnc, ?_, ?_⟩, by omega⟩
    · omega
    · rwa [show n * t / k + k = b + 2 * k + t by omega]

end OMA.R_oeis_a331807_R1_H2_R1
