import OMAReductions.R_oeis_a331807_R1_H2_R1

-- Credit: @MasonEAX1337

/-!
The sieve and divisor comparison is finite for the first 528 bases.
Separate these bases from the unrestricted comparison at bases at least 784.
-/

namespace OMA.R_oeis_a331807_R1_H2_R1_H2_R1
open Finset

private def width (m : ℕ) : ℕ := max 3 (m.sqrt / 7)

private def primeDigits (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun b =>
    b ^ 2 < 4*n*width n ∧ (n*(n+b)+1).Prime

private def collisionDigits (n : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (width n)).biUnion fun t =>
    ((n*t).divisors.filter fun k =>
      0 < k ∧ k+2 ≤ n ∧ k+t ≤ n*t/k ∧ ¬ (n-k).Prime ∧
      n*t/k+k < n-k ∧ (n*t/k+k)^2 < 4*(n-k)*width (n-k)).image
      fun k => n*t/k-(k+t)

private def screened (n : ℕ) : Finset ℕ :=
  (collisionDigits n).filter fun b =>
    ∀ q : Fin (max 20 (2 * Nat.sqrt n + 1)), (q : ℕ).Prime → ¬ (q : ℕ) ∣ n*(n+b)+1

def H1 : Prop :=
  ∀ i : Fin 528, ¬ Nat.Prime (256 + (i : ℕ)) →
    (screened (256 + (i : ℕ))).card < (primeDigits (256 + (i : ℕ))).card

def H2 : Prop :=
  ∀ n : ℕ, 784 ≤ n → ¬ n.Prime → (screened n).card < (primeDigits n).card

theorem main : H1 → H2 → OMA.R_oeis_a331807_R1_H2_R1.H2 := by
  intro finite tail n hn hc
  by_cases h : n < 784
  · let i : Fin 528 := ⟨n - 256, by omega⟩
    have hi : 256 + (i : ℕ) = n := by dsimp [i]; omega
    have certificate := finite i (by rwa [hi])
    rw [hi] at certificate
    exact certificate
  · exact tail n (by omega) hc

end OMA.R_oeis_a331807_R1_H2_R1_H2_R1
