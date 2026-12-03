import OMAReductions.R_oeis_a331807_R1_H2_R1_H2_R1

-- Credit: @MasonEAX1337

namespace OMA.R_oeis_a331807_R1_H2_R1_H2_R1_H1_R1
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
  ∀ n : ℕ, 256 ≤ n → n < 388 → ¬ n.Prime →
    (screened n).card < (primeDigits n).card

def H2 : Prop :=
  ∀ n : ℕ, 388 ≤ n → n < 520 → ¬ n.Prime →
    (screened n).card < (primeDigits n).card

def H3 : Prop :=
  ∀ n : ℕ, 520 ≤ n → n < 652 → ¬ n.Prime →
    (screened n).card < (primeDigits n).card

def H4 : Prop :=
  ∀ n : ℕ, 652 ≤ n → n < 784 → ¬ n.Prime →
    (screened n).card < (primeDigits n).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a331807_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 i hncomp
  let n := 256 + (i : ℕ)
  have hlo : 256 ≤ n := by dsimp [n]; omega
  have hhi : n < 784 := by
    have hi := i.isLt
    dsimp [n]
    omega
  change (screened n).card < (primeDigits n).card
  by_cases cap1 : n < 388
  · exact h1 n (by omega) cap1 hncomp
  by_cases cap2 : n < 520
  · exact h2 n (by omega) cap2 hncomp
  by_cases cap3 : n < 652
  · exact h3 n (by omega) cap3 hncomp
  exact h4 n (by omega) hhi hncomp

end OMA.R_oeis_a331807_R1_H2_R1_H2_R1_H1_R1
