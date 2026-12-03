import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-!
# Divide the numerical prime-window range into three certificates
-/

-- Credit: @MasonEAX1337

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 125453692 ≤ n → n ≤ 129973492 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H2 : Prop :=
  ∀ n : ℕ, 129973493 ≤ n → n ≤ 134573621 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

def H3 : Prop :=
  ∀ n : ℕ, 134573622 ≤ n → n ≤ 139259474 →
    ∃ p k : ℕ, p.Prime ∧ n ≤ p ∧ p < 2*n ∧ 2 ≤ k ∧ k*(k-1) ≤ n ∧ 2*n ≤ p+k+1

theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 n hlo hhi
  by_cases h1hi : n ≤ 129973492
  · exact h1 n (by omega) h1hi
  by_cases h2hi : n ≤ 134573621
  · exact h2 n (by omega) h2hi
  exact h3 n (by omega) hhi

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
