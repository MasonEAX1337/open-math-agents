import OMAReductions.R_Erdos1135_erdos_1135_R3

/-!
Refine the forward sieve from eight to 24 accelerated Collatz steps.
For each residue, two evaluations suffice: the merged affine-iterate lemma
then proves descent for every number in that residue. Split the survivors
by their initial parity prefixes, corresponding to 3 and 7 modulo 8.
-/

namespace OMA.R_Erdos1135_erdos_1135_R3_H2_R1

open CollatzConjecture Function
open OMA.R_Erdos1135_erdos_1135_R3 (accelerated_iterate residue_affine)

private def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem descent_of_certificate {depth n j : ℕ} (hn : 1 < n) (hjd : j ≤ depth)
    (hstart : T^[j] ((n - 2) % 2 ^ depth + 2) < (n - 2) % 2 ^ depth + 2)
    (hone : T^[j] (2 ^ depth + ((n - 2) % 2 ^ depth + 2)) ≤
      2 ^ depth + T^[j] ((n - 2) % 2 ^ depth + 2)) :
    ∃ k, collatzStep^[k] n < n := by
  let base := (n - 2) % 2 ^ depth + 2
  let q := (n - 2) / 2 ^ depth
  have hnq : n = 2 ^ depth * q + base := by
    have h := Nat.mod_add_div (n - 2) (2 ^ depth)
    dsimp [base, q]
    omega
  change T^[j] base < base at hstart
  change T^[j] (2 ^ depth + base) ≤ 2 ^ depth + T^[j] base at hone
  let scale := 2 ^ (depth - j)
  have hscale : 2 ^ j * scale = 2 ^ depth := by
    dsimp [scale]
    rw [← pow_add, Nat.add_sub_of_le hjd]
  obtain ⟨slope, affine⟩ := residue_affine T (fun _ => rfl) j base
  have atScale := affine scale
  rw [hscale] at atScale
  have hbound : slope * scale ≤ 2 ^ depth := by omega
  have hiter : T^[j] n = slope * scale * q + T^[j] base := by
    calc
      T^[j] n = T^[j] (2 ^ j * (scale * q) + base) := by
        rw [← Nat.mul_assoc, hscale, ← hnq]
      _ = _ := by rw [affine, Nat.mul_assoc]
  obtain ⟨k, hk⟩ := accelerated_iterate T (fun _ => rfl) n j
  refine ⟨k, ?_⟩
  rw [hk, hiter]
  have hq := Nat.mul_le_mul_right q hbound
  omega

/-- The surviving classes with two initial odd accelerated steps and then an even step. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 9 = 5 → n % 8 = 3 →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191,
      207, 223, 231, 239, 251, 255] : List ℕ) →
    n % 2187 ∉ ([410, 1139] : List ℕ) →
    (let b := (n - 2) % (2 ^ 24) + 2
     ¬ ∃ j ≤ 24, T^[j] b < b ∧ T^[j] (2 ^ 24 + b) ≤ 2 ^ 24 + T^[j] b) →
    ∃ k, collatzStep^[k] n < n

/-- The surviving classes with at least three initial odd accelerated steps. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 9 = 5 → n % 8 = 7 →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191,
      207, 223, 231, 239, 251, 255] : List ℕ) →
    n % 2187 ∉ ([410, 1139] : List ℕ) →
    (let b := (n - 2) % (2 ^ 24) + 2
     ¬ ∃ j ≤ 24, T^[j] b < b ∧ T^[j] (2 ^ 24 + b) ≤ 2 ^ 24 + T^[j] b) →
    ∃ k, collatzStep^[k] n < n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R3.H2 := by
  intro three seven n hn h9 old h2187
  let b := (n - 2) % (2 ^ 24) + 2
  by_cases screened : ∃ j ≤ 24, T^[j] b < b ∧ T^[j] (2 ^ 24 + b) ≤ 2 ^ 24 + T^[j] b
  · obtain ⟨j, hj, hstart, hone⟩ := screened
    exact descent_of_certificate (depth := 24) hn hj hstart hone
  · have parity : n % 8 = 3 ∨ n % 8 = 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at old
      omega
    rcases parity with h3 | h7
    · exact three n hn h9 h3 old h2187 screened
    · exact seven n hn h9 h7 old h2187 screened

end OMA.R_Erdos1135_erdos_1135_R3_H2_R1
