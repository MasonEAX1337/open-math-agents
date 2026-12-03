import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @MasonEAX1337

/-!
# Consecutive factors near the prime endpoint

For close coprime divisors u < v of a reduced quotient q, write q = u*v*c.
The crossed strict inequality gives c*v*(v-u) < n-q. If the squared
deficit is at most 2*q, the cofactor and the divisor gap are both one.
A counterexample must therefore have a product of consecutive integers
among the reduced quotients for each prime in the larger window. Since
such a product is even, the odd prime determines which coordinate can
supply it. All distinct scales for a given reduced pair must have the
same ratio, which bounds the number of scales by two. The spacing of
consecutive products permits at most one doubled pair. The lower count
then forces every reduced pair in the interval to occur, which excludes
a prime quotient at least half the cardinality.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

private theorem pronic_even (k : ℕ) : Even (k * (k + 1)) := Nat.even_mul_succ_self k

private theorem pronic_injective : Function.Injective (fun k : ℕ => k * (k + 1)) := by
  apply StrictMono.injective
  intro u v huv
  exact (Nat.mul_lt_mul_of_pos_right huv (by omega : 0 < u + 1)).trans_le
    (Nat.mul_le_mul_left v (by omega))

private theorem same_pronic {a b k l : ℕ} (hodd : Odd (a + b))
    (hk : a = k * (k + 1) ∨ b = k * (k + 1))
    (hl : a = l * (l + 1) ∨ b = l * (l + 1)) : k = l := by
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · exact pronic_injective (hk.symm.trans hl)
  · have ha : Even a := by rw [hk]; exact pronic_even k
    have hb : Even b := by rw [hl]; exact pronic_even l
    exact (Nat.not_even_iff_odd.mpr hodd (ha.add hb)).elim
  · have ha : Even a := by rw [hl]; exact pronic_even l
    have hb : Even b := by rw [hk]; exact pronic_even k
    exact (Nat.not_even_iff_odd.mpr hodd (ha.add hb)).elim
  · exact pronic_injective (hk.symm.trans hl)

private theorem card_le_two_of_ratios {S : Finset ℕ} {a b : ℕ} (hodd : Odd (a + b))
    (hpos : ∀ d ∈ S, 0 < d)
    (hratio : ∀ d ∈ S, ∀ e ∈ S, d < e →
      ∃ k : ℕ, (a = k * (k + 1) ∨ b = k * (k + 1)) ∧ d * (k + 1) = e * k) :
    S.card ≤ 2 := by
  by_cases hS : S.Nonempty
  · let d := S.min' hS
    have hd : d ∈ S := S.min'_mem hS
    have hErase : (S.erase d).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro e he f hf
      obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
      obtain ⟨hnf, hf⟩ := Finset.mem_erase.mp hf
      have hde : d < e := lt_of_le_of_ne (S.min'_le e he) (Ne.symm hne)
      have hdf : d < f := lt_of_le_of_ne (S.min'_le f hf) (Ne.symm hnf)
      obtain ⟨k, hk, hre⟩ := hratio d hd e he hde
      obtain ⟨l, hl, hrf⟩ := hratio d hd f hf hdf
      have hkl := same_pronic hodd hk hl
      subst l
      have hkPos : 0 < k := by
        by_contra! h
        have hk0 : k = 0 := by omega
        simp [hk0, (hpos d hd).ne'] at hre
      exact Nat.eq_of_mul_eq_mul_right hkPos (hre.symm.trans hrf)
    rw [Finset.card_erase_of_mem hd] at hErase
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]


private theorem pronic_mono : Monotone (fun k : ℕ => k * (k + 1)) := by
  intro a b hab
  exact Nat.mul_le_mul hab (Nat.succ_le_succ hab)

private theorem no_larger_pronic {k l lo W : ℕ} (hk : lo ≤ k*(k+1))
    (hl : l*(l+1) < lo+W) (hW : W^2 ≤ 2*lo) (hkl : k < l) : False := by
  have hgap : k*(k+1) + 2*(k+1) ≤ l*(l+1) := by
    calc
      k*(k+1) + 2*(k+1) = (k+1)*((k+1)+1) := by ring
      _ ≤ l*(l+1) := pronic_mono hkl
  have hlen : 2*(k+1) ≤ W := by omega
  have hlen2 := Nat.pow_le_pow_left hlen 2
  have hlow2 : 2*lo ≤ 2*(k*(k+1)) := Nat.mul_le_mul_left 2 hk
  have hcontra := hlen2.trans (hW.trans hlow2)
  nlinarith

private theorem unique_product {k l lo W : ℕ}
    (hk : k*(k+1) ∈ Finset.Ico lo (lo+W))
    (hl : l*(l+1) ∈ Finset.Ico lo (lo+W))
    (hW : W^2 ≤ 2*lo) : k = l := by
  obtain ⟨hklo, hkhi⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hllo, hlhi⟩ := Finset.mem_Ico.mp hl
  rcases lt_trichotomy k l with h | h | h
  · exact (no_larger_pronic hklo hlhi hW h).elim
  · exact h
  · exact (no_larger_pronic hllo hkhi hW h).elim

private theorem unique_slot {n p y z k l : ℕ}
    (hp : n ≤ p)
    (hy : y ∈ Finset.Icc (p/2+1) (n-1))
    (hz : z ∈ Finset.Icc (p/2+1) (n-1))
    (hk : y = k*(k+1) ∨ p-y = k*(k+1))
    (hl : z = l*(l+1) ∨ p-z = l*(l+1))
    (hW : (2*n-p-1)^2 ≤ 2*(p+1-n)) : y = z := by
  obtain ⟨hyLo, hyHi⟩ := Finset.mem_Icc.mp hy
  obtain ⟨hzLo, hzHi⟩ := Finset.mem_Icc.mp hz
  have hk' : k*(k+1) ∈ Finset.Ico (p+1-n) ((p+1-n)+(2*n-p-1)) := by
    apply Finset.mem_Ico.mpr
    rcases hk with hk | hk <;> omega
  have hl' : l*(l+1) ∈ Finset.Ico (p+1-n) ((p+1-n)+(2*n-p-1)) := by
    apply Finset.mem_Ico.mpr
    rcases hl with hl | hl <;> omega
  have he := unique_product hk' hl' hW
  subst l
  rcases hk with hk | hk <;> rcases hl with hl | hl <;> omega

private theorem all_used_of_one_repeat {α : Type*} [DecidableEq α]
    {S : Finset α} {count : α → ℕ} (hcap : ∀ x ∈ S, count x ≤ 2)
    (hunique : ∀ x ∈ S, ∀ y ∈ S, 1 < count x → 1 < count y → x = y)
    (hlower : S.card + 1 ≤ ∑ x ∈ S, count x) :
    ∀ x ∈ S, 0 < count x := by
  intro x hx
  by_contra! hmiss
  have hzero : count x = 0 := by omega
  by_cases hr : ∃ r ∈ S, 1 < count r
  · obtain ⟨r, hr, hr2⟩ := hr
    have hrx : r ≠ x := by
      intro h
      rw [h, hzero] at hr2
      omega
    have hrem : r ∈ S.erase x := Finset.mem_erase.mpr ⟨hrx, hr⟩
    have hsum : (∑ y ∈ (S.erase x).erase r, count y) ≤ ((S.erase x).erase r).card := by
      calc
        _ ≤ ∑ y ∈ (S.erase x).erase r, (1 : ℕ) := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          obtain ⟨hyr, hy⟩ := Finset.mem_erase.mp hy
          have hyS := Finset.mem_of_mem_erase hy
          by_contra! h2
          exact hyr (hunique y hyS r hr h2 hr2)
        _ = _ := by simp
    have hsX := Finset.sum_erase_add S count hx
    have hsR := Finset.sum_erase_add (S.erase x) count hrem
    rw [Finset.card_erase_of_mem hrem, Finset.card_erase_of_mem hx] at hsum
    have hcapR := hcap r hr
    have hcard : 2 ≤ S.card := by
      have := Finset.card_pos.mpr ⟨r,hrem⟩
      rw [Finset.card_erase_of_mem hx] at this
      omega
    omega
  · push Not at hr
    have hsum : (∑ y ∈ S, count y) ≤ S.card := by
      calc
        _ ≤ ∑ y ∈ S, (1 : ℕ) := Finset.sum_le_sum hr
        _ = _ := by simp
    omega


private theorem scale_count {A : Finset ℕ} {p : ℕ}
    (hsmall : ∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < A.card)
    (hmany : A.card-p/2 ≤ ((A ×ˢ A).filter (fun z =>
      z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)).card) :
    A.card-p/2 ≤ ∑ y ∈ Finset.Icc (p/2+1) (A.card-1),
      ((A.image (fun z => z/y)).filter (fun d => d*(p-y) ∈ A ∧ d*y ∈ A)).card := by
  let C := (A ×ˢ A).filter (fun z => z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)
  let S := Finset.Icc (p/2+1) (A.card-1)
  let scale (y : ℕ) := (A.image (fun z => z/y)).filter (fun d => d*(p-y) ∈ A ∧ d*y ∈ A)
  let small (z : ℕ × ℕ) := z.1 / z.1.gcd z.2
  let large (z : ℕ × ℕ) := z.2 / z.1.gcd z.2
  let g (z : ℕ × ℕ) := z.1.gcd z.2
  let f (z : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨large z, g z⟩
  have recoverSmall (z : ℕ × ℕ) : g z * small z = z.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have recoverLarge (z : ℕ × ℕ) : g z * large z = z.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have info {z : ℕ × ℕ} (hz : z ∈ C) :
      z.1 ∈ A ∧ z.2 ∈ A ∧ small z < large z ∧ small z + large z = p := by
    obtain ⟨hm, hlt, hsum⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    refine ⟨ha, hb, ?_, hsum⟩
    by_contra! h
    have hle := Nat.mul_le_mul_left (g z) h
    rw [recoverSmall, recoverLarge] at hle
    exact hlt.not_ge hle
  have hcard : C.card ≤ (S.sigma scale).card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      obtain ⟨ha, hb, hlt, hsum⟩ := info hz
      have hzlt : large z < A.card := by
        simpa [large, Nat.gcd_comm] using hsmall z.2 hb z.1 ha
      have hsub : p-large z = small z := by omega
      have hsmallA : g z * (p-large z) ∈ A := by rwa [hsub, recoverSmall]
      have hlargeA : g z * large z ∈ A := by rwa [recoverLarge]
      have hg : g z = z.2 / large z := by
        have hlp : 0 < large z := by omega
        rw [← Nat.mul_div_cancel (g z) hlp, recoverLarge]
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · change large z ∈ Finset.Icc (p/2+1) (A.card-1)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · change g z ∈ scale (large z)
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z.2, hb, hg.symm⟩, hsmallA, hlargeA⟩
    · intro z hz w hw heq
      have hlarge : large z = large w := congrArg Sigma.fst heq
      have hg : g z = g w := congrArg (fun s : Σ _ : ℕ, ℕ => s.2) heq
      have hsumZ := (info hz).2.2.2
      have hsumW := (info hw).2.2.2
      have hsmallEq : small z = small w := by omega
      exact Prod.ext
        ((recoverSmall z).symm.trans (by simpa only [hg, hsmallEq] using recoverSmall w))
        ((recoverLarge z).symm.trans (by simpa only [hg, hlarge] using recoverLarge w))
  rw [Finset.card_sigma] at hcard
  exact hmany.trans hcard


def H1 : Prop :=
  ∀ (A : Finset ℕ) (a b d e : ℕ), 0 < a → 0 < b → a.Coprime b → Odd (a + b) →
    A.card ^ 2 < 2 * a ^ 2 → 0 < d → d < e →
    d * b ∈ A → d * a ∈ A → e * b ∈ A → e * a ∈ A →
    (A.card - a)^2 ≤ 2*a → (A.card - b)^2 ≤ 2*b →
    (∃ k : ℕ, (a = k*(k+1) ∨ b = k*(k+1)) ∧ d*(k+1) = e*k) ∨
      (∃ x ∈ A, ∃ y ∈ A, (x.gcd y : ℚ) ≤ (x / A.card : ℚ))

def H2 : Prop :=
  ∀ (A : Finset ℕ), 1000000 < A.card → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    (∃ p q r s t : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧
      p ≠ q ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r ∧
      t ≠ p ∧ t ≠ q ∧ t ≠ r ∧ t ≠ s ∧
      (∃ a ∈ A, p ∣ a) ∧ (∃ b ∈ A, q ∣ b) ∧ (∃ c ∈ A, r ∣ c) ∧
      (∃ d ∈ A, s ∣ d) ∧ (∃ e ∈ A, t ∣ e)) →
    A.card ≤ (∏ p ∈ A.biUnion Nat.primeFactors, Nat.clog p A.card) →
    (∀ m : ℕ, 0 < m → A.card ≤ m + 1 → (A.filter (m.Coprime ·)).card ≤ m.totient) →
    (∃ a ∈ A, 2 ∣ a) →
    (∀ p : ℕ, p.Prime → A.card ≤ p → p < 2 * A.card →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x < A.card ∧ y < A.card ∧ x + y = p ∧
        (∀ q : ℕ, q.Prime → (q ∣ x ∨ q ∣ y) → 2 * q < A.card)) →
    (∀ p : ℕ, p.Prime → A.card ≤ p → p < 2 * A.card →
      A.card - p / 2 ≤ ((A ×ˢ A).filter (fun z =>
      z.1 < z.2 ∧ z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p)).card ∧
      (∃ x y d e : ℕ, 0 < x ∧ x < y ∧ y < A.card ∧ x + y = p ∧
      0 < d ∧ 0 < e ∧ d ≠ e ∧ d * x ∈ A ∧ d * y ∈ A ∧ e * x ∈ A ∧ e * y ∈ A)) →
    ¬(2 * A.card - 1).Prime →
    ¬(2 * A.card - 3).Prime →
    (12 ≤ A.card → ¬(2 * A.card - 5).Prime) →
    (∀ p k : ℕ, p.Prime → A.card ≤ p → p < 2 * A.card →
      2 ≤ k → k * (k - 1) ≤ A.card → 2 * A.card ≤ p + k + 1 → False) →
    (∀ p : ℕ, p.Prime → A.card ≤ p → p < 2*A.card →
      A.card^2 < 2*(p/2+1)^2 → (2*A.card-p-1)^2 ≤ 2*(p+1-A.card) →
      (∃ k : ℕ, p+1-A.card ≤ k*(k+1) ∧ k*(k+1) < A.card) ∧
      (∀ y ∈ Finset.Icc (p/2+1) (A.card-1),
        ((A.image (fun z => z/y)).filter (fun d => d*(p-y) ∈ A ∧ d*y ∈ A)).card ≤ 2) ∧
      (∀ q ∈ Finset.Icc (p+1-A.card) (A.card-1), A.card ≤ 2*q → ¬q.Prime)) →
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro htight hremaining A hlarge hzero hne hnorm hsmooth hfactors hbox hresidues
    heven hPair hcount hprev hnoThree hnoFive hwindow
  by_contra hbad
  let slotScales (A : Finset ℕ) (x y : ℕ) : Finset ℕ :=
    (A.image (fun z => z / y)).filter (fun d => d*x ∈ A ∧ d*y ∈ A)
  have ratios {p y : ℕ} (hp : p.Prime) (hpLo : A.card ≤ p)
      (hpSq : A.card^2 < 2*(p/2+1)^2)
      (hpDeficit : (2*A.card-p-1)^2 ≤ 2*(p+1-A.card))
      (hy : y ∈ Finset.Icc (p/2+1) (A.card-1)) :
      ∀ d ∈ slotScales A (p-y) y, ∀ e ∈ slotScales A (p-y) y, d < e →
        ∃ k : ℕ, (y=k*(k+1) ∨ p-y=k*(k+1)) ∧ d*(k+1)=e*k := by
    obtain ⟨hylo, hyhi⟩ := Finset.mem_Icc.mp hy
    intro d hd e he hde
    obtain ⟨hdx, hdy⟩ := (Finset.mem_filter.mp hd).2
    obtain ⟨hex, hey⟩ := (Finset.mem_filter.mp he).2
    have hdp : 0 < d := by
      by_contra! h
      have h' : d = 0 := by omega
      exact hzero (by simpa [h'] using hdy)
    have hsum : y + (p-y) = p := by omega
    have hcop : y.Coprime (p-y) := by
      have hg : y.gcd (p-y) ∣ p := by
        have hdvd := Nat.dvd_add (Nat.gcd_dvd_left y (p-y)) (Nat.gcd_dvd_right y (p-y))
        rwa [hsum] at hdvd
      rcases (Nat.dvd_prime hp).mp hg with h | h
      · exact h
      · have hle := Nat.gcd_le_left (p-y) (show 0 < y by omega)
        omega
    have hodd : Odd (y+(p-y)) := by rw [hsum]; exact hp.odd_of_ne_two (by omega)
    have hysq : A.card^2 < 2*y^2 :=
      hpSq.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hylo _))
    have deficit {q : ℕ} (hql : p + 1 - A.card ≤ q) :
        (A.card-q)^2 ≤ 2*q := by
      calc
        (A.card-q)^2 ≤ (2*A.card-p-1)^2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ 2*(p+1-A.card) := hpDeficit
        _ ≤ 2*q := Nat.mul_le_mul_left 2 hql
    exact (htight A y (p-y) d e (by omega) (by omega) hcop hodd hysq hdp hde
      hdx hdy hex hey (deficit (by omega)) (deficit (by omega))).resolve_right hbad
  have scales {x y d : ℕ} (hy : 0 < y) (hxA : d*x ∈ A) (hyA : d*y ∈ A) :
      d ∈ slotScales A x y :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨d*y, hyA, Nat.mul_div_cancel _ hy⟩, hxA, hyA⟩
  have cap {p : ℕ} (hp : p.Prime) (hpLo : A.card ≤ p)
      (hpSq : A.card^2 < 2*(p/2+1)^2)
      (hpDeficit : (2*A.card-p-1)^2 ≤ 2*(p+1-A.card)) :
      ∀ y ∈ Finset.Icc (p/2+1) (A.card-1), (slotScales A (p-y) y).card ≤ 2 := by
    intro y hy
    have hY := Finset.mem_Icc.mp hy
    have hsum : y + (p-y) = p := by omega
    have hodd : Odd (y+(p-y)) := by rw [hsum]; exact hp.odd_of_ne_two (by omega)
    apply card_le_two_of_ratios hodd ?_ (ratios hp hpLo hpSq hpDeficit hy)
    intro d hd
    have hdy := (Finset.mem_filter.mp hd).2.2
    by_contra! h
    have hz : d = 0 := by omega
    exact hzero (by simpa [hz] using hdy)
  apply hbad (hremaining A hlarge hzero hne hnorm hsmooth hfactors hbox hresidues
    heven hPair hcount hprev hnoThree hnoFive hwindow ?_)
  intro p hp hpLo hpHi hpSq hpDeficit
  refine ⟨?_, cap hp hpLo hpSq hpDeficit, ?_⟩
  · obtain ⟨x, y, d, e, hx, hxy, hy, hsum, hd, he, hde, hdx, hdy, hex, hey⟩ :=
      (hcount p hp hpLo hpHi).2
    have hyMem : y ∈ Finset.Icc (p/2+1) (A.card-1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hxEq : p-y = x := by omega
    have hdMem : d ∈ slotScales A (p-y) y := hxEq ▸ scales (hx.trans hxy) hdx hdy
    have heMem : e ∈ slotScales A (p-y) y := hxEq ▸ scales (hx.trans hxy) hex hey
    have pair : ∃ k : ℕ, y=k*(k+1) ∨ p-y=k*(k+1) := by
      rcases lt_or_gt_of_ne hde with h | h
      · obtain ⟨k, hk, _⟩ := ratios hp hpLo hpSq hpDeficit hyMem d hdMem e heMem h
        exact ⟨k, hk⟩
      · obtain ⟨k, hk, _⟩ := ratios hp hpLo hpSq hpDeficit hyMem e heMem d hdMem h
        exact ⟨k, hk⟩
    obtain ⟨k, hk | hk⟩ := pair
    · exact ⟨k, by omega, by omega⟩
    · exact ⟨k, by omega, by omega⟩
  · intro q hq hqSize hqPrime
    let S := Finset.Icc (p/2+1) (A.card-1)
    let count (y : ℕ) := (slotScales A (p-y) y).card
    have hquot {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : a / a.gcd b < A.card := by
      by_contra! happ
      have hmul := Nat.mul_le_mul_left (a.gcd b) happ
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)] at hmul
      have hcard : (0 : ℚ) < A.card := by exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
      exact hbad ⟨a, ha, b, hb, (le_div_iff₀ hcard).mpr (by exact_mod_cast hmul)⟩
    have hlower : S.card + 1 ≤ ∑ y ∈ S, count y := by
      have hsum := scale_count (fun _ ha _ hb => hquot ha hb) (hcount p hp hpLo hpHi).1
      have hcard : S.card + 1 = A.card-p/2 := by
        dsimp [S]
        rw [Nat.card_Icc]
        omega
      rw [hcard]
      exact hsum
    have hparam {y : ℕ} (hy : y ∈ S) (h2 : 1 < count y) :
        ∃ k : ℕ, y = k*(k+1) ∨ p-y = k*(k+1) := by
      obtain ⟨d, e, hd, he, hne⟩ := Finset.one_lt_card_iff.mp h2
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨k, hk, _⟩ := ratios hp hpLo hpSq hpDeficit hy d hd e he h
        exact ⟨k,hk⟩
      · obtain ⟨k, hk, _⟩ := ratios hp hpLo hpSq hpDeficit hy e he d hd h
        exact ⟨k,hk⟩
    have hunique : ∀ y ∈ S, ∀ z ∈ S, 1 < count y → 1 < count z → y = z := by
      intro y hy z hz hy2 hz2
      obtain ⟨k,hk⟩ := hparam hy hy2
      obtain ⟨l,hl⟩ := hparam hz hz2
      exact unique_slot hpLo hy hz hk hl hpDeficit
    have used := all_used_of_one_repeat (cap hp hpLo hpSq hpDeficit) hunique hlower
    obtain ⟨hqLo,hqHi⟩ := Finset.mem_Icc.mp hq
    by_cases hqHalf : p/2 < q
    · have hqMem : q ∈ S := Finset.mem_Icc.mpr ⟨by omega,hqHi⟩
      obtain ⟨d,hd⟩ := Finset.card_pos.mp (used q hqMem)
      have hdq := (Finset.mem_filter.mp hd).2.2
      exact (hsmooth _ hdq q hqPrime (dvd_mul_of_dvd_right (dvd_refl q) d)).not_ge hqSize
    · have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have hqMem : p-q ∈ S := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨d,hd⟩ := Finset.card_pos.mp (used (p-q) hqMem)
      have hdq := (Finset.mem_filter.mp hd).2.1
      rw [show p-(p-q)=q by omega] at hdq
      exact (hsmooth _ hdq q hqPrime (dvd_mul_of_dvd_right (dvd_refl q) d)).not_ge hqSize

end OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
