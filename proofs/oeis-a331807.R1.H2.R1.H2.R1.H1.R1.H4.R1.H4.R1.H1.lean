import OMAReductions.R_oeis_a331807_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic

-- Credit: @MasonEAX1337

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

private theorem odd_dvd_doubleFactorial {d m : ℕ} (hd : 2 ≤ d) (ho : d % 2 = 1)
    (hlim : d ≤ 2*m+1) : d ∣ Nat.doubleFactorial (2*m+1) := by
  have hidx : d/2-1 < m := by omega
  have hz := Finset.dvd_prod_of_mem (fun i : ℕ => 2*(i+1)+1) (Finset.mem_range.mpr hidx)
  have eq : 2*(d/2-1+1)+1 = d := by omega
  rw [eq, ← Nat.doubleFactorial_eq_prod_odd] at hz
  exact hz

theorem prime_of_coprime_odd_product {p m : ℕ} (hp : 2 ≤ p)
    (hroot : Nat.sqrt p ≤ 2*m+1)
    (hcop : p.Coprime (2 * Nat.doubleFactorial (2*m+1))) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hds hdp
  let trial := 2 * Nat.doubleFactorial (2*m+1)
  have hcop' : p.Coprime trial := hcop
  have hnoTwo : ¬2 ∣ p := by
    intro htwo
    have hcommon := Nat.dvd_gcd htwo (show 2 ∣ trial from dvd_mul_right _ _)
    rw [hcop'.gcd_eq_one] at hcommon
    have := Nat.dvd_one.mp hcommon
    omega
  have hodd : d % 2 = 1 := by
    by_contra! h
    have hd0 : d % 2 = 0 := by omega
    exact hnoTwo ((Nat.dvd_of_mod_eq_zero hd0).trans hdp)
  have hdProd := odd_dvd_doubleFactorial hd hodd (hds.trans hroot)
  have hgcd := Nat.dvd_gcd hdp (show d ∣ trial from dvd_mul_of_dvd_right hdProd 2)
  rw [hcop'.gcd_eq_one] at hgcd
  have := Nat.dvd_one.mp hgcd
  omega

private theorem prime_of_trial_eq {p m trial : ℕ} (hp : 2 ≤ p)
    (hroot : Nat.sqrt p ≤ 2*m+1) (hprod : trial = 2 * Nat.doubleFactorial (2*m+1))
    (hcop : p.Coprime trial) : p.Prime := by
  exact prime_of_coprime_odd_product hp hroot ((congrArg (Nat.Coprime p) hprod).mp hcop)

private def trialProduct : ℕ := 3735322975166317039874015995187463537349421184791872907629178358337940977254973844870704306404340354936360898072920660979766455907841573610188387760258352485501412989515012584485026193749779824276083282868867642457222641436638798919731255528826726031685244218454459391974783316919166042406740307305349587209893687843177315950428097807783755810556316653390945632904459216912195218233038091621734258121161170295908922163676253497158501192346132063737308233587876604340220725509347769380483850963787647347832018152702221117290824445546237854172906507349410101076869585213705134159151709682781928354426505508030290530890523085915669941265149086856450494484977910615291112297144371899641582929984518472385212569532348576745149738162007676833275642591181641892744577384528795492350559768312495277761377463312187822996752798668242780683254573905411623201288123896550723457503274903025450164753938301120077881572751259963031558558792170772396702304640181957176860203353408459790228701772998262912011772780668692440477159061083324396076058168058894522540448071168824324780654245001525002597004983880526954213002848614626204216613902240593020794548300507192499756315809224838339708724022594631474836697939923979057165432652066676191782618687542526960723459851449925758391759736897512022161224655770178067741396185714865025875673502218515666045342714402575589178535815909658031724602576602265920424267567625339100094048958022874273865454597398638725280761718750

set_option maxRecDepth 30000 in
private theorem trialProduct_eq : trialProduct = 2 * Nat.doubleFactorial (2*554+1) := by
  decide +kernel

private def primeDigitsFast (n : ℕ) : Finset ℕ :=
  (Finset.range 100).filter fun b =>
    b^2 < 4*n*width n ∧ (n*(n+b)+1).Coprime trialProduct

private theorem primeDigitsFast_sub {n : ℕ} (hn : 256 ≤ n) (hN : n < 784) :
    primeDigitsFast n ⊆ primeDigits n := by
  intro b hb
  obtain ⟨brange, bwindow, bc⟩ := Finset.mem_filter.mp hb
  have hb100 := Finset.mem_range.mp brange
  have bBound : b < n := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bBound, bwindow, ?_⟩
  have hlt : n*(n+b)+1 < 1110^2 := by
    have hle : n*(n+b) ≤ 783*(783+783) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsmall : (n*(n+b)+1).sqrt ≤ 2*554+1 :=
    Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt)
  have hmul : 1*1 ≤ n*(n+b) := Nat.mul_le_mul (by omega) (by omega)
  have hpos : 2 ≤ n*(n+b)+1 := by omega
  exact prime_of_trial_eq hpos hsmall trialProduct_eq bc


private def cheapCollisions (n : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (width n)).biUnion fun t =>
    ((Finset.range 40).filter fun k =>
      0 < k ∧ k+2 ≤ n ∧ k ∣ n*t ∧ k+t ≤ n*t/k ∧
      n*t/k+k < n-k ∧ (n*t/k+k)^2 < 4*(n-k)*width (n-k)).image
      fun k => n*t/k-(k+t)

private theorem collisionDigits_sub {n : ℕ} (hN : n < 784) :
    collisionDigits n ⊆ cheapCollisions n := by
  intro b hb
  obtain ⟨t, htm, hb⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨k, hkm, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hd, hkp, hkn, hkt, _, h1, h2⟩ := Finset.mem_filter.mp hkm
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hs : n.sqrt < 28 := Nat.sqrt_lt'.mpr (by omega)
  have hw : width n = 3 := by
    dsimp only [width]
    exact max_eq_left (by omega)
  have ht : t ≤ 2 := by
    have h := (Finset.mem_Ioo.mp htm).2
    rw [hw] at h
    omega
  have hmul : k * (n*t/k) = n*t := Nat.mul_div_cancel' hdiv
  have hsq : k*k ≤ n*t := by
    calc
      k*k ≤ k*(n*t/k) := Nat.mul_le_mul_left _ (by omega)
      _ = n*t := hmul
  have hnt : n*t ≤ 783*2 := Nat.mul_le_mul (by omega) ht
  have hk : k < 40 := by
    by_contra! h
    have hh : 40*40 ≤ k*k := Nat.mul_le_mul h h
    omega
  exact Finset.mem_biUnion.mpr ⟨t, htm, Finset.mem_image.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hkp, hkn, hdiv, hkt, h1, h2⟩, rfl⟩⟩


private theorem screened_le_cheap {n : ℕ} (hn : n < 784) :
    (screened n).card ≤ (cheapCollisions n).card := by
  apply Finset.card_le_card
  intro b hb
  exact collisionDigits_sub hn (Finset.mem_filter.mp hb).1


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem computed : ∀ i : Fin 16,
    ¬ Nat.Prime (751 + (i : ℕ)) →
      (cheapCollisions (751 + (i : ℕ))).card <
        (primeDigitsFast (751 + (i : ℕ))).card := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a331807_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro n hlo hhi hc
  let i : Fin 16 := ⟨n - 751, by omega⟩
  have eq : 751 + (i : ℕ) = n := by dsimp [i]; omega
  have count := computed i (by rwa [eq])
  rw [eq] at count
  exact ((screened_le_cheap (show n < 784 by omega)).trans_lt count).trans_le
    (Finset.card_le_card (primeDigitsFast_sub (by omega) (by omega)))
