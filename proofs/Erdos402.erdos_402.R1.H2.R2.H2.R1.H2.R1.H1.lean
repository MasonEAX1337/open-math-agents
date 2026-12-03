import OMAReductions.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Graham's gcd bound for the smooth case supported on three primes

If no pair witnesses the bound, the prime valuations lie in a bounded box. For
large cardinalities the number of points in the box is too small. For the finite
range, partition each box into groups in which any two distinct points already
give a witness, comparing the primes with 2, 3 and 5. Lean verifies the covering,
the size bound, and the separation property of each partition.
-/

namespace OMA.GrahamThreePrimes

private abbrev Coordinate := ℕ × ℕ × ℕ

private def coordinates (p q r a : ℕ) : Coordinate :=
  (a.factorization p, a.factorization q, a.factorization r)

private def ratio (p q r : ℕ) (a b : Coordinate) : ℕ :=
  p ^ (a.1 - b.1) * q ^ (a.2.1 - b.2.1) * r ^ (a.2.2 - b.2.2)

private def Witness (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

private theorem no_witness_ratio {A : Finset ℕ} (hbad : ¬ Witness A) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    a / a.gcd b < A.card := by
  by_contra! hlarge
  have hdiv := Nat.gcd_dvd_left a b
  have hmul := Nat.mul_le_mul_left (a.gcd b) hlarge
  rw [Nat.mul_div_cancel' hdiv] at hmul
  have hn : (0 : ℚ) < A.card := by exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
  exact hbad ⟨a, ha, b, hb, (le_div_iff₀ hn).mpr (by exact_mod_cast hmul)⟩

private theorem pow_dvd_ratio {a b p k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : p.Prime) (hk : k ≤ a.factorization p - b.factorization p) :
    p ^ k ∣ a / a.gcd b := by
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)
  have hga := Nat.gcd_dvd_left a b
  have hratio : 0 < a / a.gcd b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hga) hg
  have hgb : (a.gcd b).factorization p ≤ b.factorization p :=
    (Nat.factorization_le_iff_dvd hg.ne' hb).mpr (Nat.gcd_dvd_right a b) p
  apply (hp.pow_dvd_iff_le_factorization hratio.ne').mpr
  rw [Nat.factorization_div hga, Finsupp.tsub_apply]
  omega

private theorem pow_lt_of_no_witness {A : Finset ℕ} (hzero : 0 ∉ A) (hbad : ¬ Witness A)
    {a b p k : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hp : p.Prime) (hcutoff : A.card ≤ p ^ k) :
    a.factorization p - b.factorization p < k := by
  by_contra! hgap
  have ha0 : a ≠ 0 := fun hz => hzero (hz ▸ ha)
  have hb0 : b ≠ 0 := fun hz => hzero (hz ▸ hb)
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha0)
  have hratio : 0 < a / a.gcd b :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.gcd_dvd_left a b)) hg
  have hle := Nat.le_of_dvd hratio (pow_dvd_ratio ha0 hb0 hp hgap)
  exact (not_lt_of_ge (hcutoff.trans hle)) (no_witness_ratio hbad ha hb)

private theorem min_exponent_zero (A : Finset ℕ) (hnorm : A.gcd id = 1) (p : ℕ)
    (hp : p.Prime) : ∃ b ∈ A, b.factorization p = 0 := by
  suffices ∃ b ∈ A, ¬ p ∣ b from
    let ⟨b, hb, hndvd⟩ := this
    ⟨b, hb, Nat.factorization_eq_zero_of_not_dvd hndvd⟩
  by_contra! hall
  have hdvd : p ∣ A.gcd id := Finset.dvd_gcd hall
  exact hp.not_dvd_one (hnorm ▸ hdvd)

private def box (u v w : ℕ) : Finset Coordinate :=
  Finset.range u ×ˢ (Finset.range v ×ˢ Finset.range w)

private theorem coordinates_mem_box {A : Finset ℕ} (hzero : 0 ∉ A) (hnorm : A.gcd id = 1)
    (hbad : ¬ Witness A) {p q r u v w : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hu : A.card ≤ p ^ u) (hv : A.card ≤ q ^ v) (hw : A.card ≤ r ^ w) :
    Set.MapsTo (coordinates p q r) (↑A : Set ℕ) ↑(box u v w) := by
  intro a ha
  have bound {s k : ℕ} (hs : s.Prime) (hk : A.card ≤ s ^ k) : a.factorization s < k := by
    obtain ⟨b, hb, he⟩ := min_exponent_zero A hnorm s hs
    simpa [he] using pow_lt_of_no_witness hzero hbad ha hb hs hk
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (bound hp hu),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (bound hq hv), Finset.mem_range.mpr (bound hr hw)⟩⟩

private theorem coordinates_inj {A : Finset ℕ} (hzero : 0 ∉ A) {p q r : ℕ}
    (hsupport : ∀ a ∈ A, ∀ s : ℕ, s.Prime → s ∣ a → s = p ∨ s = q ∨ s = r) :
    Set.InjOn (coordinates p q r) (↑A : Set ℕ) := by
  intro a ha b hb heq
  apply Nat.eq_of_factorization_eq (fun h => hzero (h ▸ ha)) (fun h => hzero (h ▸ hb))
  intro s
  by_cases hsp : s = p
  · subst s
    exact congrArg Prod.fst heq
  by_cases hsq : s = q
  · subst s
    exact congrArg (fun x : Coordinate => x.2.1) heq
  by_cases hsr : s = r
  · subst s
    exact congrArg (fun x : Coordinate => x.2.2) heq
  have outside (x : ℕ) (hx : x ∈ A) : x.factorization s = 0 := by
    by_contra hnonzero
    have hmem := Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hnonzero
    obtain ⟨hs, hdiv, _⟩ := Nat.mem_primeFactors.mp hmem
    exact (hsupport x hx s hs hdiv).elim hsp (fun hor => hor.elim hsq hsr)
  rw [outside a ha, outside b hb]

private theorem coordinate_ratio_lt {A : Finset ℕ} (hzero : 0 ∉ A) (hbad : ¬ Witness A)
    {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : a ∈ A) (hb : b ∈ A)
    (hq3 : 3 ≤ q) (hr5 : 5 ≤ r) :
    ratio 2 3 5 (coordinates p q r a) (coordinates p q r b) < A.card := by
  let i := a.factorization p - b.factorization p
  let j := a.factorization q - b.factorization q
  let k := a.factorization r - b.factorization r
  have horder : p < r := hpq.trans hqr
  have ha0 : a ≠ 0 := fun h => hzero (h ▸ ha)
  have hb0 : b ≠ 0 := fun h => hzero (h ▸ hb)
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha0)
  have hratio : 0 < a / a.gcd b :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.gcd_dvd_left a b)) hg
  have hcop {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hne : s ≠ t) (i j : ℕ) :
      (s ^ i).Coprime (t ^ j) := (((Nat.coprime_primes hs ht).mpr hne).pow_left i).pow_right j
  have hpdiv : p ^ i ∣ a / a.gcd b := pow_dvd_ratio ha0 hb0 hp (Nat.le_refl i)
  have hqdiv : q ^ j ∣ a / a.gcd b := pow_dvd_ratio ha0 hb0 hq (Nat.le_refl j)
  have hrdiv : r ^ k ∣ a / a.gcd b := pow_dvd_ratio ha0 hb0 hr (Nat.le_refl k)
  have hdivpq := (hcop hp hq hpq.ne i j).mul_dvd_of_dvd_of_dvd hpdiv hqdiv
  have hcopr := (hcop hp hr horder.ne i k).mul_left (hcop hq hr hqr.ne j k)
  have hdivpqr := hcopr.mul_dvd_of_dvd_of_dvd hdivpq hrdiv
  have hbound : ratio 2 3 5 (coordinates p q r a) (coordinates p q r b) ≤ p ^ i * q ^ j * r ^ k :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hp.two_le i) (Nat.pow_le_pow_left hq3 j))
      (Nat.pow_le_pow_left hr5 k)
  exact hbound.trans_lt ((Nat.le_of_dvd hratio hdivpqr).trans_lt (no_witness_ratio hbad ha hb))

private def classes (v w : ℕ) (indices : List (List ℕ)) : List (List Coordinate) :=
  indices.map (List.map fun i => (i / w / v, i / w % v, i % w))

private structure Certificate (lo hi u v w : ℕ) where
  groups : List (List Coordinate)
  covers : ∀ x ∈ box u v w, x ∈ groups.flatten
  count : groups.length < lo
  separates : ∀ group ∈ groups, ∀ a ∈ group, ∀ b ∈ group,
    a = b ∨ hi ≤ ratio 2 3 5 a b ∨ hi ≤ ratio 2 3 5 b a

private theorem card_lt_of_certificate {A : Finset ℕ} {lo hi u v w : ℕ}
    (certificate : Certificate lo hi u v w) (f : ℕ → Coordinate)
    (hf : Set.MapsTo f (↑A : Set ℕ) ↑(box u v w)) (hinj : Set.InjOn f (↑A : Set ℕ))
    (hpair : ∀ a ∈ A, ∀ b ∈ A, ratio 2 3 5 (f a) (f b) < hi) : A.card < lo := by
  let index (a : ℕ) := certificate.groups.findIdx (fun g => decide (f a ∈ g))
  have hindex {a : ℕ} (ha : a ∈ A) : index a < certificate.groups.length := by
    obtain ⟨g, hg, hag⟩ := List.mem_flatten.mp (certificate.covers (f a) (hf ha))
    exact List.findIdx_lt_length.mpr ⟨g, hg, by simp [hag]⟩
  have hmem {a : ℕ} (ha : a ∈ A) : f a ∈ certificate.groups[index a]'(hindex ha) := by
    exact of_decide_eq_true (@List.findIdx_getElem (List Coordinate)
      (fun g => decide (f a ∈ g)) certificate.groups (hindex ha))
  have hcard : A.card ≤ (Finset.range certificate.groups.length).card := by
    apply Finset.card_le_card_of_injOn index
    · exact fun a ha => Finset.mem_range.mpr (hindex ha)
    · intro a ha b hb hab
      have hsame : f b ∈ certificate.groups[index a]'(hindex ha) := by
        simpa only [hab] using hmem hb
      rcases certificate.separates _ (List.getElem_mem (hindex ha)) _ (hmem ha) _ hsame with
        h | h | h
      · exact hinj ha hb h
      · exact ((hpair a ha b hb).not_ge h).elim
      · exact ((hpair b hb a ha).not_ge h).elim
  exact (by simpa using hcard : A.card ≤ certificate.groups.length).trans_lt certificate.count


-- Mixed-radix indices encode (i, j, k) as (i * v + j) * w + k.
-- Each list gives groups whose distinct entries are incompatible at the upper
-- endpoint. Lean checks both coverage of the box and all within-group pairs.
private def certificate11 : Certificate 11 13 4 3 2 where
  groups := classes 3 2
    [[7, 16], [14, 5], [18, 9], [1, 10, 21],
      [4, 13, 23], [8, 19], [12, 3, 22], [0, 20, 11],
      [2, 15], [6, 17]]
  covers := by decide
  count := by decide
  separates := by decide

private def certificate14 : Certificate 14 16 4 3 2 where
  groups := classes 3 2
    [[14, 23], [0, 9], [3, 22], [1, 20],
      [8, 17], [18, 5], [7, 16], [6, 15],
      [10, 19], [4, 13], [12, 11], [2, 21]]
  covers := by decide
  count := by decide
  separates := by decide

private def certificate17 : Certificate 17 25 5 3 2 where
  groups := classes 3 2
    [[20, 29], [0, 9], [14, 23], [3, 28],
      [13], [1, 16], [26], [6, 15],
      [10, 25], [4, 19], [7, 22], [8, 17],
      [24, 5], [12, 21], [18, 11], [2, 27]]
  covers := by decide
  count := by decide
  separates := by decide

private def certificate26 : Certificate 26 32 5 4 3 where
  groups := classes 4 3
    [[0, 28, 57], [2, 31, 59], [48, 19, 53], [9, 40, 23],
      [16, 45, 50], [6, 14, 43], [13, 42, 11], [36, 17, 46],
      [1, 30, 38, 58], [18, 29], [3, 37, 20], [24, 7, 41],
      [21, 52, 35], [39, 22, 56], [25, 54, 47], [12, 5, 33],
      [15, 26, 55], [49, 8], [51, 10, 44], [4, 34],
      [27, 32]]
  covers := by decide
  count := by decide
  separates := by decide

private def certificate33 : Certificate 33 64 6 4 3 where
  groups := classes 4 3
    [[0, 40, 59], [12, 31, 71], [28, 69], [19, 62],
      [9, 52], [2, 43], [37, 56], [15, 34],
      [7, 50], [6, 49, 11], [1, 33, 53], [21, 38, 70],
      [60, 22, 65], [18, 64], [16, 57], [42, 23],
      [14, 54, 47], [48, 17, 58], [36, 29], [13, 55],
      [30, 35], [51, 20], [3, 26, 66], [5, 45, 68],
      [24, 41], [10], [61], [63, 8],
      [25, 44], [39, 32], [27, 46], [4, 67]]
  covers := by decide
  count := by decide
  separates := by decide

set_option maxRecDepth 4096 in
private def certificate65 : Certificate 65 160 8 5 4 where
  groups := classes 5 4
    [[40, 89, 19], [21, 70, 119], [12, 66, 136, 151], [24, 73, 123, 158],
      [1, 36, 86, 157], [44, 93, 143], [140, 50, 99], [60, 109, 39],
      [20, 69, 118], [41, 90, 139], [4, 53, 142, 159], [13, 106, 155],
      [0, 46, 116, 131], [16, 105, 35], [124, 54, 147], [64, 113],
      [85, 15, 138], [25, 74], [120, 30, 153], [32, 125, 55],
      [104, 34, 127], [80, 7, 129, 79], [49, 134], [43, 112, 135],
      [28, 47, 152], [61, 110], [23, 92, 146], [100, 17, 67],
      [65, 114], [33, 122, 156], [8, 82, 117], [42, 77],
      [45, 94], [3, 108, 38], [101, 51], [9, 102, 137],
      [22, 57, 107], [144, 14, 111], [52, 145, 75], [26, 149, 59],
      [62, 97], [6, 128, 78], [121, 31, 154], [88, 18, 103],
      [2, 72, 126], [27, 148, 98], [56, 141, 71], [10, 133],
      [37, 83], [5, 63, 96], [11, 132], [29, 87],
      [76, 130], [68, 58], [81, 91], [48, 95],
      [84, 150], [115]]
  covers := by decide
  count := by decide
  separates := by decide


private theorem large_cutoffs (n : ℕ) (hn : 257 ≤ n) :
    ∃ u v w : ℕ, n ≤ 2 ^ u ∧ n ≤ 3 ^ v ∧ n ≤ 5 ^ w ∧ u * v * w < n := by
  have power3 (j : ℕ) : 2 ^ (j + 9) ≤ 3 ^ (j + 6) := by
    induction j with
    | zero => decide
    | succ j ih =>
      change 2 ^ (j + 9 + 1) ≤ 3 ^ (j + 6 + 1)
      simp only [pow_succ 2 (j + 9), pow_succ 3 (j + 6)]
      omega
  have power5 (j : ℕ) : 2 ^ (j + 9) ≤ 5 ^ (j + 4) := by
    induction j with
    | zero => decide
    | succ j ih =>
      change 2 ^ (j + 9 + 1) ≤ 5 ^ (j + 4 + 1)
      simp only [pow_succ 2 (j + 9), pow_succ 5 (j + 4)]
      omega
  have volume (j : ℕ) : (j + 9) * (j + 6) * (j + 4) ≤ 2 ^ (j + 8) := by
    induction j with
    | zero => decide
    | succ j ih =>
      change (j + 1 + 9) * (j + 1 + 6) * (j + 1 + 4) ≤ 2 ^ (j + 8 + 1)
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_left 2 ih, Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2),
        Nat.zero_le j]
  let k := Nat.clog 2 n
  have h8 : 8 < k := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by norm_num; omega)
  let j := k - 9
  have h9 : j + 9 = k := by dsimp [j]; omega
  have h8' : j + 8 = k - 1 := by omega
  have h2 : n ≤ 2 ^ (j + 9) := h9 ▸ Nat.le_pow_clog (by decide) n
  have hprev : 2 ^ (j + 8) < n := h8'.symm ▸ Nat.pow_pred_clog_lt_self (by decide) (by omega)
  exact ⟨j + 9, j + 6, j + 4, h2, h2.trans (power3 j), h2.trans (power5 j),
    (volume j).trans_lt hprev⟩

private theorem witness_sorted (A : Finset ℕ) (hzero : 0 ∉ A) (hnorm : A.gcd id = 1)
    (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hsupport : ∀ a ∈ A, ∀ s : ℕ, s.Prime → s ∣ a → s = p ∨ s = q ∨ s = r)
    (hsmooth : 2 * r < A.card) : Witness A := by
  by_contra hbad
  have hq3 : 3 ≤ q := by have := hp.two_le; omega
  have hr5 : 5 ≤ r := by
    by_contra! hsmall
    have : r = 4 := by omega
    subst r
    exact (by decide : ¬Nat.Prime 4) hr
  have hn : 11 ≤ A.card := by omega
  let f := coordinates p q r
  have hinj : Set.InjOn f (↑A : Set ℕ) := coordinates_inj hzero hsupport
  have limits {u v w : ℕ} (hu : A.card ≤ 2 ^ u) (hv : A.card ≤ 3 ^ v) (hw : A.card ≤ 5 ^ w) :
      Set.MapsTo f (↑A : Set ℕ) ↑(box u v w) :=
    coordinates_mem_box hzero hnorm hbad hp hq hr (hu.trans (Nat.pow_le_pow_left hp.two_le _))
      (hv.trans (Nat.pow_le_pow_left hq3 _)) (hw.trans (Nat.pow_le_pow_left hr5 _))
  have by_box {u v w : ℕ} (hu : A.card ≤ 2 ^ u) (hv : A.card ≤ 3 ^ v) (hw : A.card ≤ 5 ^ w)
      (hvol : u * v * w < A.card) : False := by
    have hle := Finset.card_le_card_of_injOn f (limits hu hv hw) hinj
    simp [box, Finset.card_product] at hle
    exact hle.not_gt (by simpa only [Nat.mul_assoc] using hvol)
  have by_certificate {lo hi u v w : ℕ} (cert : Certificate lo hi u v w)
      (hlo : lo ≤ A.card) (hhi : A.card ≤ hi)
      (hu : hi ≤ 2 ^ u) (hv : hi ≤ 3 ^ v) (hw : hi ≤ 5 ^ w) : False :=
    (card_lt_of_certificate cert f (limits (hhi.trans hu) (hhi.trans hv) (hhi.trans hw))
      hinj (fun a ha b hb =>
        (coordinate_ratio_lt hzero hbad hp hq hr hpq hqr ha hb hq3 hr5).trans_le hhi)).not_ge hlo
  by_cases h13 : A.card ≤ 13
  · exact by_certificate certificate11 hn h13 (by decide) (by decide) (by decide)
  by_cases h16 : A.card ≤ 16
  · exact by_certificate certificate14 (by omega) h16 (by decide) (by decide) (by decide)
  by_cases h25 : A.card ≤ 25
  · exact by_certificate certificate17 (by omega) h25 (by decide) (by decide) (by decide)
  by_cases h32 : A.card ≤ 32
  · exact by_certificate certificate26 (by omega) h32 (by decide) (by decide) (by decide)
  by_cases h64 : A.card ≤ 64
  · exact by_certificate certificate33 (by omega) h64 (by decide) (by decide) (by decide)
  by_cases h160 : A.card ≤ 160
  · exact by_certificate certificate65 (by omega) h160 (by decide) (by decide) (by decide)
  by_cases h243 : A.card ≤ 243
  · exact by_box (u := 8) (v := 5) (w := 4) (by omega) h243 (by omega) (by omega)
  by_cases h256 : A.card ≤ 256
  · exact by_box (u := 8) (v := 6) (w := 4) h256 (by omega) (by omega) (by omega)
  obtain ⟨u, v, w, hu, hv, hw, hvol⟩ := large_cutoffs A.card (by omega)
  exact by_box hu hv hw hvol

theorem witness_of_three_primes (A : Finset ℕ) (hzero : 0 ∉ A) (hnorm : A.gcd id = 1)
    (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (hsupport : ∀ a ∈ A, ∀ s : ℕ, s.Prime → s ∣ a → s = p ∨ s = q ∨ s = r)
    (hsp : 2 * p < A.card) (hsq : 2 * q < A.card) (hsr : 2 * r < A.card) :
    Witness A := by
  have orders : (p < q ∧ q < r) ∨ (p < r ∧ r < q) ∨ (q < p ∧ p < r) ∨
      (q < r ∧ r < p) ∨ (r < p ∧ p < q) ∨ (r < q ∧ q < p) := by omega
  rcases orders with h | h | h | h | h | h
  · exact witness_sorted A hzero hnorm p q r hp hq hr h.1 h.2 hsupport hsr
  · exact witness_sorted A hzero hnorm p r q hp hr hq h.1 h.2
      (fun a ha s hs hd => by have := hsupport a ha s hs hd; tauto) hsq
  · exact witness_sorted A hzero hnorm q p r hq hp hr h.1 h.2
      (fun a ha s hs hd => by have := hsupport a ha s hs hd; tauto) hsr
  · exact witness_sorted A hzero hnorm q r p hq hr hp h.1 h.2
      (fun a ha s hs hd => by have := hsupport a ha s hs hd; tauto) hsp
  · exact witness_sorted A hzero hnorm r p q hr hp hq h.1 h.2
      (fun a ha s hs hd => by have := hsupport a ha s hs hd; tauto) hsq
  · exact witness_sorted A hzero hnorm r q p hr hq hp h.1 h.2
      (fun a ha s hs hd => by have := hsupport a ha s hs hd; tauto) hsp

end OMA.GrahamThreePrimes

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro A p q r hzero hnorm hp hq hr hpq hrp hrq hsupport hsp hsq hsr
  exact OMA.GrahamThreePrimes.witness_of_three_primes A hzero hnorm p q r hp hq hr hpq hrp hrq
    hsupport hsp hsq hsr
