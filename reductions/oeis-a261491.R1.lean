import OMAStatements.S_oeis_a261491
import Mathlib

/-!
The site-perimeter lower bound for OEIS A261491. A diagonal change of
coordinates turns the neighbors of each parity class into a two-axis expansion.
Each expansion adds at least one point per nonempty row and column, plus one
corner.  Connectedness covers the occupied points with opposite-parity neighbors.

The upper constructions are split by the parity of the target perimeter.
This separates Sieben's two shape families in Proposition 5.2.
https://jan.ucc.nau.edu/~ns46/research/ws.pdf#page=8
-/

-- Credit: @MasonEAX1337

namespace OMA.R_oeis_a261491_R1

open Finset
open OMA.S_oeis_a261491


private theorem exists_last_cell {α : Type*} [DecidableEq α]
    (S : Finset (ℤ × α)) {y : α} (hy : y ∈ S.image Prod.snd)
    {s : ℤ} (hs : s ≠ 0) : ∃ x, (x, y) ∈ S ∧ (x + s, y) ∉ S := by
  let F := (S.filter fun z => z.2 = y).image Prod.fst
  have hF (x : ℤ) : x ∈ F ↔ (x, y) ∈ S := by
    constructor
    · intro hx
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h, hvy⟩ := Finset.mem_filter.mp huv
      change v = y at hvy
      simpa only [hvy] using h
    · intro hx
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hy
  have hne : F.Nonempty := ⟨u, (hF u).2 huv⟩
  by_cases hp : 0 < s
  · refine ⟨F.max' hne, (hF _).1 (F.max'_mem hne), ?_⟩
    intro h
    have hle := F.le_max' _ ((hF _).2 h)
    omega
  · refine ⟨F.min' hne, (hF _).1 (F.min'_mem hne), ?_⟩
    intro h
    have hle := F.min'_le _ ((hF _).2 h)
    omega

private def spreadX {α : Type*} [DecidableEq α] (s : ℤ)
    (S : Finset (ℤ × α)) : Finset (ℤ × α) :=
  S ∪ S.image (fun z => (z.1 + s, z.2))

private theorem card_spreadX {α : Type*} [DecidableEq α]
    (S : Finset (ℤ × α)) {s : ℤ} (hs : s ≠ 0) :
    S.card + (S.image Prod.snd).card ≤ (spreadX s S).card := by
  let D := (spreadX s S) \ S
  have hD : (S.image Prod.snd) ⊆ D.image Prod.snd := by
    intro y hy
    obtain ⟨x, hx, hx'⟩ := exists_last_cell S hy hs
    exact mem_image.mpr ⟨(x + s, y), mem_sdiff.mpr
      ⟨mem_union_right _ (mem_image.mpr ⟨(x,y),hx,rfl⟩), hx'⟩, rfl⟩
  have h := (card_le_card hD).trans card_image_le
  have hsub : S ⊆ spreadX s S := subset_union_left
  have hsum : D.card + S.card = (spreadX s S).card := card_sdiff_add_card_eq_card hsub
  omega

private theorem card_spread_columns (S : Finset Cell) (hne : S.Nonempty)
    {s : ℤ} (hs : s ≠ 0) :
    (S.image Prod.fst).card + 1 ≤ ((spreadX s S).image Prod.fst).card := by
  let xs := S.image Prod.fst
  let ys := (spreadX s S).image Prod.fst
  have hsub : xs ⊆ ys := image_subset_image subset_union_left
  have hxs : xs.Nonempty := hne.image _
  have hpoint (x : ℤ) (hx : x ∈ xs) : x + s ∈ ys := by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(u+s,v), mem_union_right _ (mem_image.mpr ⟨(u,v),huv,rfl⟩), rfl⟩
  have new : ∃ x ∈ ys, x ∉ xs := by
    by_cases hp : 0 < s
    · refine ⟨xs.max' hxs + s, hpoint _ (xs.max'_mem hxs), ?_⟩
      intro h
      have hle := xs.le_max' _ h
      omega
    · refine ⟨xs.min' hxs + s, hpoint _ (xs.min'_mem hxs), ?_⟩
      intro h
      have hle := xs.min'_le _ h
      omega
  obtain ⟨x, hx, hnot⟩ := new
  rw [← card_insert_of_notMem hnot]
  exact card_le_card (insert_subset hx hsub)

private def swapEmbedding : Cell ↪ Cell := (Equiv.prodComm ℤ ℤ).toEmbedding

private def spreadSquare (s : ℤ) (S : Finset Cell) : Finset Cell :=
  (spreadX s ((spreadX s S).map swapEmbedding)).map swapEmbedding

private theorem card_transposed_rows (S : Finset Cell) :
    ((S.map swapEmbedding).image Prod.snd).card = (S.image Prod.fst).card := by
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

private theorem card_spreadSquare (S : Finset Cell) (hne : S.Nonempty)
    {s : ℤ} (hs : s ≠ 0) :
    (S.card : ℝ) + 2 * Real.sqrt S.card + 1 ≤ (spreadSquare s S).card := by
  have hz := card_spreadX S hs
  have hx := card_spread_columns S hne hs
  have hv := card_spreadX ((spreadX s S).map swapEmbedding) hs
  rw [Finset.card_map, card_transposed_rows] at hv
  have hsum : S.card + (S.image Prod.fst).card + (S.image Prod.snd).card + 1 ≤
      (spreadSquare s S).card := by
    unfold spreadSquare
    rw [Finset.card_map]
    omega
  have hprod : S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
    rw [← Finset.card_product]
    exact card_le_card fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  have hsumR : (S.card : ℝ) + ((S.image Prod.fst).card : ℝ) + ((S.image Prod.snd).card : ℝ) + 1 ≤
      ((spreadSquare s S).card : ℝ) := by exact_mod_cast hsum
  have hmulR : (S.card : ℝ) ≤ ((S.image Prod.fst).card : ℝ) * ((S.image Prod.snd).card : ℝ) := by
    exact_mod_cast hprod
  let r : ℝ := (S.image Prod.snd).card
  let c : ℝ := (S.image Prod.fst).card
  have hrc : Real.sqrt (S.card : ℝ) ≤ (c + r) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hmulR, sq_nonneg (c - r)]⟩
  linarith [hsumR, hrc]

private def parity (p : Cell) : ℤ := (p.1 + p.2) % 2
private def sector (S : Finset Cell) (r : ℤ) := S.filter (fun p => parity p = r)
private def shade (S : Finset Cell) := S.biUnion neighbors
private def diag (p : Cell) : Cell := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)

private theorem diag_injective_sector (S : Finset Cell) (r : ℤ) :
    Set.InjOn diag (sector S r : Set Cell) := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hy heq
  have hp : (x+y) % 2 = r := (mem_filter.mp hx).2
  have hq : (u+v) % 2 = r := (mem_filter.mp hy).2
  have hu := congrArg Prod.fst heq
  have hv := congrArg Prod.snd heq
  change (x+y)/2 = (u+v)/2 at hu
  change (x-y)/2 = (u-v)/2 at hv
  congr <;> omega

private theorem spreadX_elim (s : ℤ) (S : Finset Cell) {z : Cell}
    (hz : z ∈ spreadX s S) : ∃ p ∈ S, z = p ∨ z = (p.1+s,p.2) := by
  rcases mem_union.mp hz with h | h
  · exact ⟨z,h,Or.inl rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact ⟨x, hx, Or.inr rfl⟩

private theorem spreadSquare_elim (s : ℤ) (S : Finset Cell) {z : Cell}
    (hz : z ∈ spreadSquare s S) :
    ∃ p ∈ S, (z.1 = p.1 ∨ z.1 = p.1+s) ∧ (z.2 = p.2 ∨ z.2 = p.2+s) := by
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
  obtain ⟨v, hv, hEq⟩ := spreadX_elim s ((spreadX s S).map swapEmbedding) hu
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
  obtain ⟨q, hq, hwEq⟩ := spreadX_elim s S hw
  refine ⟨q, hq, ?_⟩
  rcases hwEq with rfl | rfl <;> rcases hEq with rfl | rfl <;>
    simp [swapEmbedding]

private theorem diag_neighbor (p z : Cell) {r : ℤ}
    (hr : r = 0 ∨ r = 1) (hp : parity p = r)
    (h₁ : z.1 = (diag p).1 ∨ z.1 = (diag p).1 + (2*r-1))
    (h₂ : z.2 = (diag p).2 ∨ z.2 = (diag p).2 + (2*r-1)) :
    z ∈ (neighbors p).image diag := by
  rcases p with ⟨x,y⟩
  rcases z with ⟨u,v⟩
  change (x+y) % 2 = r at hp
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · refine mem_image.mpr ⟨(x-(2*r-1),y), ?_, ?_⟩
    · rcases hr with rfl | rfl <;> simp [neighbors]
    · change u = (x+y)/2 at h₁
      change v = (x-y)/2 at h₂
      change ((x-(2*r-1)+y)/2, (x-(2*r-1)-y)/2) = (u,v)
      rcases hr with rfl | rfl <;> congr <;> omega
  · refine mem_image.mpr ⟨(x,y-(2*r-1)), ?_, ?_⟩
    · rcases hr with rfl | rfl <;> simp [neighbors]
    · change u = (x+y)/2 at h₁
      change v = (x-y)/2 + (2*r-1) at h₂
      change ((x+(y-(2*r-1)))/2, (x-(y-(2*r-1)))/2) = (u,v)
      rcases hr with rfl | rfl <;> congr <;> omega
  · refine mem_image.mpr ⟨(x,y+(2*r-1)), ?_, ?_⟩
    · rcases hr with rfl | rfl
      · simp [neighbors]
        omega
      · simp [neighbors]
    · change u = (x+y)/2 + (2*r-1) at h₁
      change v = (x-y)/2 at h₂
      change ((x+(y+(2*r-1)))/2, (x-(y+(2*r-1)))/2) = (u,v)
      rcases hr with rfl | rfl <;> congr <;> omega
  · refine mem_image.mpr ⟨(x+(2*r-1),y), ?_, ?_⟩
    · rcases hr with rfl | rfl
      · simp [neighbors]
        omega
      · simp [neighbors]
    · change u = (x+y)/2 + (2*r-1) at h₁
      change v = (x-y)/2 + (2*r-1) at h₂
      change ((x+(2*r-1)+y)/2, (x+(2*r-1)-y)/2) = (u,v)
      rcases hr with rfl | rfl <;> congr <;> omega

private theorem card_sector_shade (S : Finset Cell) (r : ℤ) (hr : r = 0 ∨ r = 1)
    (hn : (sector S r).Nonempty) :
    ((sector S r).card : ℝ) + 2 * Real.sqrt (sector S r).card + 1 ≤
      ((shade (sector S r)).card : ℝ) := by
  let A := sector S r
  let K := A.image diag
  have hsub : spreadSquare (2*r-1) K ⊆ (shade A).image diag := by
    intro z hz
    obtain ⟨p, hp, h₁, h₂⟩ := spreadSquare_elim _ _ hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (diag_neighbor q z hr (mem_filter.mp hq).2 h₁ h₂)
    exact mem_image.mpr ⟨v, mem_biUnion.mpr ⟨q, hq, hv⟩, rfl⟩
  have hk : K.card = A.card := card_image_of_injOn (diag_injective_sector S r)
  have hs : (2*r-1) ≠ 0 := by omega
  have h := card_spreadSquare K (hn.image _) hs
  rw [hk] at h
  exact h.trans (by exact_mod_cast (card_le_card hsub).trans card_image_le)

private theorem lower_of_checkerboard {a b e : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbalanced : 2 + 2 * (Real.sqrt a + Real.sqrt b) ≤ e)
    (hunbalanced : b - a + 2 * Real.sqrt b + 1 ≤ e) :
    2 + Real.sqrt (8 * (a + b) - 4) ≤ e := by
  let A := Real.sqrt a
  let B := Real.sqrt b
  have hA : 0 ≤ A := Real.sqrt_nonneg a
  have hB : 0 ≤ B := Real.sqrt_nonneg b
  have hAB : A ≤ B := Real.sqrt_le_sqrt hab
  have hA2 : A ^ 2 = a := Real.sq_sqrt (by linarith)
  have hB2 : B ^ 2 = b := Real.sq_sqrt (by linarith)
  have hB1 : 1 ≤ B := by simpa [B] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ b by linarith)
  by_cases hd : B - A ≤ 1
  · have hdiffSq : (B - A) ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (by linarith) (by norm_num)).mpr hd
    have hs : Real.sqrt (8 * (a + b) - 4) ≤ 2 * (A + B) :=
      (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith only [hA2, hB2, hdiffSq]⟩
    linarith
  · have ha' : a ≤ (B - 1) ^ 2 := by
      rw [← hA2, sq_le_sq₀ hA (by linarith)]
      linarith
    have hs : Real.sqrt (8 * (a + b) - 4) ≤ 4 * B - 2 :=
      (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith only [hB2, ha']⟩
    linarith [show b - a ≥ 2 * B - 1 by nlinarith only [ha', hB2]]

private theorem mem_neighbors_iff {x y : Cell} : y ∈ neighbors x ↔ Adjacent x y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp [neighbors, Adjacent, Prod.ext_iff]
  omega

private theorem adjacent_symm {x y : Cell} (h : Adjacent x y) : Adjacent y x := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  dsimp [Adjacent] at *
  omega

private theorem parity_neighbor {x y : Cell} (h : y ∈ neighbors x) :
    parity y = 1 - parity x := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [neighbors, Prod.ext_iff] at h
  dsimp [parity]
  omega

private theorem choose_neighbor {S : Finset Cell} (hS : IsPolyomino S) (hcard : 1 < S.card)
    {x : Cell} (hx : x ∈ S) : ∃ y ∈ S, x ∈ neighbors y := by
  obtain ⟨y,hy,hxy⟩ := Finset.exists_mem_ne hcard x
  rcases (hS.2 x hx y hy).cases_head with h | ⟨z,hz,_⟩
  · exact False.elim (hxy h.symm)
  · exact ⟨z, hz.2.1, mem_neighbors_iff.mpr (adjacent_symm hz.2.2)⟩

private theorem cross_subset (S : Finset Cell) (hS : IsPolyomino S) (hcard : 1 < S.card)
    (r : ℤ) : sector S (1-r) ⊆ shade (sector S r) := by
  intro x hx
  obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
  obtain ⟨y, hyS, hxy⟩ := choose_neighbor hS hcard hxS
  have hyr : parity y = r := by linarith [parity_neighbor hxy]
  exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hyS,hyr⟩, hxy⟩

private theorem sector_partition (S : Finset Cell) : sector S 0 ∪ sector S 1 = S := by
  ext x
  simp only [sector, mem_union, mem_filter, ← and_or_left]
  exact and_iff_left (Int.emod_two_eq_zero_or_one _)

private theorem disjoint_sectors (S : Finset Cell) : Disjoint (sector S 0) (sector S 1) := by
  exact disjoint_left.mpr fun p hp hq => by
    have h0 := (mem_filter.mp hp).2
    have h1 := (mem_filter.mp hq).2
    omega

private theorem disjoint_shades (S : Finset Cell) :
    Disjoint (shade (sector S 0)) (shade (sector S 1)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hy
  have h0 := (mem_filter.mp ha).2
  have h1 := (mem_filter.mp hb).2
  linarith [parity_neighbor hxa, parity_neighbor hxb]

private theorem card_shade (S : Finset Cell) :
    (shade S).card = (shade (sector S 0)).card + (shade (sector S 1)).card := by
  conv_lhs => rw [← sector_partition S]
  rw [shade, Finset.union_biUnion]
  exact Finset.card_union_of_disjoint (disjoint_shades S)

private theorem single_perimeter (p : Cell) : perimeter {p} = 4 := by
  rcases p with ⟨x,y⟩
  have not_inside : (x, y) ∉ neighbors (x, y) := by
    simp [neighbors, Prod.ext_iff]
    omega
  have hdiff : neighbors (x,y) \ {(x,y)} = neighbors (x,y) :=
    sdiff_eq_left.mpr (by simpa [Finset.disjoint_singleton_right] using not_inside)
  change ((({(x,y)} : Finset Cell).biUnion neighbors) \ {(x,y)}).card = 4
  rw [Finset.singleton_biUnion, hdiff]
  simp only [neighbors, Finset.card_insert_eq_ite, mem_insert, mem_singleton, Prod.mk.injEq,
    Finset.card_singleton]
  split_ifs <;> omega

theorem site_perimeter_lower (S : Finset Cell) (hS : IsPolyomino S) :
    2 + Real.sqrt (8 * (S.card : ℝ) - 4) ≤ perimeter S := by
  by_cases hcard : 1 < S.card
  · let X := sector S 0
    let Y := sector S 1
    have hyx : Y ⊆ shade X := by simpa [X,Y] using cross_subset S hS hcard 0
    have hxy : X ⊆ shade Y := by simpa [X,Y] using cross_subset S hS hcard 1
    have hcover : S ⊆ shade S := by
      intro x hx
      obtain ⟨y,hy,h⟩ := choose_neighbor hS hcard hx
      exact mem_biUnion.mpr ⟨y,hy,h⟩
    have hX : X.Nonempty := by
      by_contra hx0
      have hX0 := Finset.not_nonempty_iff_eq_empty.mp hx0
      have hY0 : Y = ∅ := by simpa [hX0,shade] using hyx
      have h := sector_partition S
      change X ∪ Y = S at h
      simp [hX0,hY0] at h
      exact hS.1.ne_empty h.symm
    have hY : Y.Nonempty := by
      by_contra hy0
      have hY0 := Finset.not_nonempty_iff_eq_empty.mp hy0
      have hX0 : X = ∅ := by simpa [hY0,shade] using hxy
      exact hX.ne_empty hX0
    have hx := card_sector_shade S 0 (Or.inl rfl) hX
    have hy := card_sector_shade S 1 (Or.inr rfl) hY
    change (X.card : ℝ) + 2 * Real.sqrt X.card + 1 ≤ (shade X).card at hx
    change (Y.card : ℝ) + 2 * Real.sqrt Y.card + 1 ≤ (shade Y).card at hy
    have hXY : (S.card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
      exact_mod_cast (show S.card = X.card + Y.card by
        conv_lhs => rw [← sector_partition S]
        exact Finset.card_union_of_disjoint (disjoint_sectors S))
    have hE : (perimeter S : ℝ) + (S.card : ℝ) =
        ((shade X).card : ℝ) + ((shade Y).card : ℝ) := by
      exact_mod_cast ((Finset.card_sdiff_add_card_eq_card hcover).trans (card_shade S))
    have hCXY : (X.card : ℝ) ≤ (shade Y).card := by exact_mod_cast card_le_card hxy
    have hCYX : (Y.card : ℝ) ≤ (shade X).card := by exact_mod_cast card_le_card hyx
    rw [hXY]
    rcases le_total (X.card : ℝ) (Y.card : ℝ) with hle | hle
    · exact lower_of_checkerboard (by exact_mod_cast hX.card_pos) hle (by linarith) (by linarith)
    · rw [add_comm (X.card : ℝ) (Y.card : ℝ)]
      exact lower_of_checkerboard (by exact_mod_cast hY.card_pos) hle (by linarith) (by linarith)
  · have h1 : S.card = 1 := by have := hS.1.card_pos; omega
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h1
    rw [single_perimeter]
    norm_num

private noncomputable def target (n : ℕ) : ℕ :=
  Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4))

/-- The constructive upper bound for even target perimeter. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  let p := Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4))
  Even p → ∃ S : Finset Cell, IsPolyomino S ∧ S.card = n ∧ perimeter S ≤ p

/-- The constructive upper bound for odd target perimeter. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  let p := Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4))
  Odd p → ∃ S : Finset Cell, IsPolyomino S ∧ S.card = n ∧ perimeter S ≤ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261491.main := by
  intro he ho n hn
  obtain ⟨S,hS,hcard,hperim⟩ :
      ∃ S : Finset Cell, IsPolyomino S ∧ S.card = n ∧ perimeter S ≤ target n := by
    rcases Nat.even_or_odd (target n) with hEven | hOdd
    · exact he n hn hEven
    · exact ho n hn hOdd
  have lower (T : Finset Cell) (hT : IsPolyomino T) (hTcard : T.card = n) :
      Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4)) ≤ perimeter T := by
    rw [Nat.ceil_le]
    simpa only [hTcard] using site_perimeter_lower T hT
  exact ⟨S, hS, hcard, le_antisymm hperim (lower S hS hcard), lower⟩

end OMA.R_oeis_a261491_R1
