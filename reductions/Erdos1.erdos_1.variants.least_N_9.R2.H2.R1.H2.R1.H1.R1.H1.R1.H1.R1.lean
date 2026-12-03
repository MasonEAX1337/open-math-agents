import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @MasonEAX1337

/-!
# Third-largest element in the maximum-157 case

At rank 182, the verified envelope with two fixed elements forces the
largest of the remaining seven elements to be at least 132. This cuts
the search with second-largest element in [143, 145] into two ranges for
the third-largest element, with a lower endpoint above 130.
-/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1

private def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

private def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

private def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

private theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

private def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

private def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))


private theorem minFrom_const_succ (x lo n : ℕ) :
    minFrom (fun _ => x) lo (n+1) = min x 512 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [minFrom, ih, ← min_assoc, min_self]

private theorem minFrom_const_pos (x lo n : ℕ) (hn : 0 < n) :
    minFrom (fun _ => x) lo n = min x 512 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact minFrom_const_succ x lo k

private def bellLeaf (n m b : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then min (lo+(expand n j-j)) 512
    else 512) (m-2^n) (m/2+1-(m-2^n))

/-- For the first layer the inner budget does not change the summand. -/
private theorem bellLeaf_eq (n m b : ℕ) :
    bell n m b (fun i _ => expand n i-i) = bellLeaf n m b := by
  unfold bell bellLeaf
  apply congrArg (fun f => minFrom f (m-2^n) (m/2+1-(m-2^n)))
  funext j
  dsimp only
  split
  · rename_i h
    rw [minFrom_const_pos]
    omega
  · rfl

private def digit (x i : ℕ) := (x >>> (8*i)) % 256

private def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

private def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

private def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
private def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

private theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
private def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

private theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

private theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

private theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


private def thirdStage : ℕ × ℕ × ℕ × ℕ :=
  ⟨49, 134, 136, 0x4801490000000000000000000000464648480448000000000000000000004646464646054900000000000000004747474747474707490000000000464747474747474747470a480046464646464646464646464646460e464245474747474747474747474747470f470043464747484848484848484848480e480044444646484848484848484848480e494444444447494949494949494949490f4900000000454849494949494949494a0b4a00000000000000484848484848484a084b00000000000000004949494949494b074b000000000000000000494949494a4a064c0000000000000000474848484a4b4b074c00000000000000000046494b4b4b4b064b00000000000000000000004a4c4c4c044c0000000000000000000000004b4c4c034d0000000000000000000000494b4b4d044d00000000000000000000000000494c024e000000000000000000000000004a4d024e00000000000000000000004b4b4d4d044d0000000000000000000000004b4b4b034e00000000000000000000004c4c4c4c044e0000000000000000004b4c4c4c4c4c064d0000000000000000004b4b4b4b4b4b064b00000000000000000000004c4c4c4c044c0000000000000000000000004c4c4c034d00000000000000000000004b4b4b4d044d00000000000000000000000000494c024e000000000000000000000000004a4d024e0000000000000000000000474b4d4d044d000000000000000000000000484b4b034e00000000000000000000004848484c044e000000000000000000494949494c4c064d0000000000000000494949494b4b4b074b000000000000000000484848484848064c000000000000000049494949494949074c000000000000004949494949494949084b0000000048484848484848484848480b494646464646464646464646464646460f460047474747474747474747474747470e470048484848484848484848484848480e480048484848484848484848484848480e494949494949494949494949494949490f4900000000494949494949494949494a0b4a00000000000000484848484848484a084b00000000000000004949494949494b074b000000000000000000494949494a4a064c0000000000000000484848484a4b4b074c00000000000000000046494b4b4b4b064b00000000000000000000004a4c4c4c044c0000000000000000000000004b4c4c034d0000000000000000000000494b4b4d044d00000000000000000000000000494c024e000000000000000000000000004a4d024e00000000000000000000004b4b4d4d044d0000000000000000000000004b4b4b034e00000000000000000000004c4c4c4c044e0000000000000000004b4c4c4c4c4c064d0000000000000000004b4b4b4b4b4b064b00000000000000000000004c4c4c4c044c0000000000000000000000004c4c4c034d00000000000000000000004b4b4b4d044d00000000000000000000000000494c024e000000000000000000000000004a4d024e0000000000000000000000474b4d4d044d000000000000000000000000484b4b034e00000000000000000000004848484c044e000000000000000000494949494c4c064d0000000000000000494949494b4b4b074b000000000000000000484848484848064c000000000000000049494949494949074c000000000000004949494949494949084b0000000047474848484848484848480b494444464646464646464646464646460f460040434343474747474747474747470e47003f3f3f3f444747474747474747470e484040404040444446464646464646480f480040404040404040434343444444440e4a00000000003f3f3f3f3f3f3f4141410a4c00000000000000003d3d3d3d3d3d3d074e000000000000000000003e3e3e3e3e055000000000000000000000003e3e3e3e045200000000000000000000000000003d0154⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem third_largest {A : Finset ℕ} {b : ℕ}
    (hcert : verifyStage thirdStage (bellLeaf 7) = true)
    (hA : A ⊆ Icc 1 157) (hmax : 157 ∈ A) (hb : b ∈ A.erase 157)
    (htop : ∀ y ∈ A.erase 157, y ≤ b) (hcard : A.card=9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ c ∈ (A.erase 157).erase b, 132 ≤ c ∧ c < b ∧
      ∀ y ∈ (A.erase 157).erase b, y ≤ c := by
  have hsd : Erdos1.IsSumDistinctSet A 157 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := (A.erase 157).erase b
  have hU : U.card=7 := by rw [card_erase_of_mem hb, card_erase_of_mem hmax, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  let c := U.max' hne
  have hc : c ∈ U := max'_mem U hne
  have hcTop : ∀ y ∈ U, y ≤ c := fun y hy => le_max' U y hy
  have hcb : c < b := lt_of_le_of_ne (htop _ (mem_of_mem_erase hc)) (mem_erase.mp hc).1
  have hbA : b ∈ A := mem_of_mem_erase hb
  have hbNe : b ≠ 157 := (mem_erase.mp hb).1
  have hbHi : b ≤ 157 := (mem_Icc.mp (hA hbA)).2
  let P : Finset ℕ := {157,b}
  have hPcard : P.card = 2 := by simp [P, card_insert_of_notMem, Ne.symm hbNe]
  have hPbound : ∀ x ∈ P, x ≤ 157 := by
    intro x hx
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  have hcover : P ∪ U = A := by
    change insert 157 {b} ∪ (A.erase 157).erase b = A
    rw [insert_union, singleton_union, insert_erase hb, insert_erase hmax]
  have hdis : Disjoint P U := by
    refine disjoint_left.mpr ?_
    intro x hx hxU
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact notMem_erase 157 A (mem_of_mem_erase hxU)
    · exact notMem_erase _ _ hxU
  obtain ⟨t, ht⟩ := exists_rank hsd (m := 182) (by rw [hcard]; decide)
  have hh := envelope_sound P U hdis 7 c 157 hU (by decide) hcTop
    (hcb.le.trans hbHi) hPbound (by rw [hcover,hcard]) t 157 (by rw [hcover]; exact window hsd t 157)
  rw [hcover, hPcard, ht] at hh
  have hw := window hsd t c
  rw [ht, Nat.add_comm 182 c] at hw
  have hbound := Nat.le_of_add_le_add_right (hh.trans hw)
  refine ⟨c,hc, ?_, hcb,hcTop⟩
  have lower (m b : ℕ) : lookup thirdStage m b ≤ bell 7 m b (fun i _ => expand 7 i-i) := by
    calc
      _ ≤ bellLeaf 7 m b := lookup_le hcert m b
      _ = _ := (bellLeaf_eq 7 m b).symm
  have final : 132 ≤ bell 8 182 157 (lookup thirdStage) := by decide +kernel
  exact (envelope_third_from_view bell expand (bell_agrees minFrom bell expand
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl))
    (fun _ _ => rfl)
    _ lower final).trans hbound

def H1 : Prop :=
  ∀ (A : Finset ℕ) (b c : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x^2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    c ∈ (A.erase 157).erase b → 132 ≤ c → c ≤ 137 →
    (∀ y ∈ (A.erase 157).erase b, y ≤ c) →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H2 : Prop :=
  ∀ (A : Finset ℕ) (b c : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x^2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    c ∈ (A.erase 157).erase b → 138 ≤ c → c < b →
    (∀ y ∈ (A.erase 157).erase b, y ≤ c) →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H3 : Prop := verifyStage thirdStage (bellLeaf 7) = true

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hlo hhi hcert A b hA hmax hb hbLo hbHi htop hcard hsq hsum htwo
  by_contra hno
  obtain ⟨c,hc,hcLo,hcLt,hcTop⟩ := third_largest hcert hA hmax hb htop hcard hno
  rcases le_or_gt c 137 with h | h
  · exact hno (hlo A b c hA hmax hb hbLo hbHi htop hcard hsq hsum htwo hc hcLo h hcTop)
  · exact hno (hhi A b c hA hmax hb hbLo hbHi htop hcard hsq hsum htwo hc h hcLt hcTop)

theorem verify_thirdStage_blocks
    (block0 : everyFrom (rowOK thirdStage (bellLeaf 7)) 0 4 = true)
    (block4 : everyFrom (rowOK thirdStage (bellLeaf 7)) 4 4 = true)
    (block8 : everyFrom (rowOK thirdStage (bellLeaf 7)) 8 4 = true)
    (block12 : everyFrom (rowOK thirdStage (bellLeaf 7)) 12 4 = true)
    (block16 : everyFrom (rowOK thirdStage (bellLeaf 7)) 16 4 = true)
    (block20 : everyFrom (rowOK thirdStage (bellLeaf 7)) 20 4 = true)
    (block24 : everyFrom (rowOK thirdStage (bellLeaf 7)) 24 4 = true)
    (block28 : everyFrom (rowOK thirdStage (bellLeaf 7)) 28 4 = true)
    (block32 : everyFrom (rowOK thirdStage (bellLeaf 7)) 32 4 = true)
    (block36 : everyFrom (rowOK thirdStage (bellLeaf 7)) 36 4 = true)
    (block40 : everyFrom (rowOK thirdStage (bellLeaf 7)) 40 4 = true)
    (block44 : everyFrom (rowOK thirdStage (bellLeaf 7)) 44 4 = true)
    (block48 : everyFrom (rowOK thirdStage (bellLeaf 7)) 48 4 = true)
    (block52 : everyFrom (rowOK thirdStage (bellLeaf 7)) 52 4 = true)
    (block56 : everyFrom (rowOK thirdStage (bellLeaf 7)) 56 4 = true)
    (block60 : everyFrom (rowOK thirdStage (bellLeaf 7)) 60 4 = true)
    (block64 : everyFrom (rowOK thirdStage (bellLeaf 7)) 64 4 = true)
    (block68 : everyFrom (rowOK thirdStage (bellLeaf 7)) 68 4 = true)
    (block72 : everyFrom (rowOK thirdStage (bellLeaf 7)) 72 4 = true)
    (block76 : everyFrom (rowOK thirdStage (bellLeaf 7)) 76 4 = true)
    (block80 : everyFrom (rowOK thirdStage (bellLeaf 7)) 80 4 = true)
    (block84 : everyFrom (rowOK thirdStage (bellLeaf 7)) 84 4 = true)
    (block88 : everyFrom (rowOK thirdStage (bellLeaf 7)) 88 4 = true)
    (block92 : everyFrom (rowOK thirdStage (bellLeaf 7)) 92 4 = true)
    (block96 : everyFrom (rowOK thirdStage (bellLeaf 7)) 96 4 = true)
    (block100 : everyFrom (rowOK thirdStage (bellLeaf 7)) 100 4 = true)
    (block104 : everyFrom (rowOK thirdStage (bellLeaf 7)) 104 4 = true)
    (block108 : everyFrom (rowOK thirdStage (bellLeaf 7)) 108 4 = true)
    (block112 : everyFrom (rowOK thirdStage (bellLeaf 7)) 112 4 = true)
    (block116 : everyFrom (rowOK thirdStage (bellLeaf 7)) 116 4 = true)
    (block120 : everyFrom (rowOK thirdStage (bellLeaf 7)) 120 4 = true)
    (block124 : everyFrom (rowOK thirdStage (bellLeaf 7)) 124 4 = true)
    (block128 : everyFrom (rowOK thirdStage (bellLeaf 7)) 128 4 = true)
    (block132 : everyFrom (rowOK thirdStage (bellLeaf 7)) 132 2 = true)
    : H3 := by
  have through4 := every_append 4 (every_zero _) block0 (by decide)
  have through8 := every_append 8 through4 block4 (by decide)
  have through12 := every_append 12 through8 block8 (by decide)
  have through16 := every_append 16 through12 block12 (by decide)
  have through20 := every_append 20 through16 block16 (by decide)
  have through24 := every_append 24 through20 block20 (by decide)
  have through28 := every_append 28 through24 block24 (by decide)
  have through32 := every_append 32 through28 block28 (by decide)
  have through36 := every_append 36 through32 block32 (by decide)
  have through40 := every_append 40 through36 block36 (by decide)
  have through44 := every_append 44 through40 block40 (by decide)
  have through48 := every_append 48 through44 block44 (by decide)
  have through52 := every_append 52 through48 block48 (by decide)
  have through56 := every_append 56 through52 block52 (by decide)
  have through60 := every_append 60 through56 block56 (by decide)
  have through64 := every_append 64 through60 block60 (by decide)
  have through68 := every_append 68 through64 block64 (by decide)
  have through72 := every_append 72 through68 block68 (by decide)
  have through76 := every_append 76 through72 block72 (by decide)
  have through80 := every_append 80 through76 block76 (by decide)
  have through84 := every_append 84 through80 block80 (by decide)
  have through88 := every_append 88 through84 block84 (by decide)
  have through92 := every_append 92 through88 block88 (by decide)
  have through96 := every_append 96 through92 block92 (by decide)
  have through100 := every_append 100 through96 block96 (by decide)
  have through104 := every_append 104 through100 block100 (by decide)
  have through108 := every_append 108 through104 block104 (by decide)
  have through112 := every_append 112 through108 block108 (by decide)
  have through116 := every_append 116 through112 block112 (by decide)
  have through120 := every_append 120 through116 block116 (by decide)
  have through124 := every_append 124 through120 block120 (by decide)
  have through128 := every_append 128 through124 block124 (by decide)
  have through132 := every_append 132 through128 block128 (by decide)
  have through134 := every_append 134 through132 block132 (by decide)
  exact verifyStage_of_rows _ _ 134 rfl through134


end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
