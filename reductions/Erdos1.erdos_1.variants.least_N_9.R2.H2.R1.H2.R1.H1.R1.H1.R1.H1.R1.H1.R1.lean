import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Credit: @MasonEAX1337

/-!
# Fourth-largest element in the maximum-157 case

With three elements fixed, the rank-193 envelope forces the largest of the
six remaining elements to be at least 113. This narrows the search when
the second-largest element lies in [143, 145] and the third in [132, 137].
-/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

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


private def fourthStage1 : ℕ × ℕ × ℕ × ℕ :=
  ⟨6, 97, 152, 0x18011800000000000000000000000000000018180219000000000000000000000000001919191904190000000000000000000000001a1a1a1a1a051a0000000000000000000000181a1a1a1a1b061b000000000000000000001919191b1b1b1b071c000000000000000019191a1a1a1b1b1c1c091c0000000000000017191a1a1a1a1a1a1c1d0a1d0000000000000018181a1b1b1b1b1b1b1d0a1e0000000000000019191b1c1c1c1c1c1c1e0a1e00000000000000191a1a1c1c1c1c1d1d1d0a1f000000000000001a1b1b1d1d1d1d1e1e1e0a1f000000000000001c1c1d1d1e1e1e1e1e1e0a1e000000000000001c1c1c1c1e1f1f1f1f1f0a1f00000000000000001d1d1d1d1f20202020092000000000000000001c1d1d1e1e202020200921000000000000001a1c1c1e1f1f212121210a2100000000000000001a1a1d1f20202121220922000000000000000000001b1e202020202207230000000000000000001c1c1f21212121230823000000000000000000001d1d202121222207240000000000000000001e1e1e20202223230824000000000000001e1e1e1e1e21232323230a2300000000000000001f1f1f1f1f2224242409240000000000000000202020202020232424092500000000000000202020202121212323250a25000000000000001f2121212121212121240a2600000000000000202121222222222222250a2600000000000000202223232323232325250a250000000000000000212323232323232323092600000000000000222224242424242424240a260000000000000000242424242424242424092500000000000000232323232323232323230a2300000000000000242424242424242424240a24000000000000000025252525252525252509250000000000000000252525252525252525092600000000000000262626262626262626260a26000000000000000026262626262626262709270000000000000000000025252525252527072800000000000000000026262626262626280828000000000000000000002626262626272707290000000000000000002424252525272828082900000000000000232323232326282828280a28000000000000000024242424242729292909290000000000000000242424242525282929092a000000000000002223232325262628282a0a2a000000000000001f2121212426262626290a2b000000000000001e1e1e2225272727272a0a2b000000000000001f1f2326272728282a2a0a2a000000000000001f2020242626282828280a2b00000000000000202121242427292929290a2b00000000001f21212121252829292929290c2a00191d2022222222262828282828282828102800151a1e2122222323262629292929292910290000161b1f2121232323232729292929290f2a0010171c1f1f222424242427272828282a102a000011181c1c20232424242424262626290f2b00001218181d212323232323232323272a0f2b121212191e000024242424242424282a2a112a00000013000000002424242424252528280e2b00000000000000222223232325252525290a2b00000000000000212121242626262629290a2a00000000000000222526262626262828280a280000000000000000232525252525252525092900000000000000202323262626262626260a2900000000000000202426262626262626260a2800000000002124242525252525252525250c26001d212123232323232323232323232323102300001d1d202020242424242424242424240f24000017171c1c1c212424242424242424240f250016161616161d212123232323232323251025000000171717171d1d20202021212121240e2600000000000017171c1c1c1e1e1e1e22250b260000000000000016161a1a1a1a1f2325250a25000000000000000014141414141b2023230926000000000000001515151515151c2020240a260000000000000016161616161c1c2124240a2500000000000000161616161d21212323230a230000000000000000171717171d1d2020200924000000000000001717171717171c1c1c210a2400000000000000161616161616161d21210a230000000000171717171717171d1d2020200c21001717171717171717171c1c1c1e1e1e1e101e000016161616161616161616161a1a1a1a0f1f001414141414141414141414141414141b101f0015151515151515151515151515151515102000000000151515151515151515151515150d22000000000000000014141414141414141409240000000000000000000012121212121212072600000000000000000000000f0f0f0f0f0f06280000000000000000000000000000101010032a⟩

private def fourthStage2 : ℕ × ℕ × ℕ × ℕ :=
  ⟨54, 140, 96, 0x4345024700000000003f434346460546000000003b3c4343444406470000003a3a3d414244450748003438383d3e4343454609482a3035353c3e414344460a492a31313a3e3e424244460a492b373e3e3f3f434545470a4800333c3d3f404444444609492d393e3e4041444545450a49003e3f4144454546464609483f4143454646464646460a46004040424547474747470947003f3f41434646474747094800000040404444464646074900000041414144444449074900000041414141414148074a00000000424242424246064b0000004141424242434a074b0000003f3f4141414448074c00000000003f3f44454a054c00000000004345484b4b054b00000000000045454949044c00000000000045464646044d0000000000000046474b034d00000000000000004748024e0000000000000046484b034e00000000000046484a4c044d00000000000045474749044e0000000000464646484a054e00000000004647474b4b054d000000454648484b4b4b074b00000043434648484848074c00000000444447494949064d0000004445454849494a074d0000004245454648484a074e0000004343464646494a074e003f3f4343434749494b094d0039393f3f3f4647474a094e373939393944464646490a4e00003a4144444447474a084d00004545454548484a4a084b00000000464646464848064c00000000464646464646064c00004547474747474747084b000047474747474747470849464646464646464646460a460047474747474747474709470045454747474747474709480000004545454646464607490000004242444444444907490000003e3e4141414148074a00000000383d3d3d3d46064b0000003737373737434a074b00000038383838383f48074c0000000000393939454a054c00000000003a41484b4b054b0000000000003b454949044c0000000000003b414646044d0000000000000042424b034d00000000000000003c48024e000000000000003d444b034e0000000000003e484a4c044d0000000000003e444749044e00000000003c3e43454a054e00000000003d3f474b4b054d0000003e4348484b4b4b074b0000003d3d4444484848074c000000003d3e3e444444064d000000393c3e3e3e3e4a074d0000003a3a3d3f3f3f46074e0000003b3b3e3f3f404a074e003b3b3c3e3e4046494b094d003a3a3c3c3c3f404547094e38383a3b3d3d3f3f41490a4e00393c3c3d3d4045474a094d3a3c3c3c3f4346484a4a0a4b003a3a3a3d3d40444646094c35393b3b3b3e3e4040460a4c3a3b3b3c3c3e3e4247470a4b383a3a3c3c3c3c4343470a4b00353538383b3d3d3d3d094d00000035353535393c3d074f00000000313436363636065100000000002e323536360553000000000000000033350255⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem fourth_largest {A : Finset ℕ} {b c : ℕ} (h3 : verifyStage fourthStage1 (bellLeaf 6) = true)
    (h4 : verifyStage fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1)) = true)
    (hA : A ⊆ Icc 1 157) (hmax : 157 ∈ A) (hb : b ∈ A.erase 157)
    (hc : c ∈ (A.erase 157).erase b)
    (htop : ∀ y ∈ (A.erase 157).erase b, y ≤ c) (hcard : A.card=9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ d ∈ ((A.erase 157).erase b).erase c, 113 ≤ d ∧ d < c ∧
      ∀ y ∈ ((A.erase 157).erase b).erase c, y ≤ d := by
  have hsd : Erdos1.IsSumDistinctSet A 157 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := ((A.erase 157).erase b).erase c
  have hU : U.card=6 := by
    rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem hmax, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  let d := U.max' hne
  have hd : d ∈ U := max'_mem U hne
  have hdTop : ∀ y ∈ U, y ≤ d := fun y hy => le_max' U y hy
  have hdc : d < c := lt_of_le_of_ne (htop _ (mem_of_mem_erase hd)) (mem_erase.mp hd).1
  have hbNe : b ≠ 157 := (mem_erase.mp hb).1
  have hcNb : c ≠ b := (mem_erase.mp hc).1
  have hcN157 : c ≠ 157 := (mem_erase.mp (mem_of_mem_erase hc)).1
  have hbHi : b ≤ 157 := (mem_Icc.mp (hA (mem_of_mem_erase hb))).2
  have hcHi : c ≤ 157 := (mem_Icc.mp (hA (mem_of_mem_erase (mem_of_mem_erase hc)))).2
  let P : Finset ℕ := {157,b,c}
  have hPcard : P.card = 3 := by
    simp [P, card_insert_of_notMem, Ne.symm hbNe, Ne.symm hcNb, Ne.symm hcN157]
  have hPbound : ∀ x ∈ P, x ≤ 157 := by
    intro x hx
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hcover : P ∪ U = A := by
    change insert 157 (insert b {c}) ∪ ((A.erase 157).erase b).erase c = A
    rw [insert_union, insert_union, singleton_union, insert_erase hc, insert_erase hb, insert_erase hmax]
  have hdis : Disjoint P U := by
    refine disjoint_left.mpr ?_
    intro x hx hxU
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact notMem_erase 157 A (mem_of_mem_erase (mem_of_mem_erase hxU))
    · exact notMem_erase _ _ (mem_of_mem_erase hxU)
    · exact notMem_erase _ _ hxU
  obtain ⟨t, ht⟩ := exists_rank hsd (m := 193) (by rw [hcard]; decide)
  have hh := envelope_sound P U hdis 6 d 157 hU (by decide) hdTop
    (hdc.le.trans hcHi) hPbound (by rw [hcover,hcard]) t 157
    (by rw [hcover]; exact window hsd t 157)
  rw [hcover, hPcard, ht] at hh
  have hw := window hsd t d
  rw [ht, Nat.add_comm 193 d] at hw
  have hbound := Nat.le_of_add_le_add_right (hh.trans hw)
  refine ⟨d,hd, ?_, hdc,hdTop⟩
  have hfirst (m b : ℕ) : lookup fourthStage1 m b ≤ bell 6 m b (fun i _ => expand 6 i-i) := by
    calc
      _ ≤ bellLeaf 6 m b := lookup_le h3 m b
      _ = _ := (bellLeaf_eq 6 m b).symm
  have hsecond (m b : ℕ) : lookup fourthStage2 m b ≤ bell 7 m b (lookup fourthStage1) :=
    lookup_le h4 m b
  have hfinal : 113 ≤ bell 8 193 157 (lookup fourthStage2) := by decide +kernel
  exact (envelope_fourth_from_view bell expand (bell_agrees minFrom bell expand
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl))
    (fun _ _ => rfl)
    _ _ hfirst hsecond hfinal).trans hbound

def H1 : Prop :=
  ∀ (A : Finset ℕ) (b c d : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x^2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    c ∈ (A.erase 157).erase b → 132 ≤ c → c ≤ 137 →
    (∀ y ∈ (A.erase 157).erase b, y ≤ c) →
    d ∈ ((A.erase 157).erase b).erase c →
    113 ≤ d → d ≤ 122 →
    (∀ y ∈ ((A.erase 157).erase b).erase c, y ≤ d) →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H2 : Prop :=
  ∀ (A : Finset ℕ) (b c d : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x^2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    c ∈ (A.erase 157).erase b → 132 ≤ c → c ≤ 137 →
    (∀ y ∈ (A.erase 157).erase b, y ≤ c) →
    d ∈ ((A.erase 157).erase b).erase c →
    123 ≤ d → d < c →
    (∀ y ∈ ((A.erase 157).erase b).erase c, y ≤ d) →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H3 : Prop :=
  verifyStage fourthStage1 (bellLeaf 6) = true

def H4 : Prop :=
  verifyStage fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hlo hhi h3 h4 A b c hA hmax hb hbLo hbHi htopB hcard hsq hsum htwo hc hcLo hcHi htopC
  by_contra hno
  obtain ⟨d,hd,hdLo,hdLt,hdTop⟩ := fourth_largest h3 h4 hA hmax hb hc htopC hcard hno
  rcases le_or_gt d 122 with h | h
  · exact hno (hlo A b c d hA hmax hb hbLo hbHi htopB hcard hsq hsum htwo hc hcLo hcHi htopC hd hdLo h hdTop)
  · exact hno (hhi A b c d hA hmax hb hbLo hbHi htopB hcard hsq hsum htwo hc hcLo hcHi htopC hd h hdLt hdTop)

theorem verify_fourthStage1_blocks
    (block0 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 0 4 = true)
    (block4 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 4 4 = true)
    (block8 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 8 4 = true)
    (block12 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 12 4 = true)
    (block16 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 16 4 = true)
    (block20 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 20 4 = true)
    (block24 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 24 4 = true)
    (block28 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 28 4 = true)
    (block32 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 32 4 = true)
    (block36 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 36 4 = true)
    (block40 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 40 4 = true)
    (block44 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 44 4 = true)
    (block48 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 48 4 = true)
    (block52 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 52 4 = true)
    (block56 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 56 4 = true)
    (block60 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 60 4 = true)
    (block64 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 64 4 = true)
    (block68 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 68 4 = true)
    (block72 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 72 4 = true)
    (block76 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 76 4 = true)
    (block80 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 80 4 = true)
    (block84 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 84 4 = true)
    (block88 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 88 4 = true)
    (block92 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 92 4 = true)
    (block96 : everyFrom (rowOK fourthStage1 (bellLeaf 6)) 96 1 = true)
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
  have through97 := every_append 97 through96 block96 (by decide)
  exact verifyStage_of_rows _ _ 97 rfl through97

theorem verify_fourthStage2_blocks
    (block0 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 0 4 = true)
    (block4 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 4 4 = true)
    (block8 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 8 4 = true)
    (block12 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 12 4 = true)
    (block16 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 16 4 = true)
    (block20 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 20 4 = true)
    (block24 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 24 4 = true)
    (block28 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 28 4 = true)
    (block32 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 32 4 = true)
    (block36 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 36 4 = true)
    (block40 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 40 4 = true)
    (block44 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 44 4 = true)
    (block48 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 48 4 = true)
    (block52 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 52 4 = true)
    (block56 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 56 4 = true)
    (block60 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 60 4 = true)
    (block64 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 64 4 = true)
    (block68 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 68 4 = true)
    (block72 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 72 4 = true)
    (block76 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 76 4 = true)
    (block80 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 80 4 = true)
    (block84 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 84 4 = true)
    (block88 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 88 4 = true)
    (block92 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 92 4 = true)
    (block96 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 96 4 = true)
    (block100 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 100 4 = true)
    (block104 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 104 4 = true)
    (block108 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 108 4 = true)
    (block112 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 112 4 = true)
    (block116 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 116 4 = true)
    (block120 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 120 4 = true)
    (block124 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 124 4 = true)
    (block128 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 128 4 = true)
    (block132 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 132 4 = true)
    (block136 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 136 4 = true)
    : H4 := by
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
  have through136 := every_append 136 through132 block132 (by decide)
  have through140 := every_append 140 through136 block136 (by decide)
  exact verifyStage_of_rows _ _ 140 rfl through140


end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
