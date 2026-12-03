import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @MasonEAX1337

/-!
# Fifth-largest element in the maximum-157 case

The rank-186 envelope gives a lower bound of 92 for the largest of five
remaining elements. Three checked tables encode the layers used by
that envelope. The residual search keeps the established ranges of the
larger four elements.
-/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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


private def fifthStage1 : ℕ × ℕ × ℕ × ℕ :=
  ⟨0, 65, 312, 0x400000000000000000000000000000000000000000000000000000000000000000001010101010501000000000000000000000000000000000000000000000000000000000000000202020202020602000000000000000000000000000000000000000000000000000000000000030303030303030703000000000000000000000000000000000000000000000000000000000004040404040404040804000000000000000000000000000000000000000000000000000000000505050505050505050905000000000000000000000000000000000000000000000000000000050505050505050505050a06000000000000000000000000000000000000000000000000000606060606060606060606060c06000000000000000000000000000000000000000000000000070707070707070707070707070d07000000000000000000000000000000000000000000000008080808080808080808080808080e08000000000000000000000000000000000000000000000808080808080808080808080808090f0900000000000000000000000000000000000000000009090909090909090909090909090909100a000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a120a0000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b100b000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0f0c000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0f0d000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0c0d0d0f0d000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0d0e0f0e000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0e0f0f000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0d0d0d0f0f0f000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0f100000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0e0e0f0f0f1010000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0e0f0f0f0f0f0f120f0000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0f10101010101010000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0e0e10111111110f11000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0e0f0f111111110f12000000000000000000000000000000000000000000000a0a0a0a0a0a0a0d0f1010121212120f12000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0e1011111212130f13000000000000000000000000000000000000000000000b0b0b0b0b0b0b0c0c0f11111111130f14000000000000000000000000000000000000000000000a0a0a0a0a0a0c0d0d1012121212140f14000000000000000000000000000000000000000000000808080808080b0d0e0e11121213130f15000000000000000000000000000000000000000000050505050505090c0e0f0f1111131414101500000000000000000000000000000000000000000000000000060a0d0f0f0f0f121414141412140000000000000000000000000000000000000000010101010101070b0e10101010131515151115000000000000000000000000000000000000000002020202020202080c0f101011111415151116000000000000000000000000000000000000000303030303030303090d0f0f1112121414161216000000000000000000000000000000000000000404040404040404040a0d0d1012121212151217000000000000000000000000000000000005050505050505050505050a0a0e1113131313161417000000000000000000000000000005050505050505050505050505050b0f12131314141616171600000000000000000000000000000006060606060606060606060606060c10121214141414161700000000000000000000000000000000070707070707070707070707070d101013151515151517000000000000000000000000000008080808080808080808080808080d0d1114151515151517160000000000000000000000080808080808080808080808080808080e1214141414141414141a14000000000000000000000009090909090909090909090909090909090f12121515151515151a1500000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f1315151515151a16000000000000000000000000000a00000a00000a0a0a0a0a0a0a0a0a0a0a101313141414161816000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b10101212121512170000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0f0f0f13161317000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a101416161216000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1114141217000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c111115121700000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c121515141600000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d121214141417140000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111161500000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12141500000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1212141400000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111171200000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f1a0f000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a18100000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b191000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1a0f00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1d0d00000000080808080808080808080808080808080808080808080808080808080808080808210a050505050505050505050505000505050505050505050505050505050505050505050505052506000000000000000000000000000000000000000000000000000000000000000000000000002505⟩

private def fifthStage2 : ℕ × ℕ × ℕ × ℕ :=
  ⟨5, 96, 200, 0x18011900000000000000000000000000000000000000001818190319000000000000000000000000000000000000001717171a041a000000000000000000000000000000000000141718181a051b0000000000000000000000000000000000121416181819061c0000000000000000000000000000000610141417171a1c081c000000000000000000000000000007070d141515151a1b091d000000000000000000000000000707080812151616191c0a1e000000000000000000000008080808090f141616171c1d0c1e000000000000000000000808090909090a121515181b1d0d1f0000000000000000090909090a0a0a0a0f131318191d1d0f1f00000000000a0a0a0a0a0a0a0a0a0a1010171a1d1e1e1e121e00000000000000000a0b0b0b0b0b0b0b0b151a1b1e1f1f0f1f000000000000000000000c0c0c0c0c0c0c12191b1d1f1f0d2000000000000000000000000d0d0d0d0d0d0d171b1b1e1e0c21000000000000000000000d0d0d0d0d0e0e141b1c1c1c210d210000000000000000000000000e0e0e0e0f0f191c1d1d200b22000000000000000000000000000f0f0f0f10161b1d1d1e0a230000000000000000000000000f0f10101011191c1c1f220b23000000000000000000000000001010101011161a1a1f200a2400000000000000000000000010111111111117171e20220b24000000000000000000000f111212121212121c202023230d23000000000000000000000000121212121313191e2021210b24000000000000000000000000001313131314141e1f21220a250000000000000000000000001213131414151b202022230b25000000000000000000000000001212141515161e2021230a260000000000000000000000001313131515161b1f1f21230b2600000000000000000000141414141516161c1c202222240d2500000000000000000000001414141414161717212121230c260000000000000000000015151515151517181e212222220d2600000000000000001515151515161618192122222323230f2500000000001414141414161617191e202223232323232312230000000000000000151515151717191d1f2224242424240f24000000000000000000001616161618181a2023232424240d2500000000000000000000001616171717191d21212323230c2600000000000000000000171717171818181e1e212121260d26000000000000000000000000171718181919191e1e1e250b2700000000000000000000000000161618191919191919230a28000000000000000000000000171717191a1a1a1a1a20270b28000000000000000000000000001718181a1b1b1b1b1b250a29000000000000000000000000161819191b1b1b1b1c22270b29000000000000000000001417191a1a1c1c1c1c1d2528280d28000000000000000000000000181a1a1b1c1c1d1d2226260b2900000000000000000000000000181a1b1b1b1d1d1d23230a2a0000000000000000000000001616191b1c1c1e1e1e1e280b2a0000000000000000000000000017171a1c1d1d1e1e1f250a2b0000000000000000000000001718181b1d1d1d1d1f20280b2b00000000000000000000161818191c1e1e1e1e202527290d2a0000000000000000000000171719191c1d1e1e1e2024260c2b00000000000000000000151717181a1a1d1d1d1f1f21270d2b00000000000000001215151819191b1e1e1e1e202428280f2a00000000000d12121414141a1a1d1e1e1f1f25252828281228000000000000000d111111151a1b1b1d1d1f2020252525102900000000000000000c0c0c1216191b1b1b1b1e202020200f2a000000000000000d0d0d0d13171a1c1c1c1c1f21212127102a00000000000000000d0d0e0e14181b1c1c1d1d202121220f2b000000000000000c0c0e0e0f14191b1b1d1d1e20202227102b00000000000a0a0d0d0f0f1515191c1c1e1e1e21222628122a0000000000000b0b0b0e0e1010161a1a1c1d1f1f212123112b00000000000b0c0c0c0c0f0f00151a1a1b1e1e1f1f2226122b0000000a0c0c0d0d000000000000191b1c1e1e1e212427142a080b0b00000000000000000000161c1c1c1f1f2225272717280009000000000000000000000000171b1d1d1d2020222216290000000000000000000000000012151b1d1d1e1e2020230a290000000000000000000000001016161c1c1e1e1e1e24240b2800000000000000000011111117171a1c1f1f1f1f2424240e26000000000011121212121717171d1f1f1f1f1f23232323122300000000000000001212121212181c1e1e1e1e1e1e1e1e0f240000000000000000000013131313191c1c1f1f1f1f1f1f0d25000000000000000000001313141419191d1f1f1f1f1f200d25000000000000000000001212141414141a1d1d1e1e1e200d26000000000000000000000013131515151a1a1c1c1c1f200c26000000000000000000001114141515151919191d1f1f210d25000000000000000000000e12121414141414141a1d1d200d26000000000000000000000000001212151515151a1a1c1f0a260000000000000000000000000000131515151519191d200925000000000000000000000000001313141414141a1e20200a2300000000000000000000000000001012121212151b1e1e0924000000000000000000000000000b0f0f0f0f1313191b1c0a240000000000000000000000000a0a0a0a1010141419191d0b230000000000000000000b0b0b0b0b0b11111414141a1d1d0e2100000000000c0c0c0c0c0c0c0c11111115151a1a1c1c1c121e00000000000000000c0c0c0c0c0c0c0c121215151919190f1f0000000000000000000d0d0d0d0d0d0d0d1212121414160e1f00000000000000000d0d0d0d0d0d0d0d0d0d11111111170f1e00000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c120f1f00000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0c21000000000000000000000000000d0d0d0d0d0d0d0d0d0d0a2300000000000000000000000000000c0c0c0c0c0c0c0c0c09250000000000000000000000000000000000000a0a0a0a0a05270000000000000000000000000000000000000000000b0b0229⟩

private def fifthStage3 : ℕ × ℕ × ℕ × ℕ :=
  ⟨51, 136, 160, 0x3c420248000000000000000000000000000000393b3f0349000000000000000000000000003434393a44054900000000000000000000313234373a3f44450848000000000000000000282e303035363c41420949000000000000002326292f313436373c3d450b4900000000232324282a2f3235373b3d4145450e481b22242426292a2f323238383d424246464612460000000025272a2a2f2f3333393d3d4343430e47000000000000002a2a2a3030373a3d3e3e3e0b480000000000000000002b2b2b353a3b3e3f3f09490000000000000000002c2c32393b3d3f3f4609490000000000000000002c2c2d373b3b3e3e41094a000000000000000000000000343a3c3c3c41064b000000000000000000000000003a3b3d4046054b0000000000000000000000000000393c3e41044c0000000000000000000000000037393d4044054c000000000000000000000000003b3e3f4449054b00000000000000000000000000003d3d3f44044c00000000000000000000000000003b3b3e43044d00000000000000000000000000003a3a3f46044d000000000000000000000000000038383d41044e0000000000000000000000000033393c3f42054e00000000000000000000000000003c3d4649044d000000000000000000000000000000004144024e000000000000000000000000000000004245024e00000000000000000000000000003e404749044d000000000000000000000000004244474a4a054b000000000000000000000000000042424545044c000000000000000000000000000040404343044d00000000000000000000000000003e414144044d00000000000000000000000000003c3e3f3f044e00000000000000000000000000373a3a4046054e00000000000000000000000000353e414647054d0000000000000000000000000000393f4142044e00000000000000000000000000343e404247054e0000000000000000000000003a3e40424547064d000000000000000000353a3a3e4042464648094b0000000000000000003435353b3b3f414143094c000000000000000000333436363a40404246094c0000000000000032323435353b3f3f4145450b4b000000003333333335363b3c4040404646460e4930303333343436373c40404141414646464612460000000032343435373c3e404141414141410e47000000000000003535373b3d4042424242420b480000000000000000003636383e4141424242094900000000000000000035373b3f3f4141414409490000000000000000003636363c3c3f3f3f44094a00000000000000000000000037373c3c3c43064b000000000000000000000000003737374144054b000000000000000000000000000038383e43044c000000000000000000000000003638394142054c00000000000000000000000000393e404247054b0000000000000000000000000000393d3f46044c000000000000000000000000000037383a42044d000000000000000000000000000036393d44044d00000000000000000000000000003335373e044e000000000000000000000000002e32323640054e00000000000000000000000000002d374047044d000000000000000000000000000000003a41024e000000000000000000000000000000003943024e0000000000000000000000000000363c4247044d000000000000000000000000003c3d454848054b00000000000000000000000000003b424646044c0000000000000000000000000000383b4143044d0000000000000000000000000000383c3c42044d00000000000000000000000000003339393f044e000000000000000000000000003134343a3c054e000000000000000000000000003137373b45054d00000000000000000000000000003232323c044e000000000000000000000000002f2f2f393f054e0000000000000000000000002a2a343a3d45064d0000000000000000002a2b3134353d424446094b000000000000000000292b2c31323a3c3e43094c0000000000000000002a2a2c2d35383a3e40094c000000000000002a2a2b2d323335393b3d430b4b0000000029292b2b2d303234363a3c4044440e4926292a2a2b2b2d313133393b3b4141444444124600000000272a2a2a2c2c2e3438383c3c41410e480000000000000028292b2b2d31333339393a0b4a000000000000000000272a2a2a2c30303434094c000000000000000000002226292a2a2b2b30084e00000000000000000000000000232727292905500000000000000000000000000000002225270352000000000000000000000000000000001f230254⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem fifth_largest {A : Finset ℕ} {b c d : ℕ} (h2 : verifyStage fifthStage1 (bellLeaf 5) = true)
    (h3 : verifyStage fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1)) = true)
    (h4 : verifyStage fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2)) = true)
    (hfinal : 92 ≤ bell 8 186 157 (lookup fifthStage3))
    (hA : A ⊆ Icc 1 157) (hmax : 157 ∈ A) (hb : b ∈ A.erase 157)
    (hc : c ∈ (A.erase 157).erase b) (hd : d ∈ ((A.erase 157).erase b).erase c)
    (htop : ∀ y ∈ ((A.erase 157).erase b).erase c, y ≤ d) (hcard : A.card=9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ e ∈ (((A.erase 157).erase b).erase c).erase d, 92 ≤ e ∧ e < d ∧
      ∀ y ∈ (((A.erase 157).erase b).erase c).erase d, y ≤ e := by
  have hsd : Erdos1.IsSumDistinctSet A 157 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  let U := (((A.erase 157).erase b).erase c).erase d
  have hU : U.card=5 := by
    rw [card_erase_of_mem hd,card_erase_of_mem hc,card_erase_of_mem hb,card_erase_of_mem hmax,hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  let e := U.max' hne
  have he : e ∈ U := max'_mem U hne
  have heTop : ∀ y ∈ U, y ≤ e := fun y hy => le_max' U y hy
  have hed : e < d := lt_of_le_of_ne (htop _ (mem_of_mem_erase he)) (mem_erase.mp he).1
  have hbN : b ≠ 157 := (mem_erase.mp hb).1
  have hcB : c ≠ b := (mem_erase.mp hc).1
  have hcN : c ≠ 157 := (mem_erase.mp (mem_of_mem_erase hc)).1
  have hdC : d ≠ c := (mem_erase.mp hd).1
  have hdB : d ≠ b := (mem_erase.mp (mem_of_mem_erase hd)).1
  have hdN : d ≠ 157 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hd))).1
  have hbHi : b ≤ 157 := (mem_Icc.mp (hA (mem_of_mem_erase hb))).2
  have hcHi : c ≤ 157 := (mem_Icc.mp (hA (mem_of_mem_erase (mem_of_mem_erase hc)))).2
  have hdHi : d ≤ 157 := (mem_Icc.mp (hA (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hd))))).2
  let P : Finset ℕ := {157,b,c,d}
  have hPcard : P.card=4 := by
    simp [P,card_insert_of_notMem, Ne.symm hbN, Ne.symm hcB, Ne.symm hcN,
      Ne.symm hdC, Ne.symm hdB, Ne.symm hdN]
  have hPbound : ∀ x ∈ P, x ≤ 157 := by
    intro x hx
    simp only [P,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hcover : P ∪ U = A := by
    change insert 157 (insert b (insert c {d})) ∪ (((A.erase 157).erase b).erase c).erase d = A
    rw [insert_union, insert_union, insert_union, singleton_union,
      insert_erase hd, insert_erase hc, insert_erase hb, insert_erase hmax]
  have hdis : Disjoint P U := by
    refine disjoint_left.mpr ?_
    intro x hx hxU
    simp only [P,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact notMem_erase _ _ (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hxU)))
    · exact notMem_erase _ _ (mem_of_mem_erase (mem_of_mem_erase hxU))
    · exact notMem_erase _ _ (mem_of_mem_erase hxU)
    · exact notMem_erase _ _ hxU
  obtain ⟨t,ht⟩ := exists_rank hsd (m := 186) (by rw [hcard]; decide)
  have hh := envelope_sound P U hdis 5 e 157 hU (by decide) heTop
    (hed.le.trans hdHi) hPbound (by rw [hcover,hcard]) t 157
    (by rw [hcover]; exact window hsd t 157)
  rw [hcover,hPcard,ht] at hh
  have hw := window hsd t e
  rw [ht,Nat.add_comm 186 e] at hw
  have hbound := Nat.le_of_add_le_add_right (hh.trans hw)
  have hfirst (m b : ℕ) : lookup fifthStage1 m b ≤ bell 5 m b (fun i _ => expand 5 i-i) := by
    calc
      _ ≤ bellLeaf 5 m b := lookup_le h2 m b
      _ = _ := (bellLeaf_eq 5 m b).symm
  have hsecond (m b : ℕ) : lookup fifthStage2 m b ≤ bell 6 m b (lookup fifthStage1) :=
    lookup_le h3 m b
  have hthird (m b : ℕ) : lookup fifthStage3 m b ≤ bell 7 m b (lookup fifthStage2) :=
    lookup_le h4 m b
  refine ⟨e,he,?_,hed,heTop⟩
  exact (envelope_fifth_from_view bell expand
    (bell_agrees minFrom bell expand (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ _ => rfl))
    (fun _ _ => rfl) _ _ _ hfirst hsecond hthird hfinal).trans hbound

def H1 : Prop :=
  ∀ (A : Finset ℕ) (b c d e : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x^2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    c ∈ (A.erase 157).erase b → 132 ≤ c → c ≤ 137 →
    (∀ y ∈ (A.erase 157).erase b, y ≤ c) →
    d ∈ ((A.erase 157).erase b).erase c →
    113 ≤ d → d ≤ 122 →
    (∀ y ∈ ((A.erase 157).erase b).erase c, y ≤ d) →
    e ∈ (((A.erase 157).erase b).erase c).erase d →
    92 ≤ e → e < d →
    (∀ y ∈ (((A.erase 157).erase b).erase c).erase d, y ≤ e) →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H2 : Prop := verifyStage fifthStage1 (bellLeaf 5) = true

def H3 : Prop := verifyStage fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1)) = true

def H4 : Prop := verifyStage fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2)) = true ∧
  92 ≤ bell 8 186 157 (lookup fifthStage3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 A b c d hA hmax hb hbLo hbHi htopB hcard hsq hsum htwo hc hcLo hcHi htopC hd hdLo hdHi htopD
  by_contra hno
  obtain ⟨e,he,heLo,heLt,heTop⟩ := fifth_largest h2 h3 h4.1 h4.2 hA hmax hb hc hd htopD hcard hno
  exact hno (h1 A b c d e hA hmax hb hbLo hbHi htopB hcard hsq hsum htwo
    hc hcLo hcHi htopC hd hdLo hdHi htopD he heLo heLt heTop)

theorem verify_fifthStage1_blocks
    (block0 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 0 4 = true)
    (block4 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 4 4 = true)
    (block8 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 8 4 = true)
    (block12 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 12 4 = true)
    (block16 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 16 4 = true)
    (block20 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 20 4 = true)
    (block24 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 24 4 = true)
    (block28 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 28 4 = true)
    (block32 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 32 4 = true)
    (block36 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 36 4 = true)
    (block40 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 40 4 = true)
    (block44 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 44 4 = true)
    (block48 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 48 4 = true)
    (block52 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 52 4 = true)
    (block56 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 56 4 = true)
    (block60 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 60 4 = true)
    (block64 : everyFrom (rowOK fifthStage1 (bellLeaf 5)) 64 1 = true)
    : H2 := by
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
  have through65 := every_append 65 through64 block64 (by decide)
  exact verifyStage_of_rows _ _ 65 rfl through65

theorem verify_fifthStage2_blocks
    (block0 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 0 4 = true)
    (block4 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 4 4 = true)
    (block8 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 8 4 = true)
    (block12 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 12 4 = true)
    (block16 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 16 4 = true)
    (block20 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 20 4 = true)
    (block24 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 24 4 = true)
    (block28 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 28 4 = true)
    (block32 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 32 4 = true)
    (block36 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 36 4 = true)
    (block40 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 40 4 = true)
    (block44 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 44 4 = true)
    (block48 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 48 4 = true)
    (block52 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 52 4 = true)
    (block56 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 56 4 = true)
    (block60 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 60 4 = true)
    (block64 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 64 4 = true)
    (block68 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 68 4 = true)
    (block72 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 72 4 = true)
    (block76 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 76 4 = true)
    (block80 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 80 4 = true)
    (block84 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 84 4 = true)
    (block88 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 88 4 = true)
    (block92 : everyFrom (rowOK fifthStage2 (fun m b => bell 6 m b (lookup fifthStage1))) 92 4 = true)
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
  exact verifyStage_of_rows _ _ 96 rfl through96

theorem verify_fifthStage3_blocks
    (block0 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 0 4 = true)
    (block4 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 4 4 = true)
    (block8 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 8 4 = true)
    (block12 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 12 4 = true)
    (block16 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 16 4 = true)
    (block20 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 20 4 = true)
    (block24 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 24 4 = true)
    (block28 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 28 4 = true)
    (block32 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 32 4 = true)
    (block36 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 36 4 = true)
    (block40 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 40 4 = true)
    (block44 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 44 4 = true)
    (block48 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 48 4 = true)
    (block52 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 52 4 = true)
    (block56 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 56 4 = true)
    (block60 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 60 4 = true)
    (block64 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 64 4 = true)
    (block68 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 68 4 = true)
    (block72 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 72 4 = true)
    (block76 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 76 4 = true)
    (block80 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 80 4 = true)
    (block84 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 84 4 = true)
    (block88 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 88 4 = true)
    (block92 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 92 4 = true)
    (block96 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 96 4 = true)
    (block100 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 100 4 = true)
    (block104 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 104 4 = true)
    (block108 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 108 4 = true)
    (block112 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 112 4 = true)
    (block116 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 116 4 = true)
    (block120 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 120 4 = true)
    (block124 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 124 4 = true)
    (block128 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 128 4 = true)
    (block132 : everyFrom (rowOK fifthStage3 (fun m b => bell 7 m b (lookup fifthStage2))) 132 4 = true)
    (hfinal : 92 ≤ bell 8 186 157 (lookup fifthStage3))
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
  exact ⟨verifyStage_of_rows _ _ 136 rfl through136, hfinal⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
