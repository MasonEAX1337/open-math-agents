import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1

/-!
For nine-element sets of maximum 157, a certified rank-window bound forces the
second-largest element to be at least 143. The remaining search splits into
three disjoint ranges for that element.

The rank and envelope bound is adapted from the merged proof of the maximum-158
case, Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H2.R1.H1, and its
shared search infrastructure from PR #75236.
-/

-- Credit: @MasonEAX1337

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

private def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

private def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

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

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
private def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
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

private def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


private def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

private def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


private def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))


-- The cached bounds use the checked-stage method of the merged maximum-158
-- proof. Unlisted entries have the unconditional lower bound zero.
private theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

private theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem fourth_stage_1_verified : verifyStage fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m)) = true := by
  have part0 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 0 6 = true := by decide +kernel
  have through6 := every_append 6 (every_zero (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m)))) part0 (by decide)
  have part6 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 6 6 = true := by decide +kernel
  have through12 := every_append 12 through6 part6 (by decide)
  have part12 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 12 6 = true := by decide +kernel
  have through18 := every_append 18 through12 part12 (by decide)
  have part18 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 18 6 = true := by decide +kernel
  have through24 := every_append 24 through18 part18 (by decide)
  have part24 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 24 6 = true := by decide +kernel
  have through30 := every_append 30 through24 part24 (by decide)
  have part30 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 30 6 = true := by decide +kernel
  have through36 := every_append 36 through30 part30 (by decide)
  have part36 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 36 6 = true := by decide +kernel
  have through42 := every_append 42 through36 part36 (by decide)
  have part42 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 42 6 = true := by decide +kernel
  have through48 := every_append 48 through42 part42 (by decide)
  have part48 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 48 6 = true := by decide +kernel
  have through54 := every_append 54 through48 part48 (by decide)
  have part54 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 54 6 = true := by decide +kernel
  have through60 := every_append 60 through54 part54 (by decide)
  have part60 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 60 6 = true := by decide +kernel
  have through66 := every_append 66 through60 part60 (by decide)
  have part66 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 66 6 = true := by decide +kernel
  have through72 := every_append 72 through66 part66 (by decide)
  have part72 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 72 6 = true := by decide +kernel
  have through78 := every_append 78 through72 part72 (by decide)
  have part78 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 78 6 = true := by decide +kernel
  have through84 := every_append 84 through78 part78 (by decide)
  have part84 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 84 6 = true := by decide +kernel
  have through90 := every_append 90 through84 part84 (by decide)
  have part90 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 90 6 = true := by decide +kernel
  have through96 := every_append 96 through90 part90 (by decide)
  have part96 : everyFrom (rowOK fourthStage1 (fun m b => bell 6 m b (fun m _ => expand 6 m-m))) 96 1 = true := by decide +kernel
  have through97 := every_append 97 through96 part96 (by decide)
  exact verifyStage_of_rows _ _ 97 rfl through97

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem fourth_stage_2_verified : verifyStage fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1)) = true := by
  have part0 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 0 4 = true := by decide +kernel
  have through4 := every_append 4 (every_zero (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1)))) part0 (by decide)
  have part4 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 4 4 = true := by decide +kernel
  have through8 := every_append 8 through4 part4 (by decide)
  have part8 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 8 4 = true := by decide +kernel
  have through12 := every_append 12 through8 part8 (by decide)
  have part12 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 12 4 = true := by decide +kernel
  have through16 := every_append 16 through12 part12 (by decide)
  have part16 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 16 4 = true := by decide +kernel
  have through20 := every_append 20 through16 part16 (by decide)
  have part20 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 20 4 = true := by decide +kernel
  have through24 := every_append 24 through20 part20 (by decide)
  have part24 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 24 4 = true := by decide +kernel
  have through28 := every_append 28 through24 part24 (by decide)
  have part28 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 28 4 = true := by decide +kernel
  have through32 := every_append 32 through28 part28 (by decide)
  have part32 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 32 4 = true := by decide +kernel
  have through36 := every_append 36 through32 part32 (by decide)
  have part36 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 36 4 = true := by decide +kernel
  have through40 := every_append 40 through36 part36 (by decide)
  have part40 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 40 4 = true := by decide +kernel
  have through44 := every_append 44 through40 part40 (by decide)
  have part44 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 44 4 = true := by decide +kernel
  have through48 := every_append 48 through44 part44 (by decide)
  have part48 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 48 4 = true := by decide +kernel
  have through52 := every_append 52 through48 part48 (by decide)
  have part52 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 52 4 = true := by decide +kernel
  have through56 := every_append 56 through52 part52 (by decide)
  have part56 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 56 4 = true := by decide +kernel
  have through60 := every_append 60 through56 part56 (by decide)
  have part60 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 60 4 = true := by decide +kernel
  have through64 := every_append 64 through60 part60 (by decide)
  have part64 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 64 4 = true := by decide +kernel
  have through68 := every_append 68 through64 part64 (by decide)
  have part68 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 68 4 = true := by decide +kernel
  have through72 := every_append 72 through68 part68 (by decide)
  have part72 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 72 4 = true := by decide +kernel
  have through76 := every_append 76 through72 part72 (by decide)
  have part76 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 76 4 = true := by decide +kernel
  have through80 := every_append 80 through76 part76 (by decide)
  have part80 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 80 4 = true := by decide +kernel
  have through84 := every_append 84 through80 part80 (by decide)
  have part84 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 84 4 = true := by decide +kernel
  have through88 := every_append 88 through84 part84 (by decide)
  have part88 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 88 4 = true := by decide +kernel
  have through92 := every_append 92 through88 part88 (by decide)
  have part92 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 92 4 = true := by decide +kernel
  have through96 := every_append 96 through92 part92 (by decide)
  have part96 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 96 4 = true := by decide +kernel
  have through100 := every_append 100 through96 part96 (by decide)
  have part100 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 100 4 = true := by decide +kernel
  have through104 := every_append 104 through100 part100 (by decide)
  have part104 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 104 4 = true := by decide +kernel
  have through108 := every_append 108 through104 part104 (by decide)
  have part108 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 108 4 = true := by decide +kernel
  have through112 := every_append 112 through108 part108 (by decide)
  have part112 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 112 4 = true := by decide +kernel
  have through116 := every_append 116 through112 part112 (by decide)
  have part116 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 116 4 = true := by decide +kernel
  have through120 := every_append 120 through116 part116 (by decide)
  have part120 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 120 4 = true := by decide +kernel
  have through124 := every_append 124 through120 part120 (by decide)
  have part124 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 124 4 = true := by decide +kernel
  have through128 := every_append 128 through124 part124 (by decide)
  have part128 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 128 4 = true := by decide +kernel
  have through132 := every_append 132 through128 part128 (by decide)
  have part132 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 132 4 = true := by decide +kernel
  have through136 := every_append 136 through132 part132 (by decide)
  have part136 : everyFrom (rowOK fourthStage2 (fun m b => bell 7 m b (lookup fourthStage1))) 136 4 = true := by decide +kernel
  have through140 := every_append 140 through136 part136 (by decide)
  exact verifyStage_of_rows _ _ 140 rfl through140

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
/-- At rank 193 the envelope for six free elements is at least 113. -/
theorem envelope_fourth_bound : 113 ≤ envelope 6 3 193 157 := by
  have hfirst (m b : ℕ) : lookup fourthStage1 m b ≤ envelope 6 1 m b :=
    lookup_le fourth_stage_1_verified m b
  have hsecond (m b : ℕ) : lookup fourthStage2 m b ≤ envelope 6 2 m b :=
    (lookup_le fourth_stage_2_verified m b).trans (bell_mono 7 m b hfirst)
  have hfinal : 113 ≤ bell 8 193 157 (lookup fourthStage2) := by decide +kernel
  exact hfinal.trans (bell_mono 8 193 157 hsecond)

private theorem second_largest_of_bell {N lo8 cut8 : ℕ} (hcut8 : cut8 ≤ 512)
    (hbell8 : lo8 ≤ bell 8 cut8 N (fun i _ => expand 8 i - i))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hcard : A.card = 9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ b, lo8 ≤ b ∧ b < N ∧ b ∈ A ∧ ∀ y ∈ A.erase N, y ≤ b := by
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := A.erase N
  have hc8 : U.card = 8 := by rw [card_erase_of_mem hN, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := exists_rank hsd (m := cut8) (by rw [hcard]; exact hcut8)
  let w := U.max' hne
  have hwm : w ∈ U := max'_mem U hne
  have hwA : w ∈ A := mem_of_mem_erase hwm
  have hw_lt : w < N := lt_of_le_of_ne (mem_Icc.mp (hA hwA)).2 (mem_erase.mp hwm).1
  have hP : ({N} : Finset ℕ) ∪ U = A := by rw [singleton_union, insert_erase hN]
  have hdis : Disjoint ({N} : Finset ℕ) U := disjoint_singleton_left.mpr (notMem_erase N A)
  have hh := envelope_sound {N} U hdis 8 w N hc8 le_rfl
    (fun x hx => le_max' U x hx) (le_of_lt hw_lt)
    (fun x hx => by rw [mem_singleton.mp hx]) (by rw [hP, hcard]) t N
    (by rw [hP]; exact window hsd t N)
  rw [hP, card_singleton, ht] at hh
  have hwinW := window hsd t w
  rw [ht] at hwinW
  have hlo : lo8 ≤ w := by
    have heq : envelope 8 1 cut8 N = bell 8 cut8 N (fun i _ => expand 8 i - i) := rfl
    rw [heq] at hh
    omega
  exact ⟨w, hlo, hw_lt, hwA, fun y hy => le_max' U y hy⟩

/-- Candidates with second-largest element in [143, 145]. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (b : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    143 ≤ b → b ≤ 145 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id →
    2 ≤ (A.filter (96 ≤ ·)).card → ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with second-largest element in [146, 148]. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (b : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    146 ≤ b → b ≤ 148 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id →
    2 ≤ (A.filter (96 ≤ ·)).card → ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with second-largest element in [149, 152]. -/
def H3 : Prop :=
  ∀ (A : Finset ℕ) (b : ℕ), A ⊆ Icc 1 157 → 157 ∈ A → b ∈ A.erase 157 →
    149 ≤ b → b ≤ 152 → (∀ y ∈ A.erase 157, y ≤ b) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id →
    2 ≤ (A.filter (96 ≤ ·)).card → ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id


set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 A hA hmax hrest hcard hsq hsum htwo
  by_contra hno
  obtain ⟨b, h143, hb157, hbA, htop⟩ :=
    second_largest_of_bell (N := 157) (lo8 := 143) (cut8 := 192)
      (by decide) (by decide +kernel) A hA hmax hcard hno
  have hb : b ∈ A.erase 157 := mem_erase.mpr ⟨by omega, hbA⟩
  have h152 : b ≤ 152 := hrest b hb
  rcases le_or_gt b 145 with h145 | hgt145
  · exact hno (h1 A b hA hmax hb h143 h145 htop hcard hsq hsum htwo)
  · rcases le_or_gt b 148 with h148 | hgt148
    · exact hno (h2 A b hA hmax hb (by omega) h148 htop hcard hsq hsum htwo)
    · exact hno (h3 A b hA hmax hb (by omega) h152 htop hcard hsq hsum htwo)

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H1_R1
