import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H1_R1
/- The rank envelope and signed-difference bit search build on the merged
second-151 proof by bdolan02, crediting alanglinais7, VashaTS and Lexovian.
We specialize the outermost rank width to the actual second entry and certify
the resulting 64 rank lower bounds. The scalar checks cover every admissible
remaining prefix. The extremal result for nine elements is due to earlier
work; see Borwein and Mossinghoff, Newman polynomials with prescribed
vanishing and integer sets with distinct subset sums, Table 5. -/
namespace OMA.SumDistinct9

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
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

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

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

def row : ℕ → ℕ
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

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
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
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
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

def rowCheck (n : ℕ) : Bool :=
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


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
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

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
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


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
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


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ certified st r (9-r) (cut r) N)
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr8 : r ≤ 8 := h8
  have hm : cut r ≤ 512 := hcut r hr hr8
  obtain ⟨t,ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 9-r := by rw [card_sdiff_of_subset hB,hc]
  let w := B.max' hne
  have hwM := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left r w N rfl h8
    (fun x hx => le_max' B x hx) hwM
    (fun _ hx => (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU,hc]) t N
    (by rw [hU]; exact window h _ _)
  rw [hU,hp,ht] at hh
  have hwidth := window h t w
  rw [ht] at hwidth
  have hb := (hcert r hr hr8).trans (certified_le st _ _ _ _ (by omega) (hv r hr hr8))
  change bound r ≤ w
  omega


/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8

theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem st_start {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) (hN : N ∈ A) :
    St A 8 N (fcommon F0 (Nat.pow 2 N)) := by
  refine ⟨A.erase N,{N},?_,erase_subset _ _,singleton_subset_iff.mpr hN,?_,?_,?_⟩
  · rw [card_erase_of_mem hN,c.2.1]
  · simp
  · exact free_insert free_empty (notMem_empty _)
  · intro x hx
    exact lt_of_le_of_ne (mem_Icc.mp (c.1.1 (mem_of_mem_erase hx))).2 (mem_erase.mp hx).1

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
theorem k7_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7 l1 l2 l3 l4 l5 l6 l7) :=
  level_mono (k6_mono l1 l2 l3 l4 l5 l6) l7

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)
theorem k6_complete : Complete A 6 (k6 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5_complete c) (k5_mono _ _ _ _ _)
theorem k7_complete : Complete A 7 (k7 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))
    (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6_complete c) (k6_mono _ _ _ _ _ _)

end

end OMA.SumDistinct9
namespace OMA.SumDistinct9.TwoWidths
open Finset

/-- The last set element may exceed the width used for every other element by `slack`. -/
def lastStep (n m width slack : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let left := expand n i - i
    let right := max (i - j - slack) (expand n j - j)
    if left + right ≤ width then
      minFrom (fun d => f i d + f j (width - d)) left (width - right + 1 - left)
    else 512) (m - 2 ^ n) (m / 2 + 1 - (m - 2 ^ n))

private theorem distinctSubset {A B : Finset ℕ} {N : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hB : B ⊆ A) : Erdos1.IsSumDistinctSet B N := by
  refine ⟨hB.trans h.1, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ eq
  apply Subtype.ext
  change S = T
  exact congrArg (fun y : ↥A.powerset => y.val) (@h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hB)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hB)⟩ eq)

/-- Refined outermost layer. The eight elements of U lie below `width`. The ordinary
rank envelope can therefore be used on U at this width, even if `top` is larger. -/
theorem finalLayer (U B : Finset ℕ) {top width slack r w : ℕ}
    (htop : width + slack = top) (ht : top ∉ U) (hsize : U.card = 8)
    (hU : ∀ x ∈ U, x ≤ width) (hB : B ⊆ U) (hcard : B.card = r)
    (hw : ∀ x ∈ B, x ≤ w) (hwidth : w ≤ width)
    (h : Erdos1.IsSumDistinctSet (insert top U) top)
    (f : ℕ → ℕ → ℕ) (hf : ∀ m b, f m b ≤ envelope r (8 - r) m b) (t : ℤ) :
    lastStep 8 (rank (insert top U) t) width slack f + rank (insert top U) t ≤
      rank (insert top U) (t + w) := by
  have hr : r ≤ 8 := by have := card_le_card hB; omega
  let P := U \ B
  have hPB : P ∪ B = U := sdiff_union_of_subset hB
  have hp : P.card = 8 - r := by rw [card_sdiff_of_subset hB, hcard, hsize]
  have inner (s : ℤ) (d : ℕ) (hwin : rank U (s + width) ≤ rank U s + d) :
      f (rank U s) d + rank U s ≤ rank U (s + w) := by
    have actual := envelope_sound P B disjoint_sdiff_self_left r w width hcard hr hw hwidth
      (fun x hx => hU x (mem_sdiff.mp hx).1) (by rw [hPB,hsize]; decide) s d (by rwa [hPB])
    rw [hPB, hp] at actual
    exact (Nat.add_le_add_right (hf _ _) _).trans actual
  let i := rank U t
  let j := rank U (t - top)
  let d := rank U (t + width) - i
  have hji : j ≤ i := rank_mono U (by omega)
  have hilim := rank_le U t
  rw [hsize] at hilim
  have htopInt : (top : ℤ) = (width : ℤ) + slack := by exact_mod_cast htop.symm
  have shift (x : ℕ) : t - top + x = t + x - top := by ring
  have growth0 := growth U width hU (by omega) t
  have growth1 := growth U width hU (by omega) (t - top)
  rw [hsize] at growth0 growth1
  rw [shift] at growth1
  have mono0 : i ≤ rank U (t + width) := rank_mono U (by omega)
  have mono1 : j ≤ rank U (t + width - top) := rank_mono U (by omega)
  have hu := distinctSubset h (subset_insert top U)
  have shiftWindow := window hu (t + width - top) slack
  have timeEq : t + width - top + slack = t := by omega
  rw [timeEq] at shiftWindow
  change i ≤ rank U (t + width - top) + slack at shiftWindow
  have total := window h t width
  simp only [rank_insert ht] at total ⊢
  change rank U (t + width) + rank U (t + width - top) ≤ i + j + width at total
  change expand 8 i ≤ rank U (t + width) at growth0
  change expand 8 j ≤ rank U (t + width - top) at growth1
  let left := expand 8 i - i
  let right := max (i - j - slack) (expand 8 j - j)
  have leftFits : left ≤ d := by dsimp [left,d]; omega
  have rightFits : d + right ≤ width := by dsimp [right,d]; omega
  have first := inner t d (by change rank U (t + width) ≤ i + d; dsimp [d]; omega)
  have second := inner (t - top) (width - d) (by
    rw [shift]; change rank U (t + width - top) ≤ j + (width - d); dsimp [d]; omega)
  rw [shift] at second
  change lastStep 8 (i+j) width slack f + (i+j) ≤ rank U (t + w) + rank U (t + w - top)
  unfold lastStep
  refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
  dsimp only
  rw [Nat.add_sub_cancel]
  change (if left + right ≤ width then minFrom _ left (width-right+1-left) else 512) + (i+j) ≤ _
  rw [if_pos (by omega)]
  refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d leftFits (by omega)) _) ?_
  change f i d + i ≤ rank U (t + w) at first
  change f j (width - d) + j ≤ rank U (t + w - top) at second
  omega

/-- Transfer the corrected final rank step to any nonempty residual subset. -/
theorem boundOnSubset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {top width slack : ℕ}
    (htop : width + slack = top) (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hbound : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ top)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcells : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ lastStep 8 (cut r) width slack (certified st r (8-r)))
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A top) (hmem : top ∈ A) (hsize : A.card = 9)
    (hothers : ∀ x ∈ A.erase top, x ≤ width) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  by_cases contains : top ∈ B
  · exact (hbound r hr h8).trans (le_max' B top contains)
  let U := A.erase top
  have hU : insert top U = A := insert_erase hmem
  have hsmall : U.card = 8 := by rw [card_erase_of_mem hmem,hsize]
  have hBU : B ⊆ U := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => contains (e ▸ hx),hB hx⟩
  let w := B.max' hne
  obtain ⟨t, ht⟩ := exists_rank h (m := cut r) (by rw [hsize]; exact hcut r hr h8)
  have eff := finalLayer U B htop (notMem_erase _ _) hsmall hothers hBU rfl
    (fun x hx => le_max' B x hx) (hothers _ (hBU (max'_mem B hne))) (by rwa [hU])
    (certified st r (8-r)) (fun m b => certified_le st r (8-r) m b (by omega) (hv r hr h8)) t
  rw [hU, ht] at eff
  have hwindow := window h t w
  rw [ht] at hwindow
  have numeric := hcells r hr h8
  change bound r ≤ w
  dsimp only [w] at hwindow ⊢
  omega

end OMA.SumDistinct9.TwoWidths
namespace OMA.SumDistinct9.TwoWidths

/-- Sparse rank witnesses for all eight possible second entries. -/
def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,4,129,0x4040404040404040424040000000000000000000000000000000101010101010101010101010101010f02)
  | 1,2 => (1,8,129,0x40404040414040000000000000000000000000000000000000000000000000001010101010503000000000000000000000000000100818000000000004040404040404040424100000000000000000000000000000000101010101010101010101010101010f03)
  | 1,3 => (1,16,129,0x404040c040000000000000000000000000000000000000000000000000001010101010503000000000000000000000000000000000000000000000000000040404040c14100000000000000000000000000004020a000000000000000000010101010105060000000000000000000000000000000000000000000000000000404040404141c0000000000000000000000000004020e000000000000000101010101010307060000000000000000000000000001008380000000000040404040404040404241c0000000000000000000000000000000101010101010101010101010101010f04)
  | 1,4 => (1,32,129,0x404040000000000000000000000000000000000000000000000000000000001010203000000000000000000000000000000000000000000000000000000000040408140000000000000000000000000008020a00000000000000000000000101030306000000000000000000000000000100838000000000000000000000000040408200000000000000000000000000000000000000000000000000000000001010209000000000000000000000000000000000000000000000000000000404040c1028000000000000000000000000000402160000000000000000010101010101060b0000000000000000000000000203010500000000000000000000404040c14142c000000000000000000000000040804180000000000000000000101010103050c00000000000000000000000000010086800000000000000000004040404041434000000000000000000000000000000000000000000000000000100010101050d000000000000000000000000000100868000000000000000000040404040c1430000000000000000000000404040808140000000000000001010101010103070b000000000000000000000000000100858000000000004040404040404040424280000000000000000000000000000000100000000000101010101010101010f05)
  | 1,5 => (1,60,81,0x404140000000000000000000000000000000001050206000000000000000200838000000000000040c0820000000000000000402120000000000000001010a0000000000000000000000000000000000004042c000000000000000000000000000000000101020d000000000000000200868000000000000040c08380000000000000004021e0000000000010101030f000000000000000000000000000000000041408400000000000080c14061e0000000001030509041000000000000102040188800000000040404141048000000000000080c0424000000000001030503130000000000000102010a0000000000404040c10500000000000000004022a000000000000010102150000000000000000000000000000000000004045400000000000000000000000000000000010302160000000000000001008b800000000000404040c5c000000000000080c042c000000000001030503170000000000010102018b800040404040c0c0c1c5800000404040810140c29000101010103070909150000000000000203010b000000004040c141c1458000000000004080c062e000000000101030504170000000001010102020b0000000040404040c145c0000000000000004022e00000000010101010416000000000000000000000000000000000040408540000000000000004022a00000000000101030314000000000101010202094040404040c0c0c14243c000000000404040808200000010101010103061000000000000000010087c000004040404040424340000000000000000000000000001010101010506)
  | 1,6 => (5,101,105,0x3008b0000000000000000c14243c1054000000000000000408141c082c000000000000000001090d03170000000000000000000305010c000000000000000000414240c640000000000000000080c1406320000000000000001030509041a0000000000000000010204018d800000000000000000004140870000000000000000000080c04380000000000000000000105021d0000000000000000000001008f0000000000000000000040c08780000000000000000000004023e0000000000000000000001011f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c08900000000000000000080a0a064600000000000000010304050424000000000000000001010281928000000000000040404141c14940000000000000000000808044c0000000000000001030305042600000000000001010202020292800000000000004040c0c0c14980000000000000004040408084c000000000001010103090d0625000000000000030507080a0291800000000000410142c3c4c1890000000000000060a1216200a4a000000000000030309090e052600000000000101040486080313000000000000004141c2c3c149c00000000000000080c10180850000000000001030507090d0628000000000000010102030502948000000000000040c0c0c1c14a4000000000000000408101408500000000000000000030709032900000000000000000002030115000000000000000000c141c0ca8000000000000000004080c06560000000000000000010305032b000000000000000101010202150000000000000000000040c08ac000000000000000000000402560000000000000000000001012a000000000000000000000000000000000000000000000000404a4000000000000000000000000000000000000000000000003012a000000000000000000000100958000000000000000000000404ac000000000000000000080804540000000000000000010303032b0000000000000000010101019580000000000000004040c0c10a80000000000000404080a0a0a50000000000000010101050505290000000000000000020282819480000000000040c0c14141418a000000004040808080a0a0a104d0103030305050505080d0f0c2300010101020202028406070512004040404040c0c0c14242c2c9400000000040404080c14180e4a00000000010101010307090726000000000000000000020301130000000000004040c141c2418940000000000000002080810084c0000000000000000010507032600000000000000000101020192800000000000000040c0c14108c00000000000000000404080648000000000000000000010302240000000000000000000001009180000000000000004040404108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040238000000000000000103030504190000000101010102020202840a8000000000004040c0c0c1418580000000000000004040408082c00000000000101010101030615)
  | 1,7 => (31,159,115,0x1c22047800000000000000000003844440cf400000000000000000608088a821f00000000000000007090d1315053f00000000000000810141c282a0c7e000000000000000141c2c4454150000000000000000000102060802208000000000000000003050d110441000000000000000000004141c06840000000000000000004243444110800000000000000030507080a02a080000000000000000010b0f1304420000000000000000000001620048600000000000000000002424380d1000000000000000000404858582220000000000000000005070909044500000000000000000000c1012068c00000000000000000141c2024111800000000000000000000000400a3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028281258000000000000000000050505034c000000000000000000a0a0a0a089a00000000000000c0c14141414193400000000000001010282828283270000000000000010505050505064e0000000000008080a0a0a0a0a0e9a000000000040c0c1414141414213800000000010101010202828284270000000000101030505050505084d000000000080a0a0a0a0a0a0a109600000000000141414141414141d3000000000020202828282828284260000000000505050505050505084b0000008080a0a0a0a0a1c1c221492014141414142c2c44444454543118020202028282828285858a8a862380003030304050505050515150b4800000000008080a0a0a0a0a1c10920000000000014141414142c2c1d2400000000000002020282828283250000000000000040404040505064b0000000000000000808080a0a0a960000000000000000010101414113000000000000000020202020282a60000000000000000004040b0b044b0000000000000000000000a0a04980000000000000000000000014053400000000000000000000028281268000000000000000000000505024e000000000000000000000000000000000000000000000000001024093400000000000000000000000400a70000000000000000000000404024e0000000000000000008080814089a000000000000000000414343c112c00000000000000000004060701a6000000000000000000001090b034d00000000000000000000c1418069a0000000000000000000001c24093800000000000000000000020301270000000000000000001050709044d0000000000000000000040810069c000000000000000000004041c0d3800000000000000000000000100a78000000000000000000000103024b00000000000000000000000040298000000000000000000000040c0930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020201a200000000000000404050505050641000000000000000000808080a08840000000000000000404041414150800000000000000000002028281a08000000000000040505050505063f0000000000a0a0a0a0a0a0a0a1079414141414141414141414141034e0000002828282828282828202051c80000050505050505050404040a3a000000008080a0a0a080808081276000000000040c0c141010101020f4000000000000010101010202031f80000000000000000000101030341)
  | 2,1 => (1,8,58,0x10101010401808080808081808020202020205030000000000c040d0101010101060480808080808181202020202020603)
  | 2,2 => (1,16,66,0x10101030100000000008080808000000000202020300000000000000000000000010104030400000000808080c1400000000020302060000000000c100818000101010104050780808080808101c1e0202020202050706000000000000c041c0101010101010607008080808080818180202020202020604)
  | 2,3 => (1,32,90,0x101010000000000000000008040800000000000000000201030000000000000000000000000000000000000000101050000000000000000814081400000000000000020302060000000000000000010041c00000000000001010403080000000000008080818102000000000000002030603090000000000000000c100828000000000000010406030a0000000000000000810082c000000000000020202030b00000000000000018240828000000000000010407030b00000000000040808141030000000000000030303030c00000000000000408100c34000000000000010305030d00000000000040814181030000000000001020306040d00000000000000c0c180c34000001010101040406070c808080808081010101c2828000002000202020205070b000000000000000000c042c000000010101010101060a000000008080808080818200000000102020202020605)
  | 2,4 => (1,57,97,0x1808380000000000000000041408200000000000000000040a041200000000000000000203020a000000000000000002040105000000000000000001020082c0000000000000000020a041800000000000000000006010d000000000000000002040106800000000000000000418083800000000000000000006021e00000000000000000102020f00000000000000000000000000000000000000000041c0840000000000000000a161c061e0000000000000003090c031000000000000000008284018880000000000000000101c084800000000000000040a0c062400000000000000000207021300000000000000000002808a00000000000000000081808500000000000000000000c022a00000000000000000509021500000000000002038406020a0000000000000101420301054000000000204040a0a120c2c0000000000030303070c051600000000000000820385020b80000000000040c101820145c0000000002040a0c0e180c2c00000000000103040507051700000000000081018283828b80000000004080c1418181858000000020808080e1a200e2800000000010202050b0e061500000000000000000304810b0000000000000000c1c280c5800000000000000040a0e062e00000000000002020306041700000000000000808202020b00000000000000000080c085c00000000000000000004022e00000000000000000306021600000000000081820384028a00000000000000c081420105400000000000004080a10082a00000000000202050508051400000000018181830303830940404040c1010181818242c3c0400000004040608080e14200000000000010202020505100000000000000000000180878000000000000000004040834000000000000000002040414000000000001020202020506)
  | 2,5 => (8,88,75,0x121c043c0000000000820300c7c00000001838505820f8000004080b1014051e00000080e1020280a3e0000004101434441480000000000385878190800000000080d140321000000000000a220444000000000000834088c000000000001868111800000000000007012400000000000001a0248000000000003444088c000000000003868112000000000000308022500000000000001a024a00000000000000000000000000000000480930000000000000080125000000000000004024c00000000000001c0498000000000006890112800000c0f151b1e05230000000181e3238084800000000030485c0c940000000000078a8113000000000090f150326000000000001622044e00000000000143408a00000000000000200940000000000000000000000000000000000000000000000000142808a000000000000003809480000000000000000000000000000000000000000000000000000000000000000000000000000000000000050b022a0000000000002100456000000000000c2808ac00000000030608019500003080c0f10140628000000c141a20280a5200000102430344414a80001030485070a0315000000306080c10052b00000060e12141c0a56014141c202c3c501ca9010183030305078415800000404080b0d052b000000e0e14141c0a5401c1c1c2c2c383c1ca0000003038505858294800010707070a0b0629000000e0e0e14160a500001c1c1c282c30189b83850505880b0c84118070707090b141707240040c0c0c0e18240e4a00000001c1c3c4c10940000000002858701930000000000006070226000000000080e1a064a000000000001c1c0898000000000000038093000000000000007012500000000204060a08460000000000000100490000000000000000000000000000000000000000000000000000e02420000000001824280c7800000000008384018f800000000000509021f0000000040c0e14083c0080010101c1c1c1c7000008081028282830e000000000000302021e)
  | 2,6 => (46,133,68,0x191e0248000000000151a0249000000011171b03490000e13161a1b0548e13181b1f2428074671417171c24280747d11141419212507480000b12171d2205490000b101520280549000040e12191e054a000000a0e151a044b000070b12171f054b0000000080c11034c0000000090e15034c000060b121722054b00004080f141c054c0000000000009014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028014900025282e33370546000002528323504470000000252a300348000000000252c0249000000022282c03490000000000028014a0000000000022014b0000000000000000000000000000000000000000000000000000000000000022014b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190149000060e131a1e0546000000b10171c044700000080d14190448000080d11161a0548000000408161a044900004080d11150549004091112161e0648001060d0e121706490000a0b0f121705490010a0e0e1115064800000060b0b0e044a000000003070a034c0000000000007014e)
  | 3,1 => (1,16,90,0x1010201000000000000000040808080000000000000001030203000000000000000040c08100000000000000404040304000000000040c101014141400000000010103030505060000000000000001018081800000000000101010504070000000000008080818101c0000000103030306060606000000000000c0c0c0c101c000000000003040404040700000041010101010101c1a0202030303030303030a04)
  | 3,2 => (1,32,90,0x10101000000000000000000804080000000000000000020103000000000000000000c0410000000000000000204020500000000000040c1014101400000000000001030603060000000000000000018041c000000000000000105020800000000000000808200c2000000000000001030703090000000000000000c100828000000000000010509030a00000000000000410180c2c000000000000010309030b00000000000101828281028000000000002070707040b00000000000001018200c30000000000204060809050c000000000000c0c1c241034000000000204040709050d000040c1010101020282030000001010303030509070d00000000000001010200c34000000010101050509060c00000080808181824241c28000000000303030606050b000000000000c0c0c0c102c000000000003040404040a00000041010101010101c220202030303030303030a05)
  | 3,3 => (1,59,82,0x80418000000000000030602060000000000000001c041c000000000000010702080000000000000041808240000000000000103020a0000000000000102808280000000000000309020b0000000000000001804300000000000000003010d0000000000000002004340000000000000005010e00000000000000008043c0000000000000006010f0000000000000000c0440000000000000080e0210000000000182c383c103c0000000000060b0c0310000000000000c28340c44000000000004070d03120000000041820303c1448000001040608090f06130000000080c1c24341450000002040407090f061400000040c101010281854000000000103090d04150000000001828304810500000000105070b110515000000000041818301058000000000103090f041600000000004102030105c000000000104070904170000000000c18384810580000000001070b0e0417000000000101c2830105c0000000104070c12051600000181c283c4c4c1850000000040a0c10100515000000004101c3434145800000000040a0a0a041600000000004181c2c105c000000010408090c05170000000182028303414580000000307070b0d05170000008101c1c2c34185c0003030608080b0d071680c1c1c20202030382450020204070707090d0815408101010101820302454000000030307070b05140000004081020203018480101050509090c0c080f000000008181820241440000000000003060603100000000000c0c0c0c103c0000000003040404040d00000001010101010142a00010303030303010907)
  | 3,4 => (9,99,97,0x24022c00000000000000000c13021700000000000000050689818c00000000000000c1c304810640000000000020e181e2c0a3200000000000006090f16041a0000000000000184868a020d8000000000000001824400c700000000000000208162c083800000000000000020a11031d00000000000000000308010f0000000000000001c344c0c78000000000000000a1620063e00000000000001080d0f041f00000000000005070b0e020f00000000000001824546c107c000000000000000c202c06400000000000000001071303210000000000000001088c019080000000000000000105008880000000000000000001e02460000000000000000000f0123000000000000000000030092000000000000000000010049000000000000000001c260446000000000000000000130124000000000000000000000000000000000000000000014049400000000000000000000000000000000000000000000000000000000000000000209811280000000000000000001404980000000000000000001e024c00000000000000021b2103250000000000060c8f10910291800000000000c4864787c1490000000000000141a3238084a000000000000050c131904260000000000020385898b029300000000000000c203850109c000000000000000c182a0650000000000000030d131904280000000000000104898b82148000000000000203c486410a40000000006141c2a32380c500000000000070c14161c052900000000000286080b0d029500000000010243c50587018a80000000002101c20222e0c560000000008090d101418062b000003840586888a0b0e041500004081c2830303c445c24ac02080c0c12161818182414560000020406090b0f1319082a0000028406070a0c0d1004140000000002434484c647c18a400000000060c1a2428340c540000000002070d0f151d062a0000000000000506090c02158000000000000202c344c10ac0000000000000c1c2834085400000000000003060d13042b0000000000000004080a0195800000000000000183c440ca800000000000c1a24242c0a5000000000000000061213032900000000000003080909821480000000000183440485414a000000000000e2024303c0a4c000000001212161b1f1f0623000000000006890b0d8e0292000000000003440485864149400000000000020242c2c084a000000000000000d12130326000000000000000008080113000000000000000202c340c9400000000000000000e1a044c0000000000000000030f02260000000000000000830681928000000000004302c4044148c00000000000000121a220648000000000000000b0f1103240000000000010585878882918000000081c2830303c441c86080c0c0e141818182024163c0000060406090b000b11081f00000001830000010408038f80000000000001c242c3c107800000000000400080c140a3c000000000000000000010120)
  | 3,5 => (50,149,68,0x282b3203410000022252b3204420001b1f2529300543013161a22252c0644011151d202732064400000151b262d0445000000010162a0346000000b11142c04460000000000f28024700000000011260247000000b112732044600000000d112d034700000000b11130348000000b0e12230448000000000000f014900000000000000000000000000262c024800000001b212703490000010181e240449000001b21272904480141a282e363c0646013192325353b0647000141e24303605480000f15212731054900a101c222c3806490000000001333024a000000000000c014b0000000000009014b0000000000006014c000000000151b024c0000000001a2f024b000000000001a014c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4002490191f383d3b4106460001c31383d3e0547000090f1e383a054800000040a1e38044900001070d1d2305490000000000032014a000000000002f014b000000000002c014b0000000000005014c000000000000c014c0000000071117034b0000000020814034c0000000000313024d0000000020a10034d000000000000f014e000000000000000000000000000011014d000000000000c014e000000000000000000000000000029014d0000015262a2d044b000000025272d034c00000000b272b034d000000611272d044d0000000001227024e0000000001029024e000000c24272d044d00000000e2228034e000000b121d23044e00611181b2327064dc13161e222527074c0080f13191d20064e000060d131618055000000060d1012045200000000009290249004101a202c3206460000b151b2b2d054700006141a2228054800107171d27290648000060e14222805490000013191f21044900000181e242c04480000000151b2103490000010161c220449)
  | 4,1 => (1,32,178,0x10101000000000000000000000000000000000000004080808000000000000000000000000000000000000010302030000000000000000000000000000000000000080c081000000000000000000000000000000000000001040205000000000000000000000000000000000001414140c14000000000000000000000000000000000001060603060000000000000000000000000000000000018181c0c1c00000000000000000000000000000000040707070408000000000000000000000000000001418181c2020182000000000000000000000000000010406060608090709000000000000000000000000000041010141c1c241c28000000000000000000000000000205050508080a070a00000000000000000000000000000040814182424182c0000000000000000000000000000000306060a0a050b00000000000000000000000000000101c24282828182800000000000000000000000000000006080b0b0b050b00000000000000000000000000000040414242c2c18300000000000000000000000000000000306090a0c050c0000000000000000000000000000000040c14202c1434000000000000000000000000000101010304090c070d000000000000000000000000000040814142830301c300000000000000000000000000000060606060a0a060d0000000000000000000000000081010181818182c20340000000000000000000000020406060707070b0b090c00000000000000000001018141c1c1c1c1c2828282c2800000000000000000005050406050606060606060b0b00000000000000000181c101000000014181c1c1c302c00000000000001040700000005050607070707070e0a00000000814000000040418181818181818181818442300000000000000000002020202040404040404041505)
  | 4,2 => (1,58,114,0x601060000000000000000000000c1c081c000000000000000000020608030800000000000000000000818200c24000000000000000000010509030a00000000000000000041c2428102800000000000000000003070b030b000000000000000000000182c083000000000000000000000060a020d00000000000000000001024340c3400000000000000000000080c020e0000000000000000000001030083c000000000000000000080c0d030f0000000000000000000001828084000000000000000000004080e031000000000000000000243c3c3c103c0000000000000000050b0f1004100000000000000000004243440104400000000000000000005090e031200000000000000000002834480c480000000000000000000409110313000000000000000000014283c0c50000000000000000005090b13041400000000000000000001c2c440c540000000000000000080c0d130415000000000000c2030344450501c50000000000000090c0d0d1212061500000000000002c242c34383818580000000000040a0b0b0e0f140716000000000000c242c342c3c401c5c00000000080b00040d08101408170000000000000001438404c5414580000000000000000000f0f110317000000000000000000030404c0c5c00000000000000000f0f1314041600000000000041840405050501c50000000000000040c0f101010061500000000000000010383c44441458000000000000000b0f1111120516000000000000000000c2c4048105c0000000000000000070c0d110417000000000000000283434404c1458000000000000000000050f12031700000000000000000000834400c5c0000000000000000080a0f1204160000000000004202c2c4048481c500000000000000203090c0f1006150000000000000001428283038145400000000060606060a0a0a0f081400008100c141818182c2c3c3c2c4a0404050707070a0b0b0e0e0e0d0f00000000008081818182828282040000000000000000206060606051000000000000000014181c1c1c143c000000000505060700000506080d004041800000000000010181830280000000000000404040404040607)
  | 4,3 => (8,91,81,0x6c04700000000000002632043a00000000000f1315031e0000000307898a8d828f000000010203c5464147c0000000e1a262a3a0a3e02080e0f151b1d1e081e00000585898b8d8e030f80000000838505c60148000000000082022320842000000000e12191f0421000000000000088d81110000000000000146c088c000000000000323e0446000000000000001b01240000000000000c8e8112000000000006478880c8c000000000000343c0448000000000000191d02250000000000030c8f01928000000000000346408980000000000141e3c064c000000060b1c202105250000000103848a0e0293000000010143c5470149800000214202a38440c4a050b12121d2323230823000007070c8f8f8f8312000000014546c7c801494000000000e323a3e084c0000000305191d1f05260000000000810d8f82138000000000000647408a00000000000063a3e0650000000000000051d0229000000000000828f019480000000000747c940ca0000000000000384604520000000000000a1e022a0000000000030c8f81950000000000000486c08ac00000000001c323a06560000000b0e191d22052a0000000386070b0e029580000041c28506c8418ac000a0c1e2e3a3e4a0e550a15191a1f232626092802088b0b8e8f9192041480038484c647478801ca8141c222632343c401054040a0a0a13171a1c082b02040009898b8c0c0415800282c4c5050788c1ca8000000001a2a343e08560000000006161a1b042b00000004040b8f900295000000000747c808c10a00000000000002c400452000000000000001c01290000000000000d9001140000000007474808410980000203c3c4444440c4600000708181e1e1e0624000000090a0d0d0d029280000004848545858149400000000022a2c2e084c00000000151516180426000000818b0c0c0c83128000000000000183808980000000000041010064c000000000000021602250000000000000b0b81118000000000000000c04900000000000000000000000000000000000000000000000000000088b8110800001014405060601878000000001a22282c083e0000000008101014041f0000018487070809030f000142828283838341c740000040c0c0810120c3e00000000000000020121)
  | 4,4 => (49,136,93,0xe805200000000000000006064049200000000000002c323403490000000001495979d2002a4000000000094a8b0d0e8152400000003e46506470780c920000023242d33383b430748d8f94171a1a9da0a1a2052364747888c4c4e4f50508291c000000034506874787c0c90000000000222836323b05490000000001314181b9e02a4800000000078888c9ce015280000000003840424a680a960000000000000001d23024b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005402960000000000000000021014c000000000000000111a0126000000000000007890c00d2c00000003434344064880c9361c1c1c332d3f4545450a46909090c15121d9d9da08523800000004c94dcf4f4f4192000000000000424e667208920000000001d1d1d233505490000000000c8f8f8f9b02a500000000005454546cb4152c0000000000000002c52049600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c052c000000000000000003e02980000000000000001b20024c00000000000000e129081a580000000686c748cdcf41926a2c343c544c6a72747c148d314161c22233337383c0a47000000a0e0f92151b1a03a4000000006c88a0bcd0e019200000000003c465660640a920000000181d282c2e2a06490000b0b919292931619042400000000005c7c88a0b8152400000000000003c445006940000000000000000020014c)
  | 5,1 => (1,60,193,0x14041400000000000000000000000000000000000000000008020c000000000000000000000000000000000000000205060306000000000000000000000000000000000000010183038203800000000000000000000000000000000000008101c20102000000000000000000000000000000000000002061012081200000000000000000000000000000000000004050909040a00000000000000000000000000000000000303050505028500000000000000000000000000000000000000c18282c102c000000000000000000000000000000000000080c1618081800000000000000000000000000000000000005070a0c040d0000000000000000000000000000000000018384868682868000000000000000000000000000000000000101824301038000000000000000000000000000000000000080a121a081e00000000000000000000000000000000000001090d0e040f0000000000000000000000000000000000000084058702080000000000000000000000000000000000000242c383c1040000000000000000000000000000000000016161e1e1e0a1e000000000000000000000000000000000003080b0f1005100000000000000000000000000000000000008486888882888000000000000000000000000000000000008283440441448000000000000000000000000000000000610181a24240c240000000000000000000000000000000001050b0d1213061300000000000000000000000000000000000206088889828a00000000000000000000000000000000024484848485018500000000000000000000000000000000a1c22242426260e2a00000000000000000000000000060e0f0f111113141409150000000000000000000000848505068707890a0a0a0a060a000000000000000000000041c1c1c2c3c3c404c5454543054000000000000000000000004040a1018182022282a2a162c0000000000000000000000000503090d1112121414160a160000000000000000000000000000000405868909090a838b800000000000000000000000000001820283c4c4c4c58205c00000000000000000000000000080020262628282c2c122c000000000000000000000000000000001212141314140617000000000000000000000000000000028809898a0a8a038b800000000000000000000000000143440504c4c4c505424580000000000000000000000101a1e1a1c2626262828281628000000000000000000000008090d0a0d1012131315150b1500000000000000000000000104810303850487098a89858b0000000000000000000000000000008181c38444c50582058000000000000000000000000000000000c121a1a242a0c2e0000000000000000000000000000000405090a0a13160717000000000000000000000000000000020385060a0b0b038b00000000000000000000000000000000014282c404c4c185c000000000000000000000000000000081216161a1e280e2e0000000000000000000000000000080c0a0a0c1215150816000000000000000000000004868485068689090a0a0a058a00000000000000000000000341c1c242c3434344444442c540000000000000000000004040c0e1418181818181824182a000000000000000000000007090b0d0b0d0d0d0d12120b140000000000000000030405860482860686060688888887090000000000024282810140000000028282830343c3c3c443c000000000010100a02000000000000020214141414142220000000000803020000000000000000000406080b0b0b1210000000008000000000000000000000000585858583058987c000000000000000000000000000000000000281828285c3400000000000000000000000000000000000a0a1010100a14000000000000000000000000000000000505050505040608)
  | 5,2 => (9,95,109,0x22320432000000000000000000e171a031a000000000000000068a8c0d020d80000000000000305054606414700000000000a1a242c2c34380e38000000000050b0f1315171b071d00000000000040609898c0e030f00000000000c1c28405470741c78000000000000018202c343a0a3e00000000000000b18191d1d051f00000000004878d0d0f0f0f038f00000000000c30485868707c1c7c000000000001018262e3e3e0c400000000000004080e131b1d06210000000000000050a0e0e10829080000000000000002064748010880000000000000000c323a3c08460000000000000050d1b1f220523000000000000000040d0f900212000000000000003c5c74788814900000000001424323a3e46460e4600000000008101416181c210724000000000000587888a8b8d83128000000000243434344868781c94000000000000000141a1c3a084c000000000000000000d121b0326000000000000000068f1111021280000000000000002838387c10980000000000000000022343e064c0000000000000001b1f2223042500000000007090f8f91919183918000000000204454686c80841c900000000000018202c3034380c4a00000000000090d0d1316230626000000000000005088a90930293000000000000000034546094109c00000000000000016262e46085000000000000000a12171c270528000000000000000080c0d1282148000000000000030586c848814a40000000001e3038383e50500e500000000000d1518191a2124072900000000000080a0b0b8e10031500000000003848485c6878981ca800000000000001e2c323e4a0a56000000000000012181c2028052b000000000080c0e10129394839500000000003c5c68788090981cac00000000024343a3e3e424e0e5600000121b1e1e1c20242828092a88d0e8d8d8f8f9292941414061448686c6c607074808094949430a40242c002626303a40404040165530000000f11191b212121270c2a0000000000000000c90109102158000000000000000004c749c0cac00000000000000000304c50065400000000000000000001923022b00000000000000000000a93011580000000000000000000209c08a800000000000000000364e4e065000000000000000000001720022900000000000000000050c10819480000000000000004c4c748010a0000000000161a26323a42460e4c0060810161a1a1e212323230b230000005888a8a8d8d8f0f0f049200000000304048606060607c209400000001014202038383840104a0000000000000000d0d111e04260000000000000000003070701930000000000000000003c54840c9400000000000000000002240044c00000000000000000000e0f02260000000000000000000008201128000000000000000002080800c8c0000000000000000000242c04480000000000000000005111103240000000000000000707090d82118000000000101c38506070741c8400206121e26263232383838163c00000060c10101414191919091f000000383858888888a0a0b048f80000c142c2c34444044445c287800000000810181018001e20103c0000000000000000000000a0120)
  | 5,3 => (50,142,102,0x108051800000000000000000383f024700000000000000d0d8e900111c0000000003337373d4345064600000000acccccdce0fd081d1c000000000002f34343a38054800000000b0c0c0c0d4f1041d2000000000000002d2c303404490000000000000000a0b4f80d24000000000000000004445024800000000000000000001080524000000000000000003d42024900000000000000000115140920000000000004242464646054600000000000000f0f90d0c111c0000000000000393b3d3d04480000000000000000d4d4f00d24000000000000032323636044900000000000000000098980928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a4a024b000000000000000000e0ec0930000000000000000000034014d000000000000000000bccc0934000000000000000002e2d024e0000000000000000a0a0ac0d38000000000000000002d31024d00000000000000000000c00538000000000000000002a2a024e00000000000000000000000000000000000000000000037014b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046014900000000000101010d1918151800000000000003d3c4140044700000000000000dcdcecfc112000000000000000036353a034900000000000000c0c0ccd81124000000000000000002424024a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012120092c000000000000000003838024c00000000000000000000c80534000000000000000003131024d000000000000000000acac0938000000000000000282828034e000000000000000000b4cc093400000000000000000002d014e000000000000000000a8a8093800000000000000000292b024d0000000000000000c105180d2c000000000000000003a3e024c0000000000000000b4c8e40d30000000000000036343a43044b00000000b0bcd8f101110c1d2692b3137373b40404044440b460000b8d0e0d8f0f1050504251c000002f2e33393939393b0848000000acb4cc00cccce0e821200000000000000303030340449000000000000000000c4c40924000000000000000003839024800000000000000000000d005240000000000000000031320249)
  | 6,1 => (8,95,109,0x64046400000000000000000002a3204340000000000000000015191b031b000000000000000080a8d0d820e0000000000003c4c6868707018700000000001e26283434383a0e3a000000000001014181b1b1d061e00000000007898a8d8e0e0f038f000000000000005070707474147c000000000003838383a3c3c0c3e0000016161b1d1e1e1e1e1e091e0000009090b0e8e8f0f8f8f848f8000000000005c5c787c8080188000000000000262e303c3e400c420000000000000161a1d212105210000000000000000b8e9091021100000000000000005c6c7888108c0000000000000002e3a42440846000000000000000161c202204240000000000000090b8d91110292000000000000546478808c8c188c0000000000026303e3e48480c480000000000014191e1f232306250000000000a8c8c90101192039280000000000000506c6c7c9014980000000000000000030424a064c00000000000001920212525052500000000000000010101091821300000000000000648484888c1498000000000004242424446480c4a000001c1c202223232323230923000000c0c0d911111921212049200000000000074748c90909418940000000000032323c4044460c4c00000000000001a1b1d212605260000000000000000b0d0f910213800000000000000058686c8410a00000000000000002c3442420850000000000000000161b2022042900000000000000b8d8e1112029480000000000060708c94a0a018a000000000000323a48484c520c5200000000000191e23242929062a0000000000d0f0f12929393839500000000000000688080949c14ac0000000000000363e464c500a560000000001a1e2025272a2a072a000000000000d8f93131414031580000000006c80949ca0a4a41cac000003840424e4e52525252125401d212628262828282828280b2800e919192129394141494948594807c8c8c788c98a0a0a4a4a42cabe00003440424e4a5050505418540000000001f212324262629072b000000000118011909193950395800000000000007088a0a8a814a800000000000000038444c50085600000000000000000232528032b00000000000000000000a9481150000000000000000009098a00ca00000000000000000000384a0452000000000000000001416250329000000000000000000a909301940000000000000078809090901498000003838404444464646461246000001818181f2023242424092400000000b8b8e8e8e8f1192041280000054546464787c8c88942494000000000000034363642340a4c00000000000001618192225052600000000000000b8d0d1192829280000000000000005c686870109800000000000000000303440064c0000000000000000000102402250000000000000000008898a81918000000000000000000040480890000000000000000001e222406480000000000000000010121f03230000000000000088d8f8f8f829080000044446c6c6c787878782478000002424242a2a34343434123e0000012121414141414141b091f008080989898a0a0a0a8d8d858f0000485054545450545468502874000000000002226282828260c40000000000000000000012110223)
  | 6,2 => (49,139,86,0x10d19180d1800000000042424444044700000000f1050511101520000383c3b433b4545074800000000dcf8dced14152400000000000374446034900000000f10d11151c152000000000043434446044900000000f1111111141524000004444444546460648f8f90d151919191918251ba3a3e4545464747470947000000fcfd191d1d1c1920000003b3b40414546064900000000f0f501052415240000000000000003b014a00000000000000000000000000000000000003d014b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dce0093400000000000003d37024e000000000000e4e0e40d3800000000000000037014d0000000000000000e8052c0000000000000000000000000000000000000fc053000000000000004444024b00000000e4e911151c1527f39394545464546450946ece8ece8ed191d1d04251c00000403a3b3c46470648000000f0ed0508f0f0192400000003d3e3d3f4105490000000000000000ec05280000000000000000000000000000000000000f8052c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003737024d00000000000000dcdc093800000000000383838034e00000000000000e0e0093400000000000393a3a034b00000000000000e0e809300000000000037393a034c000000000000e0e91c0d2c000000039434740470549e4e50ced0d09191918251ba3a3a3d3d423d4242094700e8e8f0f0ecf0f0f021238383b3b3b3c3c3c44094800000000f0f4f4f4f415240000000393b3c3d44054900000000e8f4f4f91415200000000003a3d3d3f0449000000000000ecf50c0d240000000000000003e0148)
  | 7,1 => (51,142,95,0x10d0c0918000000000000022222201a38000000000424245454205470000000082828c8282820c8c00000000000105050504111c000000000000021212101a40000000000003f3f3f4804480000000000000000008e0292000000000000000111200924000000000000023242401a4000000000000004446460349000000000000008a8a8e069200000000011919191d1c152000023232323232323230423000000000047474747470547000000000090909090900a90000000000000012121200d24000000000000000001f00a4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001300534000000000000022a2a281a580000000000000424242034c00000000000000868686069a00000000000111111110113400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044014b0000000000008a8a8a900892000119191919191919182118000000000232323a3a382a3800000000048484848480548000000000000008a8a8a0692000000000000000000f805240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098029a000000000000010909080d2c000000000000021212101a600000000000000434343034d00000000000088888888089a0000000000000000010c05380000000000000000000000000000000000000000044014d00000000000000000084029c000000000000000000000000000000000000000002180a6800000000000424b4b4b044b000000000000009090900698000000000001252525241130000000024a4a4a4a4a483258000004848484848484807498c8c8c8c8c8c8c8c8c8c148d1d1d1d1c011919191918291c00000000023a3a3a3a382a40000000000000046464803480000000000000088888c0692000000000000000111200924000000000000022a42401a4000000000000000000450149)
  | _,_ => (0,0,0,0)

end OMA.SumDistinct9.TwoWidths
namespace OMA.SumDistinct9.TwoWidths

def nextLayer (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)
def goodRow (r k : ℕ) := rowOK (stages r (k+1)) (nextLayer r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_0_0 : Holds (everyFrom (goodRow 1 0) 0 4 = true) := ⟨by decide +kernel⟩
theorem stage_1_0 : verifyStage (stages 1 (0+1)) (nextLayer 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (nextLayer 1 0) 4 rfl
    (every_append 4 (every_zero (goodRow 1 0)) rows_1_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_1_0 : Holds (everyFrom (goodRow 1 1) 0 8 = true) := ⟨by decide +kernel⟩
theorem stage_1_1 : verifyStage (stages 1 (1+1)) (nextLayer 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (nextLayer 1 1) 8 rfl
    (every_append 8 (every_zero (goodRow 1 1)) rows_1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_2_0 : Holds (everyFrom (goodRow 1 2) 0 16 = true) := ⟨by decide +kernel⟩
theorem stage_1_2 : verifyStage (stages 1 (2+1)) (nextLayer 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (nextLayer 1 2) 16 rfl
    (every_append 16 (every_zero (goodRow 1 2)) rows_1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_3_0 : Holds (everyFrom (goodRow 1 3) 0 32 = true) := ⟨by decide +kernel⟩
theorem stage_1_3 : verifyStage (stages 1 (3+1)) (nextLayer 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (nextLayer 1 3) 32 rfl
    (every_append 32 (every_zero (goodRow 1 3)) rows_1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_4_0 : Holds (everyFrom (goodRow 1 4) 0 60 = true) := ⟨by decide +kernel⟩
theorem stage_1_4 : verifyStage (stages 1 (4+1)) (nextLayer 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (nextLayer 1 4) 60 rfl
    (every_append 60 (every_zero (goodRow 1 4)) rows_1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_5_0 : Holds (everyFrom (goodRow 1 5) 0 56 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_5_1 : Holds (everyFrom (goodRow 1 5) 56 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_5_2 : Holds (everyFrom (goodRow 1 5) 93 8 = true) := ⟨by decide +kernel⟩
theorem stage_1_5 : verifyStage (stages 1 (5+1)) (nextLayer 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (nextLayer 1 5) 101 rfl
    (every_append 101 (every_append 93 (every_append 56 (every_zero (goodRow 1 5)) rows_1_5_0.out rfl) rows_1_5_1.out rfl) rows_1_5_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_0 : Holds (everyFrom (goodRow 1 6) 0 73 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_1 : Holds (everyFrom (goodRow 1 6) 73 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_2 : Holds (everyFrom (goodRow 1 6) 92 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_3 : Holds (everyFrom (goodRow 1 6) 99 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_4 : Holds (everyFrom (goodRow 1 6) 141 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_5 : Holds (everyFrom (goodRow 1 6) 155 4 = true) := ⟨by decide +kernel⟩
theorem stage_1_6 : verifyStage (stages 1 (6+1)) (nextLayer 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (nextLayer 1 6) 159 rfl
    (every_append 159 (every_append 155 (every_append 141 (every_append 99 (every_append 92 (every_append 73 (every_zero (goodRow 1 6)) rows_1_6_0.out rfl) rows_1_6_1.out rfl) rows_1_6_2.out rfl) rows_1_6_3.out rfl) rows_1_6_4.out rfl) rows_1_6_5.out rfl)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_1_0
  · exact stage_1_1
  · exact stage_1_2
  · exact stage_1_3
  · exact stage_1_4
  · exact stage_1_5
  · exact stage_1_6
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_0_0 : Holds (everyFrom (goodRow 2 0) 0 8 = true) := ⟨by decide +kernel⟩
theorem stage_2_0 : verifyStage (stages 2 (0+1)) (nextLayer 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (nextLayer 2 0) 8 rfl
    (every_append 8 (every_zero (goodRow 2 0)) rows_2_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_1_0 : Holds (everyFrom (goodRow 2 1) 0 16 = true) := ⟨by decide +kernel⟩
theorem stage_2_1 : verifyStage (stages 2 (1+1)) (nextLayer 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (nextLayer 2 1) 16 rfl
    (every_append 16 (every_zero (goodRow 2 1)) rows_2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_2_0 : Holds (everyFrom (goodRow 2 2) 0 32 = true) := ⟨by decide +kernel⟩
theorem stage_2_2 : verifyStage (stages 2 (2+1)) (nextLayer 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (nextLayer 2 2) 32 rfl
    (every_append 32 (every_zero (goodRow 2 2)) rows_2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_3_0 : Holds (everyFrom (goodRow 2 3) 0 57 = true) := ⟨by decide +kernel⟩
theorem stage_2_3 : verifyStage (stages 2 (3+1)) (nextLayer 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (nextLayer 2 3) 57 rfl
    (every_append 57 (every_zero (goodRow 2 3)) rows_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_4_0 : Holds (everyFrom (goodRow 2 4) 0 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_4_1 : Holds (everyFrom (goodRow 2 4) 48 40 = true) := ⟨by decide +kernel⟩
theorem stage_2_4 : verifyStage (stages 2 (4+1)) (nextLayer 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (nextLayer 2 4) 88 rfl
    (every_append 88 (every_append 48 (every_zero (goodRow 2 4)) rows_2_4_0.out rfl) rows_2_4_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_5_0 : Holds (everyFrom (goodRow 2 5) 0 119 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_5_1 : Holds (everyFrom (goodRow 2 5) 119 14 = true) := ⟨by decide +kernel⟩
theorem stage_2_5 : verifyStage (stages 2 (5+1)) (nextLayer 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (nextLayer 2 5) 133 rfl
    (every_append 133 (every_append 119 (every_zero (goodRow 2 5)) rows_2_5_0.out rfl) rows_2_5_1.out rfl)

theorem verified_2 : verifiedLayers stages 2 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_2_0
  · exact stage_2_1
  · exact stage_2_2
  · exact stage_2_3
  · exact stage_2_4
  · exact stage_2_5
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_0_0 : Holds (everyFrom (goodRow 3 0) 0 16 = true) := ⟨by decide +kernel⟩
theorem stage_3_0 : verifyStage (stages 3 (0+1)) (nextLayer 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (nextLayer 3 0) 16 rfl
    (every_append 16 (every_zero (goodRow 3 0)) rows_3_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_1_0 : Holds (everyFrom (goodRow 3 1) 0 32 = true) := ⟨by decide +kernel⟩
theorem stage_3_1 : verifyStage (stages 3 (1+1)) (nextLayer 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (nextLayer 3 1) 32 rfl
    (every_append 32 (every_zero (goodRow 3 1)) rows_3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_2_0 : Holds (everyFrom (goodRow 3 2) 0 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_2_1 : Holds (everyFrom (goodRow 3 2) 42 17 = true) := ⟨by decide +kernel⟩
theorem stage_3_2 : verifyStage (stages 3 (2+1)) (nextLayer 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (nextLayer 3 2) 59 rfl
    (every_append 59 (every_append 42 (every_zero (goodRow 3 2)) rows_3_2_0.out rfl) rows_3_2_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_3_0 : Holds (everyFrom (goodRow 3 3) 0 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_3_1 : Holds (everyFrom (goodRow 3 3) 46 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_3_2 : Holds (everyFrom (goodRow 3 3) 62 37 = true) := ⟨by decide +kernel⟩
theorem stage_3_3 : verifyStage (stages 3 (3+1)) (nextLayer 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (nextLayer 3 3) 99 rfl
    (every_append 99 (every_append 62 (every_append 46 (every_zero (goodRow 3 3)) rows_3_3_0.out rfl) rows_3_3_1.out rfl) rows_3_3_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_4_0 : Holds (everyFrom (goodRow 3 4) 0 68 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_4_1 : Holds (everyFrom (goodRow 3 4) 68 58 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_4_2 : Holds (everyFrom (goodRow 3 4) 126 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_4_3 : Holds (everyFrom (goodRow 3 4) 144 5 = true) := ⟨by decide +kernel⟩
theorem stage_3_4 : verifyStage (stages 3 (4+1)) (nextLayer 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (nextLayer 3 4) 149 rfl
    (every_append 149 (every_append 144 (every_append 126 (every_append 68 (every_zero (goodRow 3 4)) rows_3_4_0.out rfl) rows_3_4_1.out rfl) rows_3_4_2.out rfl) rows_3_4_3.out rfl)

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_3_0
  · exact stage_3_1
  · exact stage_3_2
  · exact stage_3_3
  · exact stage_3_4
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_0_0 : Holds (everyFrom (goodRow 4 0) 0 32 = true) := ⟨by decide +kernel⟩
theorem stage_4_0 : verifyStage (stages 4 (0+1)) (nextLayer 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (nextLayer 4 0) 32 rfl
    (every_append 32 (every_zero (goodRow 4 0)) rows_4_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_1_0 : Holds (everyFrom (goodRow 4 1) 0 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_1_1 : Holds (everyFrom (goodRow 4 1) 39 19 = true) := ⟨by decide +kernel⟩
theorem stage_4_1 : verifyStage (stages 4 (1+1)) (nextLayer 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (nextLayer 4 1) 58 rfl
    (every_append 58 (every_append 39 (every_zero (goodRow 4 1)) rows_4_1_0.out rfl) rows_4_1_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_2_0 : Holds (everyFrom (goodRow 4 2) 0 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_2_1 : Holds (everyFrom (goodRow 4 2) 44 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_2_2 : Holds (everyFrom (goodRow 4 2) 71 20 = true) := ⟨by decide +kernel⟩
theorem stage_4_2 : verifyStage (stages 4 (2+1)) (nextLayer 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (nextLayer 4 2) 91 rfl
    (every_append 91 (every_append 71 (every_append 44 (every_zero (goodRow 4 2)) rows_4_2_0.out rfl) rows_4_2_1.out rfl) rows_4_2_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_3_0 : Holds (everyFrom (goodRow 4 3) 0 91 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_3_1 : Holds (everyFrom (goodRow 4 3) 91 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_3_2 : Holds (everyFrom (goodRow 4 3) 127 9 = true) := ⟨by decide +kernel⟩
theorem stage_4_3 : verifyStage (stages 4 (3+1)) (nextLayer 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (nextLayer 4 3) 136 rfl
    (every_append 136 (every_append 127 (every_append 91 (every_zero (goodRow 4 3)) rows_4_3_0.out rfl) rows_4_3_1.out rfl) rows_4_3_2.out rfl)

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_4_0
  · exact stage_4_1
  · exact stage_4_2
  · exact stage_4_3
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_0_0 : Holds (everyFrom (goodRow 5 0) 0 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_0_1 : Holds (everyFrom (goodRow 5 0) 20 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_0_2 : Holds (everyFrom (goodRow 5 0) 31 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_0_3 : Holds (everyFrom (goodRow 5 0) 49 11 = true) := ⟨by decide +kernel⟩
theorem stage_5_0 : verifyStage (stages 5 (0+1)) (nextLayer 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (nextLayer 5 0) 60 rfl
    (every_append 60 (every_append 49 (every_append 31 (every_append 20 (every_zero (goodRow 5 0)) rows_5_0_0.out rfl) rows_5_0_1.out rfl) rows_5_0_2.out rfl) rows_5_0_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_0 : Holds (everyFrom (goodRow 5 1) 0 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_1 : Holds (everyFrom (goodRow 5 1) 42 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_2 : Holds (everyFrom (goodRow 5 1) 51 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_3 : Holds (everyFrom (goodRow 5 1) 71 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_4 : Holds (everyFrom (goodRow 5 1) 84 11 = true) := ⟨by decide +kernel⟩
theorem stage_5_1 : verifyStage (stages 5 (1+1)) (nextLayer 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (nextLayer 5 1) 95 rfl
    (every_append 95 (every_append 84 (every_append 71 (every_append 51 (every_append 42 (every_zero (goodRow 5 1)) rows_5_1_0.out rfl) rows_5_1_1.out rfl) rows_5_1_2.out rfl) rows_5_1_3.out rfl) rows_5_1_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_2_0 : Holds (everyFrom (goodRow 5 2) 0 94 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_2_1 : Holds (everyFrom (goodRow 5 2) 94 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_2_2 : Holds (everyFrom (goodRow 5 2) 136 6 = true) := ⟨by decide +kernel⟩
theorem stage_5_2 : verifyStage (stages 5 (2+1)) (nextLayer 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (nextLayer 5 2) 142 rfl
    (every_append 142 (every_append 136 (every_append 94 (every_zero (goodRow 5 2)) rows_5_2_0.out rfl) rows_5_2_1.out rfl) rows_5_2_2.out rfl)

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_5_0
  · exact stage_5_1
  · exact stage_5_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_0 : Holds (everyFrom (goodRow 6 0) 0 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_1 : Holds (everyFrom (goodRow 6 0) 40 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_2 : Holds (everyFrom (goodRow 6 0) 49 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_3 : Holds (everyFrom (goodRow 6 0) 67 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_4 : Holds (everyFrom (goodRow 6 0) 83 12 = true) := ⟨by decide +kernel⟩
theorem stage_6_0 : verifyStage (stages 6 (0+1)) (nextLayer 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (nextLayer 6 0) 95 rfl
    (every_append 95 (every_append 83 (every_append 67 (every_append 49 (every_append 40 (every_zero (goodRow 6 0)) rows_6_0_0.out rfl) rows_6_0_1.out rfl) rows_6_0_2.out rfl) rows_6_0_3.out rfl) rows_6_0_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_1_0 : Holds (everyFrom (goodRow 6 1) 0 92 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_1_1 : Holds (everyFrom (goodRow 6 1) 92 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_1_2 : Holds (everyFrom (goodRow 6 1) 129 10 = true) := ⟨by decide +kernel⟩
theorem stage_6_1 : verifyStage (stages 6 (1+1)) (nextLayer 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (nextLayer 6 1) 139 rfl
    (every_append 139 (every_append 129 (every_append 92 (every_zero (goodRow 6 1)) rows_6_1_0.out rfl) rows_6_1_1.out rfl) rows_6_1_2.out rfl)

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_6_0
  · exact stage_6_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_7_0_0 : Holds (everyFrom (goodRow 7 0) 0 105 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_7_0_1 : Holds (everyFrom (goodRow 7 0) 105 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_7_0_2 : Holds (everyFrom (goodRow 7 0) 138 4 = true) := ⟨by decide +kernel⟩
theorem stage_7_0 : verifyStage (stages 7 (0+1)) (nextLayer 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (nextLayer 7 0) 142 rfl
    (every_append 142 (every_append 138 (every_append 105 (every_zero (goodRow 7 0)) rows_7_0_0.out rfl) rows_7_0_1.out rfl) rows_7_0_2.out rfl)

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_7_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified_8 : verifiedLayers stages 8 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem allStages (r : ℕ) (low : 1 ≤ r) (hi : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
  · exact verified_8

def lowerRank : ℕ → ℕ → ℕ
  | 143,1 => 21
  | 143,2 => 66
  | 143,3 => 100
  | 143,4 => 123
  | 143,5 => 137
  | 143,6 => 140
  | 143,7 => 142
  | 143,8 => 143
  | 144,1 => 17
  | 144,2 => 62
  | 144,3 => 94
  | 144,4 => 119
  | 144,5 => 134
  | 144,6 => 136
  | 144,7 => 141
  | 144,8 => 143
  | 145,1 => 14
  | 145,2 => 53
  | 145,3 => 80
  | 145,4 => 108
  | 145,5 => 125
  | 145,6 => 131
  | 145,7 => 141
  | 145,8 => 143
  | 146,1 => 11
  | 146,2 => 48
  | 146,3 => 72
  | 146,4 => 102
  | 146,5 => 118
  | 146,6 => 131
  | 146,7 => 141
  | 146,8 => 143
  | 147,1 => 9
  | 147,2 => 44
  | 147,3 => 66
  | 147,4 => 98
  | 147,5 => 116
  | 147,6 => 130
  | 147,7 => 140
  | 147,8 => 143
  | 148,1 => 8
  | 148,2 => 40
  | 148,3 => 60
  | 148,4 => 94
  | 148,5 => 115
  | 148,6 => 129
  | 148,7 => 138
  | 148,8 => 143
  | 149,1 => 5
  | 149,2 => 37
  | 149,3 => 58
  | 149,4 => 90
  | 149,5 => 112
  | 149,6 => 128
  | 149,7 => 138
  | 149,8 => 143
  | 150,1 => 4
  | 150,2 => 34
  | 150,3 => 56
  | 150,4 => 87
  | 150,5 => 110
  | 150,6 => 126
  | 150,7 => 138
  | 150,8 => 143
  | _,_ => 0

def rankCut : ℕ → ℕ → ℕ
  | 143,1 => 219
  | 143,2 => 182
  | 143,3 => 182
  | 143,4 => 185
  | 143,5 => 187
  | 143,6 => 187
  | 143,7 => 180
  | 143,8 => 178
  | 144,1 => 221
  | 144,2 => 182
  | 144,3 => 182
  | 144,4 => 185
  | 144,5 => 186
  | 144,6 => 186
  | 144,7 => 184
  | 144,8 => 178
  | 145,1 => 222
  | 145,2 => 183
  | 145,3 => 184
  | 145,4 => 183
  | 145,5 => 184
  | 145,6 => 179
  | 145,7 => 184
  | 145,8 => 178
  | 146,1 => 221
  | 146,2 => 183
  | 146,3 => 182
  | 146,4 => 183
  | 146,5 => 182
  | 146,6 => 182
  | 146,7 => 184
  | 146,8 => 178
  | 147,1 => 205
  | 147,2 => 181
  | 147,3 => 182
  | 147,4 => 182
  | 147,5 => 197
  | 147,6 => 182
  | 147,7 => 186
  | 147,8 => 178
  | 148,1 => 204
  | 148,2 => 180
  | 148,3 => 182
  | 148,4 => 187
  | 148,5 => 195
  | 148,6 => 183
  | 148,7 => 198
  | 148,8 => 178
  | 149,1 => 137
  | 149,2 => 179
  | 149,3 => 208
  | 149,4 => 180
  | 149,5 => 193
  | 149,6 => 185
  | 149,7 => 198
  | 149,8 => 178
  | 150,1 => 132
  | 150,2 => 175
  | 150,3 => 208
  | 150,4 => 185
  | 150,5 => 196
  | 150,6 => 193
  | 150,7 => 198
  | 150,8 => 178
  | _,_ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_1 : Holds (lowerRank 143 1 ≤
    lastStep 8 (rankCut 143 1) 143 (155-143) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_1 : Holds (lowerRank 144 1 ≤
    lastStep 8 (rankCut 144 1) 144 (155-144) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_1 : Holds (lowerRank 145 1 ≤
    lastStep 8 (rankCut 145 1) 145 (155-145) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_1 : Holds (lowerRank 146 1 ≤
    lastStep 8 (rankCut 146 1) 146 (155-146) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_1 : Holds (lowerRank 147 1 ≤
    lastStep 8 (rankCut 147 1) 147 (155-147) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_1 : Holds (lowerRank 148 1 ≤
    lastStep 8 (rankCut 148 1) 148 (155-148) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_1 : Holds (lowerRank 149 1 ≤
    lastStep 8 (rankCut 149 1) 149 (155-149) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_1 : Holds (lowerRank 150 1 ≤
    lastStep 8 (rankCut 150 1) 150 (155-150) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_2 : Holds (lowerRank 143 2 ≤
    lastStep 8 (rankCut 143 2) 143 (155-143) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_2 : Holds (lowerRank 144 2 ≤
    lastStep 8 (rankCut 144 2) 144 (155-144) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_2 : Holds (lowerRank 145 2 ≤
    lastStep 8 (rankCut 145 2) 145 (155-145) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_2 : Holds (lowerRank 146 2 ≤
    lastStep 8 (rankCut 146 2) 146 (155-146) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_2 : Holds (lowerRank 147 2 ≤
    lastStep 8 (rankCut 147 2) 147 (155-147) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_2 : Holds (lowerRank 148 2 ≤
    lastStep 8 (rankCut 148 2) 148 (155-148) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_2 : Holds (lowerRank 149 2 ≤
    lastStep 8 (rankCut 149 2) 149 (155-149) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_2 : Holds (lowerRank 150 2 ≤
    lastStep 8 (rankCut 150 2) 150 (155-150) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_3 : Holds (lowerRank 143 3 ≤
    lastStep 8 (rankCut 143 3) 143 (155-143) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_3 : Holds (lowerRank 144 3 ≤
    lastStep 8 (rankCut 144 3) 144 (155-144) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_3 : Holds (lowerRank 145 3 ≤
    lastStep 8 (rankCut 145 3) 145 (155-145) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_3 : Holds (lowerRank 146 3 ≤
    lastStep 8 (rankCut 146 3) 146 (155-146) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_3 : Holds (lowerRank 147 3 ≤
    lastStep 8 (rankCut 147 3) 147 (155-147) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_3 : Holds (lowerRank 148 3 ≤
    lastStep 8 (rankCut 148 3) 148 (155-148) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_3 : Holds (lowerRank 149 3 ≤
    lastStep 8 (rankCut 149 3) 149 (155-149) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_3 : Holds (lowerRank 150 3 ≤
    lastStep 8 (rankCut 150 3) 150 (155-150) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_4 : Holds (lowerRank 143 4 ≤
    lastStep 8 (rankCut 143 4) 143 (155-143) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_4 : Holds (lowerRank 144 4 ≤
    lastStep 8 (rankCut 144 4) 144 (155-144) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_4 : Holds (lowerRank 145 4 ≤
    lastStep 8 (rankCut 145 4) 145 (155-145) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_4 : Holds (lowerRank 146 4 ≤
    lastStep 8 (rankCut 146 4) 146 (155-146) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_4 : Holds (lowerRank 147 4 ≤
    lastStep 8 (rankCut 147 4) 147 (155-147) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_4 : Holds (lowerRank 148 4 ≤
    lastStep 8 (rankCut 148 4) 148 (155-148) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_4 : Holds (lowerRank 149 4 ≤
    lastStep 8 (rankCut 149 4) 149 (155-149) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_4 : Holds (lowerRank 150 4 ≤
    lastStep 8 (rankCut 150 4) 150 (155-150) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_5 : Holds (lowerRank 143 5 ≤
    lastStep 8 (rankCut 143 5) 143 (155-143) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_5 : Holds (lowerRank 144 5 ≤
    lastStep 8 (rankCut 144 5) 144 (155-144) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_5 : Holds (lowerRank 145 5 ≤
    lastStep 8 (rankCut 145 5) 145 (155-145) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_5 : Holds (lowerRank 146 5 ≤
    lastStep 8 (rankCut 146 5) 146 (155-146) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_5 : Holds (lowerRank 147 5 ≤
    lastStep 8 (rankCut 147 5) 147 (155-147) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_5 : Holds (lowerRank 148 5 ≤
    lastStep 8 (rankCut 148 5) 148 (155-148) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_5 : Holds (lowerRank 149 5 ≤
    lastStep 8 (rankCut 149 5) 149 (155-149) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_5 : Holds (lowerRank 150 5 ≤
    lastStep 8 (rankCut 150 5) 150 (155-150) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_6 : Holds (lowerRank 143 6 ≤
    lastStep 8 (rankCut 143 6) 143 (155-143) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_6 : Holds (lowerRank 144 6 ≤
    lastStep 8 (rankCut 144 6) 144 (155-144) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_6 : Holds (lowerRank 145 6 ≤
    lastStep 8 (rankCut 145 6) 145 (155-145) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_6 : Holds (lowerRank 146 6 ≤
    lastStep 8 (rankCut 146 6) 146 (155-146) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_6 : Holds (lowerRank 147 6 ≤
    lastStep 8 (rankCut 147 6) 147 (155-147) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_6 : Holds (lowerRank 148 6 ≤
    lastStep 8 (rankCut 148 6) 148 (155-148) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_6 : Holds (lowerRank 149 6 ≤
    lastStep 8 (rankCut 149 6) 149 (155-149) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_6 : Holds (lowerRank 150 6 ≤
    lastStep 8 (rankCut 150 6) 150 (155-150) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_7 : Holds (lowerRank 143 7 ≤
    lastStep 8 (rankCut 143 7) 143 (155-143) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_7 : Holds (lowerRank 144 7 ≤
    lastStep 8 (rankCut 144 7) 144 (155-144) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_7 : Holds (lowerRank 145 7 ≤
    lastStep 8 (rankCut 145 7) 145 (155-145) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_7 : Holds (lowerRank 146 7 ≤
    lastStep 8 (rankCut 146 7) 146 (155-146) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_7 : Holds (lowerRank 147 7 ≤
    lastStep 8 (rankCut 147 7) 147 (155-147) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_7 : Holds (lowerRank 148 7 ≤
    lastStep 8 (rankCut 148 7) 148 (155-148) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_7 : Holds (lowerRank 149 7 ≤
    lastStep 8 (rankCut 149 7) 149 (155-149) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_7 : Holds (lowerRank 150 7 ≤
    lastStep 8 (rankCut 150 7) 150 (155-150) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_8 : Holds (lowerRank 143 8 ≤
    lastStep 8 (rankCut 143 8) 143 (155-143) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_8 : Holds (lowerRank 144 8 ≤
    lastStep 8 (rankCut 144 8) 144 (155-144) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_8 : Holds (lowerRank 145 8 ≤
    lastStep 8 (rankCut 145 8) 145 (155-145) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_8 : Holds (lowerRank 146 8 ≤
    lastStep 8 (rankCut 146 8) 146 (155-146) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_8 : Holds (lowerRank 147 8 ≤
    lastStep 8 (rankCut 147 8) 147 (155-147) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_8 : Holds (lowerRank 148 8 ≤
    lastStep 8 (rankCut 148 8) 148 (155-148) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_8 : Holds (lowerRank 149 8 ≤
    lastStep 8 (rankCut 149 8) 149 (155-149) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_8 : Holds (lowerRank 150 8 ≤
    lastStep 8 (rankCut 150 8) 150 (155-150) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩

theorem allTop (b r : ℕ) (bl : 143 ≤ b) (bh : b ≤ 150) (rl : 1 ≤ r) (rh : r ≤ 8) :
    lowerRank b r ≤ lastStep 8 (rankCut b r) b (155-b) (certified stages r (8-r)) := by
  interval_cases b
  · interval_cases r
    · exact top_143_1.out
    · exact top_143_2.out
    · exact top_143_3.out
    · exact top_143_4.out
    · exact top_143_5.out
    · exact top_143_6.out
    · exact top_143_7.out
    · exact top_143_8.out
  · interval_cases r
    · exact top_144_1.out
    · exact top_144_2.out
    · exact top_144_3.out
    · exact top_144_4.out
    · exact top_144_5.out
    · exact top_144_6.out
    · exact top_144_7.out
    · exact top_144_8.out
  · interval_cases r
    · exact top_145_1.out
    · exact top_145_2.out
    · exact top_145_3.out
    · exact top_145_4.out
    · exact top_145_5.out
    · exact top_145_6.out
    · exact top_145_7.out
    · exact top_145_8.out
  · interval_cases r
    · exact top_146_1.out
    · exact top_146_2.out
    · exact top_146_3.out
    · exact top_146_4.out
    · exact top_146_5.out
    · exact top_146_6.out
    · exact top_146_7.out
    · exact top_146_8.out
  · interval_cases r
    · exact top_147_1.out
    · exact top_147_2.out
    · exact top_147_3.out
    · exact top_147_4.out
    · exact top_147_5.out
    · exact top_147_6.out
    · exact top_147_7.out
    · exact top_147_8.out
  · interval_cases r
    · exact top_148_1.out
    · exact top_148_2.out
    · exact top_148_3.out
    · exact top_148_4.out
    · exact top_148_5.out
    · exact top_148_6.out
    · exact top_148_7.out
    · exact top_148_8.out
  · interval_cases r
    · exact top_149_1.out
    · exact top_149_2.out
    · exact top_149_3.out
    · exact top_149_4.out
    · exact top_149_5.out
    · exact top_149_6.out
    · exact top_149_7.out
    · exact top_149_8.out
  · interval_cases r
    · exact top_150_1.out
    · exact top_150_2.out
    · exact top_150_3.out
    · exact top_150_4.out
    · exact top_150_5.out
    · exact top_150_6.out
    · exact top_150_7.out
    · exact top_150_8.out

end OMA.SumDistinct9.TwoWidths
namespace OMA.SumDistinct9.TwoWidths
open Finset

abbrev descend (mask x : ℕ) := fcommon mask (Nat.pow 2 x)
def mask155 := descend F0 155

/-- Width-specific exclusion of all next entries in a half-open interval. -/
def Cut (width remaining lo hi mask : ℕ) : Prop :=
  ∀ {A : Finset ℕ}, Ctx A 155 (lowerRank width) → ∀ {x}, lo ≤ x → x < hi →
    mask.testBit (1450 + x) = true → St A remaining x (descend mask x) → False

theorem cutJoin {b r lo mid hi f : ℕ} (a : Cut b r lo mid f) (z : Cut b r mid hi f) :
    Cut b r lo hi f := by
  intro A ctx x lower upper bit st
  by_cases h : x < mid
  · exact a ctx lower h bit st
  · exact z ctx (by omega) upper bit st

theorem cutDescend {b r p f : ℕ} (hj : r+1 ≤ 8)
    (closed : Cut b r (lowerRank b (r+1)) p (descend f p)) : Cut b (r+1) p (p+1) f := by
  intro A ctx x hx hxp _ st
  obtain rfl : x = p := by omega
  obtain ⟨y, low, high, bit, next⟩ := st_step ctx hj st
  exact closed ctx low high bit next

abbrev powRank (b r : ℕ) := Nat.pow 2 (lowerRank b r)
noncomputable abbrev kernel3 (b : ℕ) := k3 (powRank b 1) (powRank b 2) (powRank b 3)
noncomputable abbrev kernel4 (b : ℕ) := k4 (powRank b 1) (powRank b 2) (powRank b 3) (powRank b 4)
noncomputable abbrev kernel5 (b : ℕ) := k5 (powRank b 1) (powRank b 2) (powRank b 3) (powRank b 4) (powRank b 5)
noncomputable abbrev kernel6 (b : ℕ) := k6 (powRank b 1) (powRank b 2) (powRank b 3) (powRank b 4) (powRank b 5) (powRank b 6)

abbrev T3 (b f lo hi : ℕ) := Holds (levelK (kernel3 b) (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)
abbrev T4 (b f lo hi : ℕ) := Holds (levelK (kernel4 b) (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)
abbrev T5 (b f lo hi : ℕ) := Holds (levelK (kernel5 b) (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)
abbrev T6 (b f lo hi : ℕ) := Holds (levelK (kernel6 b) (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)

theorem checked3 {b f lo hi : ℕ} (h : T3 b f lo hi) : Cut b 3 lo hi f := by
  intro A ctx x low high bit state
  exact Bool.false_ne_true (h.out.symm.trans (range_true (k3_complete ctx) (k3_mono _ _ _) low high bit state false))

theorem checked4 {b f lo hi : ℕ} (h : T4 b f lo hi) : Cut b 4 lo hi f := by
  intro A ctx x low high bit state
  exact Bool.false_ne_true (h.out.symm.trans (range_true (k4_complete ctx) (k4_mono _ _ _ _) low high bit state false))

theorem checked5 {b f lo hi : ℕ} (h : T5 b f lo hi) : Cut b 5 lo hi f := by
  intro A ctx x low high bit state
  exact Bool.false_ne_true (h.out.symm.trans (range_true (k5_complete ctx) (k5_mono _ _ _ _ _) low high bit state false))

theorem checked6 {b f lo hi : ℕ} (h : T6 b f lo hi) : Cut b 6 lo hi f := by
  intro A ctx x low high bit state
  exact Bool.false_ne_true (h.out.symm.trans (range_true (k6_complete ctx) (k6_mono _ _ _ _ _ _) low high bit state false))

private theorem widthCtx {A : Finset ℕ} {b : ℕ} (bl : 143 ≤ b) (bu : b ≤ 150)
    (h : Erdos1.IsSumDistinctSet A 155) (top : 155 ∈ A) (card : A.card = 9)
    (cap : ∀ x ∈ A.erase 155, x ≤ b) : Ctx A 155 (lowerRank b) := by
  have cuts (r : ℕ) (rl : 1 ≤ r) (rh : r ≤ 8) : rankCut b r ≤ 512 := by
    interval_cases b <;> interval_cases r <;> decide
  have ranks (r : ℕ) (rl : 1 ≤ r) (rh : r ≤ 8) : lowerRank b r ≤ 155 := by
    interval_cases b <;> interval_cases r <;> decide
  refine ⟨h,card,by decide,?_⟩
  intro B sub ne rh
  exact boundOnSubset (st := stages) (cut := rankCut b) (bound := lowerRank b)
    (width := b) (slack := 155-b) (by omega) cuts ranks allStages
    (fun r rl ru => allTop b r bl bu rl ru) h top card cap sub ne rh

set_option maxRecDepth 10000 in
/-- The actual second entry is the rank width governing the whole remaining search. -/
theorem collisionOfWidths (closed : ∀ b, 143 ≤ b → b ≤ 150 →
    Cut b 6 (lowerRank b 7) b (descend mask155 b)) (A : Finset ℕ)
    (hsub : A ⊆ Icc 1 155) (top : 155 ∈ A) (cap : ∀ x ∈ A.erase 155, x ≤ 150)
    (card : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra noCollision
  have h : Erdos1.IsSumDistinctSet A 155 := by
    refine ⟨hsub, ?_⟩
    rintro ⟨S,hS⟩ ⟨T,hT⟩ eq
    apply Subtype.ext
    by_contra ne
    exact noCollision ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,ne,eq⟩
  let U := A.erase 155
  have size : U.card = 8 := by rw [card_erase_of_mem top,card]
  have someU : U.Nonempty := card_pos.mp (by omega)
  let b := U.max' someU
  have member : b ∈ U := max'_mem U someU
  have subU : U ⊆ A := erase_subset _ _
  have bound := (widthCtx (by decide : 143 ≤ 150) (by decide) h top card cap).2.2.2 U subU someU (by omega)
  rw [size] at bound
  change 143 ≤ b at bound
  have upper := cap b member
  have ctx := widthCtx bound upper h top card (fun x hx => le_max' U x hx)
  have diff : b ≠ 155 := (mem_erase.mp member).1
  have state : St A 7 b (descend mask155 b) := by
    refine ⟨U.erase b, insert b {155}, ?_, (erase_subset _ _).trans subU,
      insert_subset_iff.mpr ⟨subU member,singleton_subset_iff.mpr top⟩, ?_, ?_, ?_⟩
    · rw [card_erase_of_mem member,size]
    · refine disjoint_left.mpr fun x hx hp => ?_
      rcases mem_insert.mp hp with eq | ht
      · exact (mem_erase.mp hx).1 eq
      · exact (mem_erase.mp (mem_of_mem_erase hx : x ∈ U)).1 (mem_singleton.mp ht)
    · have one : FreeSound {155} mask155 := free_insert (a := 155) free_empty (notMem_empty _)
      exact free_insert (P := {155}) (F := mask155) (a := b) one (fun hb => diff (mem_singleton.mp hb))
    · exact fun x hx => lt_of_le_of_ne (le_max' U x (mem_of_mem_erase hx)) (mem_erase.mp hx).1
  obtain ⟨c, low, high, bit, next⟩ := st_step ctx (j := 6) (by decide) state
  exact closed b bound upper ctx low high bit next

end OMA.SumDistinct9.TwoWidths
namespace OMA.SumDistinct9.TwoWidths
namespace B143C142

abbrev secondMask := descend mask155 143
abbrev thirdMask := descend secondMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 143 thirdMask 140 142 := ⟨by decide +kernel⟩
theorem row : Cut 143 6 142 143 secondMask :=
  cutDescend (by decide) (checked5 c1)

end B143C142
theorem full143 : Cut 143 6 (lowerRank 143 7) 143 (descend mask155 143) :=
  B143C142.row
namespace B144C141

abbrev secondMask := descend mask155 144
abbrev thirdMask := descend secondMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 144 thirdMask 136 141 := ⟨by decide +kernel⟩
theorem row : Cut 144 6 141 142 secondMask :=
  cutDescend (by decide) (checked5 c1)

end B144C141
namespace B144C142

abbrev secondMask := descend mask155 144
abbrev thirdMask := descend secondMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 144 thirdMask 136 142 := ⟨by decide +kernel⟩
theorem row : Cut 144 6 142 143 secondMask :=
  cutDescend (by decide) (checked5 c1)

end B144C142
namespace B144C143

abbrev secondMask := descend mask155 144
abbrev thirdMask := descend secondMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 144 thirdMask 136 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 144 thirdMask 142 143 := ⟨by decide +kernel⟩
theorem row : Cut 144 6 143 144 secondMask :=
  cutDescend (by decide) (cutJoin (checked5 c1) (checked5 c2))

end B144C143
theorem full144 : Cut 144 6 (lowerRank 144 7) 144 (descend mask155 144) :=
  (cutJoin B144C141.row (cutJoin B144C142.row B144C143.row))
namespace B145C141

abbrev secondMask := descend mask155 145
abbrev thirdMask := descend secondMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 145 thirdMask 131 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 145 thirdMask 136 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 145 thirdMask 138 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 145 thirdMask 140 141 := ⟨by decide +kernel⟩
theorem row : Cut 145 6 141 142 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4)))

end B145C141
namespace B145C142

abbrev secondMask := descend mask155 145
abbrev thirdMask := descend secondMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 145 thirdMask 131 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 145 thirdMask 136 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 145 thirdMask 139 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 145 thirdMask 140 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 145 thirdMask 141 142 := ⟨by decide +kernel⟩
theorem row : Cut 145 6 142 143 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin (checked5 c4) (checked5 c5))))

end B145C142
namespace B145C143

abbrev secondMask := descend mask155 145
abbrev thirdMask := descend secondMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 145 thirdMask 131 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 145 thirdMask 136 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 145 thirdMask 139 141 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 145 f4 125 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 145 f4 140 141 := ⟨by decide +kernel⟩
theorem h7 : Cut 145 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 145 thirdMask 142 143 := ⟨by decide +kernel⟩
theorem row : Cut 145 6 143 144 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin h7 (checked5 c8))))

end B145C143
namespace B145C144

abbrev secondMask := descend mask155 145
abbrev thirdMask := descend secondMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 145 thirdMask 131 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 145 thirdMask 136 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 145 thirdMask 139 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 145 thirdMask 141 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 145 thirdMask 142 143 := ⟨by decide +kernel⟩
abbrev f6 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 145 f6 125 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 145 f6 141 143 := ⟨by decide +kernel⟩
theorem h9 : Cut 145 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c7) (checked4 c8))
theorem row : Cut 145 6 144 145 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (checked5 c4) (cutJoin (checked5 c5) h9)))

end B145C144
theorem full145 : Cut 145 6 (lowerRank 145 7) 145 (descend mask155 145) :=
  (cutJoin (cutJoin B145C141.row B145C142.row) (cutJoin B145C143.row B145C144.row))
namespace B146C141

abbrev secondMask := descend mask155 146
abbrev thirdMask := descend secondMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 146 thirdMask 131 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 146 thirdMask 134 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 146 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 146 f4 118 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 146 f4 136 137 := ⟨by decide +kernel⟩
theorem h7 : Cut 146 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 146 thirdMask 138 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 146 thirdMask 139 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 146 thirdMask 140 141 := ⟨by decide +kernel⟩
theorem row : Cut 146 6 141 142 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (cutJoin h7 (checked5 c8)) (cutJoin (checked5 c9) (checked5 c10))))

end B146C141
namespace B146C142

abbrev secondMask := descend mask155 146
abbrev thirdMask := descend secondMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 146 thirdMask 131 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 146 thirdMask 134 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 146 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 146 f4 118 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 146 f4 135 137 := ⟨by decide +kernel⟩
theorem h7 : Cut 146 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
abbrev f8 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 146 f8 118 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 146 f8 137 138 := ⟨by decide +kernel⟩
theorem h11 : Cut 146 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T5 146 thirdMask 139 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T5 146 thirdMask 140 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T5 146 thirdMask 141 142 := ⟨by decide +kernel⟩
theorem row : Cut 146 6 142 143 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) h7)) (cutJoin (cutJoin h11 (checked5 c12)) (cutJoin (checked5 c13) (checked5 c14))))

end B146C142
namespace B146C143

abbrev secondMask := descend mask155 146
abbrev thirdMask := descend secondMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 146 thirdMask 131 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 146 thirdMask 133 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 146 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 146 f4 118 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 146 f4 136 137 := ⟨by decide +kernel⟩
theorem h7 : Cut 146 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 146 thirdMask 138 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 146 thirdMask 139 140 := ⟨by decide +kernel⟩
abbrev f10 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 146 f10 118 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 146 f10 135 140 := ⟨by decide +kernel⟩
theorem h13 : Cut 146 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c11) (checked4 c12))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T5 146 thirdMask 141 142 := ⟨by decide +kernel⟩
abbrev f15 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 146 f15 118 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 146 f15 141 142 := ⟨by decide +kernel⟩
theorem h18 : Cut 146 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
theorem row : Cut 146 6 143 144 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) h7)) (cutJoin (cutJoin (checked5 c8) (checked5 c9)) (cutJoin h13 (cutJoin (checked5 c14) h18))))

end B146C143
namespace B146C144

abbrev secondMask := descend mask155 146
abbrev thirdMask := descend secondMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 146 thirdMask 131 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 146 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 146 thirdMask 134 137 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 146 f4 118 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 146 f4 134 137 := ⟨by decide +kernel⟩
theorem h7 : Cut 146 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 146 thirdMask 138 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 146 thirdMask 139 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 146 thirdMask 140 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T5 146 thirdMask 141 142 := ⟨by decide +kernel⟩
abbrev f12 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 146 f12 118 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 146 f12 136 142 := ⟨by decide +kernel⟩
theorem h15 : Cut 146 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
abbrev f16 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 146 f16 118 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 146 f16 142 143 := ⟨by decide +kernel⟩
theorem h19 : Cut 146 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (checked4 c18))
theorem row : Cut 146 6 144 145 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin h7 (checked5 c8)))) (cutJoin (cutJoin (checked5 c9) (checked5 c10)) (cutJoin (checked5 c11) (cutJoin h15 h19))))

end B146C144
namespace B146C145

abbrev secondMask := descend mask155 146
abbrev thirdMask := descend secondMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 146 thirdMask 131 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 146 thirdMask 133 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 146 thirdMask 135 137 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 146 f4 118 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 146 f4 135 137 := ⟨by decide +kernel⟩
theorem h7 : Cut 146 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 146 thirdMask 138 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 146 thirdMask 139 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 146 thirdMask 140 141 := ⟨by decide +kernel⟩
abbrev f11 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 146 f11 118 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 146 f11 139 141 := ⟨by decide +kernel⟩
theorem h14 : Cut 146 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
abbrev f15 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 146 f15 118 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 146 f15 140 142 := ⟨by decide +kernel⟩
theorem h18 : Cut 146 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T5 146 thirdMask 143 144 := ⟨by decide +kernel⟩
abbrev f20 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 146 f20 118 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 146 f20 137 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 146 f20 142 144 := ⟨by decide +kernel⟩
theorem h24 : Cut 146 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c21) (cutJoin (checked4 c22) (checked4 c23)))
theorem row : Cut 146 6 145 146 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin h7 (checked5 c8)))) (cutJoin (cutJoin (checked5 c9) (cutJoin (checked5 c10) h14)) (cutJoin h18 (cutJoin (checked5 c19) h24))))

end B146C145
theorem full146 : Cut 146 6 (lowerRank 146 7) 146 (descend mask155 146) :=
  (cutJoin (cutJoin B146C141.row B146C142.row) (cutJoin B146C143.row (cutJoin B146C144.row B146C145.row)))
namespace B147C140

abbrev secondMask := descend mask155 147
abbrev thirdMask := descend secondMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 147 thirdMask 130 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 147 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 147 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 147 thirdMask 135 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 147 thirdMask 136 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 147 thirdMask 137 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 147 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 147 f8 116 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 147 f8 133 139 := ⟨by decide +kernel⟩
theorem h11 : Cut 147 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
theorem row : Cut 147 6 140 141 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) h11)))

end B147C140
namespace B147C141

abbrev secondMask := descend mask155 147
abbrev thirdMask := descend secondMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 147 thirdMask 130 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 147 thirdMask 132 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 147 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 147 thirdMask 135 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 147 thirdMask 136 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 147 thirdMask 137 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 147 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 147 f8 116 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 147 f8 135 139 := ⟨by decide +kernel⟩
theorem h11 : Cut 147 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
abbrev f12 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 147 f12 116 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 147 f12 138 140 := ⟨by decide +kernel⟩
theorem h15 : Cut 147 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
theorem row : Cut 147 6 141 142 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) (cutJoin h11 h15))))

end B147C141
namespace B147C142

abbrev secondMask := descend mask155 147
abbrev thirdMask := descend secondMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 147 thirdMask 130 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 147 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 147 thirdMask 133 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 147 thirdMask 135 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 147 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f6 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 147 f6 116 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 147 f6 133 137 := ⟨by decide +kernel⟩
theorem h9 : Cut 147 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c7) (checked4 c8))
abbrev f10 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 147 f10 116 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 147 f10 137 138 := ⟨by decide +kernel⟩
theorem h13 : Cut 147 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c11) (checked4 c12))
abbrev f14 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 147 f14 116 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 147 f14 132 139 := ⟨by decide +kernel⟩
theorem h17 : Cut 147 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c15) (checked4 c16))
abbrev f18 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 147 f18 116 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 147 f18 138 140 := ⟨by decide +kernel⟩
theorem h21 : Cut 147 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c19) (checked4 c20))
abbrev f22 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 147 f22 116 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 147 f22 139 141 := ⟨by decide +kernel⟩
theorem h25 : Cut 147 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c23) (checked4 c24))
theorem row : Cut 147 6 142 143 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin (checked5 c4) (checked5 c5)))) (cutJoin (cutJoin h9 h13) (cutJoin h17 (cutJoin h21 h25))))

end B147C142
namespace B147C143

abbrev secondMask := descend mask155 147
abbrev thirdMask := descend secondMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 147 thirdMask 130 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 147 thirdMask 132 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 147 thirdMask 134 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 147 thirdMask 136 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 147 thirdMask 137 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 147 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f7 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 147 f7 116 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 147 f7 125 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 147 f7 133 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 147 f7 138 139 := ⟨by decide +kernel⟩
theorem h12 : Cut 147 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c8) (checked4 c9)) (cutJoin (checked4 c10) (checked4 c11)))
abbrev f13 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 147 f13 116 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 147 f13 139 140 := ⟨by decide +kernel⟩
theorem h16 : Cut 147 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c14) (checked4 c15))
abbrev f17 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 147 f17 116 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 147 f17 139 141 := ⟨by decide +kernel⟩
theorem h20 : Cut 147 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
abbrev f21 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 147 f21 116 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 147 f21 139 142 := ⟨by decide +kernel⟩
theorem h24 : Cut 147 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (checked4 c23))
theorem row : Cut 147 6 143 144 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin (checked5 c4) (checked5 c5)))) (cutJoin (cutJoin (checked5 c6) h12) (cutJoin h16 (cutJoin h20 h24))))

end B147C143
namespace B147C144

abbrev secondMask := descend mask155 147
abbrev thirdMask := descend secondMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 147 thirdMask 130 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 147 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 147 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 147 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 147 thirdMask 135 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 147 thirdMask 137 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 147 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 147 f8 116 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 147 f8 133 139 := ⟨by decide +kernel⟩
theorem h11 : Cut 147 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
abbrev f12 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 147 f12 116 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 147 f12 138 140 := ⟨by decide +kernel⟩
theorem h15 : Cut 147 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
abbrev f16 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 147 f16 116 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 147 f16 132 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 147 f16 140 141 := ⟨by decide +kernel⟩
theorem h20 : Cut 147 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (cutJoin (checked4 c18) (checked4 c19)))
abbrev f21 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 147 f21 116 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 147 f21 141 142 := ⟨by decide +kernel⟩
theorem h24 : Cut 147 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (checked4 c23))
abbrev f25 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 147 f25 116 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 147 f25 139 143 := ⟨by decide +kernel⟩
theorem h28 : Cut 147 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c26) (checked4 c27))
theorem row : Cut 147 6 144 145 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (checked5 c4) (cutJoin (checked5 c5) (checked5 c6)))) (cutJoin (cutJoin (checked5 c7) (cutJoin h11 h15)) (cutJoin h20 (cutJoin h24 h28))))

end B147C144
namespace B147C145

abbrev secondMask := descend mask155 147
abbrev thirdMask := descend secondMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 147 thirdMask 130 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 147 thirdMask 132 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 147 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 147 f4 116 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 147 f4 134 135 := ⟨by decide +kernel⟩
theorem h7 : Cut 147 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 147 thirdMask 136 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 147 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f10 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 147 f10 116 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 147 f10 133 139 := ⟨by decide +kernel⟩
theorem h13 : Cut 147 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c11) (checked4 c12))
abbrev f14 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 147 f14 116 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 147 f14 139 140 := ⟨by decide +kernel⟩
theorem h17 : Cut 147 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c15) (checked4 c16))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T5 147 thirdMask 141 142 := ⟨by decide +kernel⟩
abbrev f19 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 147 f19 116 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 147 f19 138 142 := ⟨by decide +kernel⟩
theorem h22 : Cut 147 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c20) (checked4 c21))
abbrev f23 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 147 f23 116 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 147 f23 138 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 147 f23 142 143 := ⟨by decide +kernel⟩
theorem h27 : Cut 147 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c24) (cutJoin (checked4 c25) (checked4 c26)))
abbrev f28 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 147 f28 116 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 147 f28 140 144 := ⟨by decide +kernel⟩
theorem h31 : Cut 147 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c29) (checked4 c30))
theorem row : Cut 147 6 145 146 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin h7 (cutJoin (checked5 c8) (checked5 c9)))) (cutJoin (cutJoin h13 (cutJoin h17 (checked5 c18))) (cutJoin h22 (cutJoin h27 h31))))

end B147C145
namespace B147C146

abbrev secondMask := descend mask155 147
abbrev thirdMask := descend secondMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 147 thirdMask 130 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 147 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 147 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 147 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 147 thirdMask 135 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 147 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f7 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 147 f7 116 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 147 f7 132 137 := ⟨by decide +kernel⟩
theorem h10 : Cut 147 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c8) (checked4 c9))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T5 147 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f12 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 147 f12 116 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 147 f12 132 139 := ⟨by decide +kernel⟩
theorem h15 : Cut 147 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T5 147 thirdMask 140 141 := ⟨by decide +kernel⟩
abbrev f17 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 147 f17 116 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 147 f17 137 141 := ⟨by decide +kernel⟩
theorem h20 : Cut 147 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
abbrev f21 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 147 f21 116 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 147 f21 137 142 := ⟨by decide +kernel⟩
theorem h24 : Cut 147 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (checked4 c23))
abbrev f25 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 147 f25 116 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 147 f25 139 143 := ⟨by decide +kernel⟩
theorem h28 : Cut 147 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c26) (checked4 c27))
abbrev f29 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 147 f29 116 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 147 f29 141 144 := ⟨by decide +kernel⟩
theorem h32 : Cut 147 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (checked4 c31))
abbrev f33 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 147 f33 116 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 147 f33 132 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 147 f33 140 145 := ⟨by decide +kernel⟩
theorem h37 : Cut 147 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c34) (cutJoin (checked4 c35) (checked4 c36)))
theorem row : Cut 147 6 146 147 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (cutJoin (checked5 c4) (checked5 c5)) (cutJoin (checked5 c6) h10))) (cutJoin (cutJoin (cutJoin (checked5 c11) h15) (cutJoin (checked5 c16) h20)) (cutJoin (cutJoin h24 h28) (cutJoin h32 h37))))

end B147C146
theorem full147 : Cut 147 6 (lowerRank 147 7) 147 (descend mask155 147) :=
  (cutJoin (cutJoin B147C140.row (cutJoin B147C141.row B147C142.row)) (cutJoin (cutJoin B147C143.row B147C144.row) (cutJoin B147C145.row B147C146.row)))
namespace B148C138

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 148 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 148 thirdMask 130 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 148 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 148 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 148 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 148 thirdMask 135 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 148 thirdMask 136 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 148 thirdMask 137 138 := ⟨by decide +kernel⟩
theorem row : Cut 148 6 138 139 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) (checked5 c8))))

end B148C138
namespace B148C139

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 148 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 148 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 148 thirdMask 131 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 148 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 148 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 148 thirdMask 135 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 148 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 148 f8 115 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 148 f8 135 137 := ⟨by decide +kernel⟩
theorem h11 : Cut 148 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
abbrev f12 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 148 f12 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 148 f12 137 138 := ⟨by decide +kernel⟩
theorem h15 : Cut 148 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
theorem row : Cut 148 6 139 140 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) (cutJoin h11 h15))))

end B148C139
namespace B148C140

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 148 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 148 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 148 thirdMask 131 132 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 132
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 148 f4 115 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 148 f4 130 132 := ⟨by decide +kernel⟩
theorem h7 : Cut 148 5 132 133 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 148 thirdMask 133 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 148 thirdMask 135 136 := ⟨by decide +kernel⟩
abbrev f10 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 148 f10 115 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 148 f10 135 136 := ⟨by decide +kernel⟩
theorem h13 : Cut 148 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c11) (checked4 c12))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T5 148 thirdMask 137 138 := ⟨by decide +kernel⟩
abbrev f15 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 148 f15 115 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 148 f15 136 138 := ⟨by decide +kernel⟩
theorem h18 : Cut 148 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
abbrev f19 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 148 f19 115 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 148 f19 136 139 := ⟨by decide +kernel⟩
theorem h22 : Cut 148 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c20) (checked4 c21))
theorem row : Cut 148 6 140 141 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin h7 (checked5 c8)))) (cutJoin (cutJoin (checked5 c9) h13) (cutJoin (checked5 c14) (cutJoin h18 h22))))

end B148C140
namespace B148C141

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 141
abbrev f1 := descend thirdMask 129
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T4 148 f1 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T4 148 f1 128 129 := ⟨by decide +kernel⟩
theorem h4 : Cut 148 5 129 130 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c2) (checked4 c3))
abbrev f5 := descend thirdMask 130
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 148 f5 115 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 148 f5 127 130 := ⟨by decide +kernel⟩
theorem h8 : Cut 148 5 130 131 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c6) (checked4 c7))
abbrev f9 := descend thirdMask 131
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 148 f9 115 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 148 f9 129 131 := ⟨by decide +kernel⟩
theorem h12 : Cut 148 5 131 132 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c10) (checked4 c11))
abbrev f13 := descend thirdMask 132
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 148 f13 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 148 f13 128 132 := ⟨by decide +kernel⟩
theorem h16 : Cut 148 5 132 133 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c14) (checked4 c15))
abbrev f17 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 148 f17 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 148 f17 128 133 := ⟨by decide +kernel⟩
theorem h20 : Cut 148 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T5 148 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f22 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 148 f22 115 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 148 f22 129 135 := ⟨by decide +kernel⟩
theorem h25 : Cut 148 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c23) (checked4 c24))
abbrev f26 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 148 f26 115 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 148 f26 127 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 148 f26 135 136 := ⟨by decide +kernel⟩
theorem h30 : Cut 148 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c27) (cutJoin (checked4 c28) (checked4 c29)))
abbrev f31 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T4 148 f31 115 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T4 148 f31 127 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 148 f31 136 137 := ⟨by decide +kernel⟩
theorem h35 : Cut 148 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c32) (cutJoin (checked4 c33) (checked4 c34)))
abbrev f36 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c37 : T4 148 f36 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 148 f36 128 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 148 f36 136 138 := ⟨by decide +kernel⟩
theorem h40 : Cut 148 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c37) (cutJoin (checked4 c38) (checked4 c39)))
abbrev f41 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 148 f41 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 148 f41 128 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 148 f41 137 139 := ⟨by decide +kernel⟩
theorem h45 : Cut 148 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c42) (cutJoin (checked4 c43) (checked4 c44)))
abbrev f46 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c47 : T4 148 f46 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c48 : T4 148 f46 128 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c49 : T4 148 f46 137 140 := ⟨by decide +kernel⟩
theorem h50 : Cut 148 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c47) (cutJoin (checked4 c48) (checked4 c49)))
theorem row : Cut 148 6 141 142 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin h4 (cutJoin h8 h12)) (cutJoin h16 (cutJoin h20 (checked5 c21)))) (cutJoin (cutJoin h25 (cutJoin h30 h35)) (cutJoin h40 (cutJoin h45 h50))))

end B148C141
namespace B148C142

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 148 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 148 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 148 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 148 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 148 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 148 thirdMask 134 136 := ⟨by decide +kernel⟩
abbrev f7 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 148 f7 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 148 f7 128 136 := ⟨by decide +kernel⟩
theorem h10 : Cut 148 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c8) (checked4 c9))
abbrev f11 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 148 f11 115 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 148 f11 136 137 := ⟨by decide +kernel⟩
theorem h14 : Cut 148 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
abbrev f15 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 148 f15 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 148 f15 137 138 := ⟨by decide +kernel⟩
theorem h18 : Cut 148 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
abbrev f19 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 148 f19 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 148 f19 137 139 := ⟨by decide +kernel⟩
theorem h22 : Cut 148 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c20) (checked4 c21))
abbrev f23 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 148 f23 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 148 f23 137 140 := ⟨by decide +kernel⟩
theorem h26 : Cut 148 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c24) (checked4 c25))
abbrev f27 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 148 f27 115 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 148 f27 129 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 148 f27 137 141 := ⟨by decide +kernel⟩
theorem h31 : Cut 148 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c28) (cutJoin (checked4 c29) (checked4 c30)))
theorem row : Cut 148 6 142 143 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (checked5 c4) (cutJoin (checked5 c5) (checked5 c6)))) (cutJoin (cutJoin h10 (cutJoin h14 h18)) (cutJoin h22 (cutJoin h26 h31))))

end B148C142
namespace B148C143

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 148 thirdMask 129 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 148 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 148 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 148 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 148 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 148 thirdMask 135 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 148 thirdMask 137 138 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 148 f8 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 148 f8 128 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 148 f8 137 138 := ⟨by decide +kernel⟩
theorem h12 : Cut 148 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (cutJoin (checked4 c10) (checked4 c11)))
abbrev f13 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 148 f13 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 148 f13 137 139 := ⟨by decide +kernel⟩
theorem h16 : Cut 148 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c14) (checked4 c15))
abbrev f17 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 148 f17 115 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 148 f17 138 140 := ⟨by decide +kernel⟩
theorem h20 : Cut 148 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
abbrev f21 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 148 f21 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 148 f21 128 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 148 f21 138 141 := ⟨by decide +kernel⟩
theorem h25 : Cut 148 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (cutJoin (checked4 c23) (checked4 c24)))
abbrev f26 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 148 f26 115 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 148 f26 133 142 := ⟨by decide +kernel⟩
theorem h29 : Cut 148 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c27) (checked4 c28))
theorem row : Cut 148 6 143 144 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (checked5 c4) (cutJoin (checked5 c5) (checked5 c6)))) (cutJoin (cutJoin (checked5 c7) (cutJoin h12 h16)) (cutJoin h20 (cutJoin h25 h29))))

end B148C143
namespace B148C144

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 148 thirdMask 129 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 148 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 148 thirdMask 132 133 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 148 f4 115 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 148 f4 130 133 := ⟨by decide +kernel⟩
theorem h7 : Cut 148 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 148 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 148 thirdMask 135 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 148 thirdMask 136 138 := ⟨by decide +kernel⟩
abbrev f11 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 148 f11 115 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 148 f11 135 138 := ⟨by decide +kernel⟩
theorem h14 : Cut 148 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
abbrev f15 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 148 f15 115 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 148 f15 138 139 := ⟨by decide +kernel⟩
theorem h18 : Cut 148 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
abbrev f19 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 148 f19 115 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 148 f19 127 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 148 f19 138 140 := ⟨by decide +kernel⟩
theorem h23 : Cut 148 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c20) (cutJoin (checked4 c21) (checked4 c22)))
abbrev f24 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 148 f24 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 148 f24 128 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 148 f24 138 141 := ⟨by decide +kernel⟩
theorem h28 : Cut 148 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (cutJoin (checked4 c26) (checked4 c27)))
abbrev f29 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 148 f29 115 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 148 f29 136 142 := ⟨by decide +kernel⟩
theorem h32 : Cut 148 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (checked4 c31))
abbrev f33 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 148 f33 115 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 148 f33 138 143 := ⟨by decide +kernel⟩
theorem h36 : Cut 148 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c34) (checked4 c35))
theorem row : Cut 148 6 144 145 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin h7 (cutJoin (checked5 c8) (checked5 c9)))) (cutJoin (cutJoin (checked5 c10) (cutJoin h14 h18)) (cutJoin (cutJoin h23 h28) (cutJoin h32 h36))))

end B148C144
namespace B148C145

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 148 thirdMask 129 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 148 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 148 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 148 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 148 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f6 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 148 f6 115 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 148 f6 130 135 := ⟨by decide +kernel⟩
theorem h9 : Cut 148 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c7) (checked4 c8))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 148 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f11 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 148 f11 115 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 148 f11 136 137 := ⟨by decide +kernel⟩
theorem h14 : Cut 148 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T5 148 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f16 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 148 f16 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 148 f16 137 139 := ⟨by decide +kernel⟩
theorem h19 : Cut 148 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (checked4 c18))
abbrev f20 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 148 f20 115 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 148 f20 136 140 := ⟨by decide +kernel⟩
theorem h23 : Cut 148 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c21) (checked4 c22))
abbrev f24 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 148 f24 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 148 f24 128 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 148 f24 137 141 := ⟨by decide +kernel⟩
theorem h28 : Cut 148 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (cutJoin (checked4 c26) (checked4 c27)))
abbrev f29 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 148 f29 115 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 148 f29 129 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T4 148 f29 137 142 := ⟨by decide +kernel⟩
theorem h33 : Cut 148 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (cutJoin (checked4 c31) (checked4 c32)))
abbrev f34 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 148 f34 115 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 148 f34 134 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c37 : T4 148 f34 142 143 := ⟨by decide +kernel⟩
theorem h38 : Cut 148 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c35) (cutJoin (checked4 c36) (checked4 c37)))
abbrev f39 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 148 f39 115 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 148 f39 139 144 := ⟨by decide +kernel⟩
theorem h42 : Cut 148 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c40) (checked4 c41))
theorem row : Cut 148 6 145 146 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (cutJoin (checked5 c4) (checked5 c5)) (cutJoin h9 (checked5 c10)))) (cutJoin (cutJoin (cutJoin h14 (checked5 c15)) (cutJoin h19 h23)) (cutJoin (cutJoin h28 h33) (cutJoin h38 h42))))

end B148C145
namespace B148C146

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 148 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 148 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 148 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 148 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 148 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 148 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 148 thirdMask 135 136 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 148 f8 115 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 148 f8 135 136 := ⟨by decide +kernel⟩
theorem h11 : Cut 148 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
abbrev f12 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 148 f12 115 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 148 f12 127 137 := ⟨by decide +kernel⟩
theorem h15 : Cut 148 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
abbrev f16 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 148 f16 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 148 f16 137 138 := ⟨by decide +kernel⟩
theorem h19 : Cut 148 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (checked4 c18))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T5 148 thirdMask 139 140 := ⟨by decide +kernel⟩
abbrev f21 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 148 f21 115 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 148 f21 135 140 := ⟨by decide +kernel⟩
theorem h24 : Cut 148 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (checked4 c23))
abbrev f25 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 148 f25 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 148 f25 128 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 148 f25 136 141 := ⟨by decide +kernel⟩
theorem h29 : Cut 148 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c26) (cutJoin (checked4 c27) (checked4 c28)))
abbrev f30 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 148 f30 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T4 148 f30 137 142 := ⟨by decide +kernel⟩
theorem h33 : Cut 148 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c31) (checked4 c32))
abbrev f34 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 148 f34 115 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 148 f34 138 143 := ⟨by decide +kernel⟩
theorem h37 : Cut 148 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c35) (checked4 c36))
abbrev f38 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 148 f38 115 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 148 f38 129 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 148 f38 136 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 148 f38 141 144 := ⟨by decide +kernel⟩
theorem h43 : Cut 148 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c39) (checked4 c40)) (cutJoin (checked4 c41) (checked4 c42)))
abbrev f44 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 148 f44 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 148 f44 137 145 := ⟨by decide +kernel⟩
theorem h47 : Cut 148 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c45) (checked4 c46))
theorem row : Cut 148 6 146 147 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) h11))) (cutJoin (cutJoin (cutJoin h15 h19) (cutJoin (checked5 c20) h24)) (cutJoin (cutJoin h29 h33) (cutJoin h37 (cutJoin h43 h47)))))

end B148C146
namespace B148C147

abbrev secondMask := descend mask155 148
abbrev thirdMask := descend secondMask 147
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 148 thirdMask 129 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 148 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 148 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 148 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 148 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 148 thirdMask 135 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 148 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 148 f8 115 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 148 f8 135 137 := ⟨by decide +kernel⟩
theorem h11 : Cut 148 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T5 148 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f13 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 148 f13 115 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 148 f13 129 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 148 f13 137 139 := ⟨by decide +kernel⟩
theorem h17 : Cut 148 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c14) (cutJoin (checked4 c15) (checked4 c16)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T5 148 thirdMask 140 141 := ⟨by decide +kernel⟩
abbrev f19 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 148 f19 115 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 148 f19 128 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 148 f19 136 141 := ⟨by decide +kernel⟩
theorem h23 : Cut 148 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c20) (cutJoin (checked4 c21) (checked4 c22)))
abbrev f24 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 148 f24 115 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 148 f24 137 142 := ⟨by decide +kernel⟩
theorem h27 : Cut 148 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (checked4 c26))
abbrev f28 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 148 f28 115 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 148 f28 138 143 := ⟨by decide +kernel⟩
theorem h31 : Cut 148 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c29) (checked4 c30))
abbrev f32 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T4 148 f32 115 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 148 f32 133 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 148 f32 142 144 := ⟨by decide +kernel⟩
theorem h36 : Cut 148 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c33) (cutJoin (checked4 c34) (checked4 c35)))
abbrev f37 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 148 f37 115 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 148 f37 139 145 := ⟨by decide +kernel⟩
theorem h40 : Cut 148 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c38) (checked4 c39))
abbrev f41 := descend thirdMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 148 f41 115 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 148 f41 130 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 148 f41 136 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 148 f41 142 146 := ⟨by decide +kernel⟩
theorem h46 : Cut 148 5 146 147 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c42) (checked4 c43)) (cutJoin (checked4 c44) (checked4 c45)))
theorem row : Cut 148 6 147 148 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) h11))) (cutJoin (cutJoin (cutJoin (checked5 c12) h17) (cutJoin (checked5 c18) h23)) (cutJoin (cutJoin h27 h31) (cutJoin h36 (cutJoin h40 h46)))))

end B148C147
theorem full148 : Cut 148 6 (lowerRank 148 7) 148 (descend mask155 148) :=
  (cutJoin (cutJoin (cutJoin B148C138.row B148C139.row) (cutJoin B148C140.row (cutJoin B148C141.row B148C142.row))) (cutJoin (cutJoin B148C143.row B148C144.row) (cutJoin B148C145.row (cutJoin B148C146.row B148C147.row))))
namespace B149C138

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 149 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 149 thirdMask 131 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 149 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 149 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f7 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 149 f7 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 149 f7 133 135 := ⟨by decide +kernel⟩
theorem h10 : Cut 149 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c8) (checked4 c9))
abbrev f11 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 149 f11 112 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 149 f11 134 136 := ⟨by decide +kernel⟩
theorem h14 : Cut 149 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
abbrev f15 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 149 f15 112 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 149 f15 136 137 := ⟨by decide +kernel⟩
theorem h18 : Cut 149 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
theorem row : Cut 149 6 138 139 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin h10 (cutJoin h14 h18))))

end B149C138
namespace B149C139

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 149 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 149 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 149 thirdMask 132 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 149 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 149 thirdMask 135 136 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 149 f8 112 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 149 f8 131 136 := ⟨by decide +kernel⟩
theorem h11 : Cut 149 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T5 149 thirdMask 137 138 := ⟨by decide +kernel⟩
abbrev f13 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 149 f13 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 149 f13 135 138 := ⟨by decide +kernel⟩
theorem h16 : Cut 149 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c14) (checked4 c15))
theorem row : Cut 149 6 139 140 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin (checked5 c4) (checked5 c5)))) (cutJoin (cutJoin (checked5 c6) (checked5 c7)) (cutJoin h11 (cutJoin (checked5 c12) h16))))

end B149C139
namespace B149C140

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 149 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 131
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 149 f4 112 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 149 f4 128 131 := ⟨by decide +kernel⟩
theorem h7 : Cut 149 5 131 132 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 149 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 149 thirdMask 133 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 149 thirdMask 135 136 := ⟨by decide +kernel⟩
abbrev f11 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 149 f11 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 149 f11 135 136 := ⟨by decide +kernel⟩
theorem h14 : Cut 149 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
abbrev f15 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 149 f15 112 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 149 f15 129 137 := ⟨by decide +kernel⟩
theorem h18 : Cut 149 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
abbrev f19 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 149 f19 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 149 f19 135 138 := ⟨by decide +kernel⟩
theorem h22 : Cut 149 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c20) (checked4 c21))
abbrev f23 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 149 f23 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 149 f23 135 139 := ⟨by decide +kernel⟩
theorem h26 : Cut 149 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c24) (checked4 c25))
theorem row : Cut 149 6 140 141 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin h7 (checked5 c8)))) (cutJoin (cutJoin (checked5 c9) (cutJoin (checked5 c10) h14)) (cutJoin h18 (cutJoin h22 h26))))

end B149C140
namespace B149C141

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 149 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 149 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 149 thirdMask 132 133 := ⟨by decide +kernel⟩
abbrev f6 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 149 f6 112 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 149 f6 130 133 := ⟨by decide +kernel⟩
theorem h9 : Cut 149 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c7) (checked4 c8))
abbrev f10 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 149 f10 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 149 f10 133 134 := ⟨by decide +kernel⟩
theorem h13 : Cut 149 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c11) (checked4 c12))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T5 149 thirdMask 135 136 := ⟨by decide +kernel⟩
abbrev f15 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 149 f15 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 149 f15 133 136 := ⟨by decide +kernel⟩
theorem h18 : Cut 149 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T5 149 thirdMask 137 138 := ⟨by decide +kernel⟩
abbrev f20 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 149 f20 112 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 149 f20 131 138 := ⟨by decide +kernel⟩
theorem h23 : Cut 149 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c21) (checked4 c22))
abbrev f24 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 149 f24 112 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 149 f24 137 139 := ⟨by decide +kernel⟩
theorem h27 : Cut 149 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (checked4 c26))
abbrev f28 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 149 f28 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 149 f28 133 140 := ⟨by decide +kernel⟩
theorem h31 : Cut 149 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c29) (checked4 c30))
theorem row : Cut 149 6 141 142 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (checked5 c4) (cutJoin (checked5 c5) h9))) (cutJoin (cutJoin h13 (cutJoin (checked5 c14) h18)) (cutJoin (cutJoin (checked5 c19) h23) (cutJoin h27 h31))))

end B149C141
namespace B149C142

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 129 := ⟨by decide +kernel⟩
abbrev f2 := descend thirdMask 129
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T4 149 f2 112 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T4 149 f2 128 129 := ⟨by decide +kernel⟩
theorem h5 : Cut 149 5 129 130 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c3) (checked4 c4))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 149 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 149 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 149 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 149 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f11 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 149 f11 112 126 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 149 f11 126 135 := ⟨by decide +kernel⟩
theorem h14 : Cut 149 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T5 149 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f16 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 149 f16 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 149 f16 135 137 := ⟨by decide +kernel⟩
theorem h19 : Cut 149 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (checked4 c18))
abbrev f20 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 149 f20 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 149 f20 135 138 := ⟨by decide +kernel⟩
theorem h23 : Cut 149 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c21) (checked4 c22))
abbrev f24 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 149 f24 112 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 149 f24 131 139 := ⟨by decide +kernel⟩
theorem h27 : Cut 149 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (checked4 c26))
abbrev f28 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 149 f28 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 149 f28 135 140 := ⟨by decide +kernel⟩
theorem h31 : Cut 149 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c29) (checked4 c30))
abbrev f32 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T4 149 f32 112 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 149 f32 131 141 := ⟨by decide +kernel⟩
theorem h35 : Cut 149 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c33) (checked4 c34))
theorem row : Cut 149 6 142 143 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin h5 (checked5 c6))) (cutJoin (cutJoin (checked5 c7) (checked5 c8)) (cutJoin (checked5 c9) (checked5 c10)))) (cutJoin (cutJoin h14 (cutJoin (checked5 c15) h19)) (cutJoin (cutJoin h23 h27) (cutJoin h31 h35))))

end B149C142
namespace B149C143

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 143
abbrev f1 := descend thirdMask 128
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T4 149 f1 112 126 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T4 149 f1 126 128 := ⟨by decide +kernel⟩
theorem h4 : Cut 149 5 128 129 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c2) (checked4 c3))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 149 thirdMask 129 130 := ⟨by decide +kernel⟩
abbrev f6 := descend thirdMask 130
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 149 f6 112 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 149 f6 128 130 := ⟨by decide +kernel⟩
theorem h9 : Cut 149 5 130 131 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c7) (checked4 c8))
abbrev f10 := descend thirdMask 131
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 149 f10 112 118 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 149 f10 118 126 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 149 f10 126 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 149 f10 130 131 := ⟨by decide +kernel⟩
theorem h15 : Cut 149 5 131 132 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c11) (checked4 c12)) (cutJoin (checked4 c13) (checked4 c14)))
abbrev f16 := descend thirdMask 132
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 149 f16 112 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 149 f16 127 132 := ⟨by decide +kernel⟩
theorem h19 : Cut 149 5 132 133 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (checked4 c18))
abbrev f20 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 149 f20 112 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 149 f20 130 133 := ⟨by decide +kernel⟩
theorem h23 : Cut 149 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c21) (checked4 c22))
abbrev f24 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 149 f24 112 126 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 149 f24 126 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 149 f24 132 134 := ⟨by decide +kernel⟩
theorem h28 : Cut 149 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (cutJoin (checked4 c26) (checked4 c27)))
abbrev f29 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 149 f29 112 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 149 f29 128 135 := ⟨by decide +kernel⟩
theorem h32 : Cut 149 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (checked4 c31))
abbrev f33 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 149 f33 112 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 149 f33 127 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 149 f33 134 136 := ⟨by decide +kernel⟩
theorem h37 : Cut 149 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c34) (cutJoin (checked4 c35) (checked4 c36)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T5 149 thirdMask 137 138 := ⟨by decide +kernel⟩
abbrev f39 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 149 f39 112 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 149 f39 127 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 149 f39 133 138 := ⟨by decide +kernel⟩
theorem h43 : Cut 149 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c40) (cutJoin (checked4 c41) (checked4 c42)))
abbrev f44 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 149 f44 112 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 149 f44 129 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c47 : T4 149 f44 136 139 := ⟨by decide +kernel⟩
theorem h48 : Cut 149 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c45) (cutJoin (checked4 c46) (checked4 c47)))
abbrev f49 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c50 : T4 149 f49 112 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c51 : T4 149 f49 124 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c52 : T4 149 f49 131 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c53 : T4 149 f49 133 140 := ⟨by decide +kernel⟩
theorem h54 : Cut 149 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c50) (checked4 c51)) (cutJoin (checked4 c52) (checked4 c53)))
abbrev f55 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c56 : T4 149 f55 112 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c57 : T4 149 f55 128 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c58 : T4 149 f55 138 141 := ⟨by decide +kernel⟩
theorem h59 : Cut 149 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c56) (cutJoin (checked4 c57) (checked4 c58)))
abbrev f60 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c61 : T4 149 f60 112 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c62 : T4 149 f60 127 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c63 : T4 149 f60 135 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c64 : T4 149 f60 141 142 := ⟨by decide +kernel⟩
theorem h65 : Cut 149 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c61) (checked4 c62)) (cutJoin (checked4 c63) (checked4 c64)))
theorem row : Cut 149 6 143 144 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin h4 (cutJoin (checked5 c5) h9)) (cutJoin (cutJoin h15 h19) (cutJoin h23 h28))) (cutJoin (cutJoin (cutJoin h32 h37) (cutJoin (checked5 c38) h43)) (cutJoin (cutJoin h48 h54) (cutJoin h59 h65))))

end B149C143
namespace B149C144

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 149 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 149 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 149 thirdMask 132 133 := ⟨by decide +kernel⟩
abbrev f6 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 149 f6 112 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 149 f6 125 133 := ⟨by decide +kernel⟩
theorem h9 : Cut 149 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c7) (checked4 c8))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 149 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f11 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 149 f11 112 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 149 f11 134 135 := ⟨by decide +kernel⟩
theorem h14 : Cut 149 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
abbrev f15 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 149 f15 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 149 f15 133 136 := ⟨by decide +kernel⟩
theorem h18 : Cut 149 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
abbrev f19 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 149 f19 112 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 149 f19 136 137 := ⟨by decide +kernel⟩
theorem h22 : Cut 149 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c20) (checked4 c21))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T5 149 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f24 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 149 f24 112 126 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 149 f24 126 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 149 f24 135 139 := ⟨by decide +kernel⟩
theorem h28 : Cut 149 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (cutJoin (checked4 c26) (checked4 c27)))
abbrev f29 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 149 f29 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 149 f29 133 140 := ⟨by decide +kernel⟩
theorem h32 : Cut 149 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (checked4 c31))
abbrev f33 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 149 f33 112 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 149 f33 132 141 := ⟨by decide +kernel⟩
theorem h36 : Cut 149 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c34) (checked4 c35))
abbrev f37 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 149 f37 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 149 f37 133 142 := ⟨by decide +kernel⟩
theorem h40 : Cut 149 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c38) (checked4 c39))
abbrev f41 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 149 f41 112 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 149 f41 127 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 149 f41 134 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 149 f41 141 143 := ⟨by decide +kernel⟩
theorem h46 : Cut 149 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c42) (checked4 c43)) (cutJoin (checked4 c44) (checked4 c45)))
theorem row : Cut 149 6 144 145 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) h9) (cutJoin (checked5 c10) h14))) (cutJoin (cutJoin (cutJoin h18 h22) (cutJoin (checked5 c23) h28)) (cutJoin (cutJoin h32 h36) (cutJoin h40 h46))))

end B149C144
namespace B149C145

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 149 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 149 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 149 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 149 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 149 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 149 f8 112 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 149 f8 128 135 := ⟨by decide +kernel⟩
theorem h11 : Cut 149 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
abbrev f12 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 149 f12 112 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 149 f12 134 136 := ⟨by decide +kernel⟩
theorem h15 : Cut 149 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T5 149 thirdMask 137 138 := ⟨by decide +kernel⟩
abbrev f17 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 149 f17 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 149 f17 133 138 := ⟨by decide +kernel⟩
theorem h20 : Cut 149 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T5 149 thirdMask 139 140 := ⟨by decide +kernel⟩
abbrev f22 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 149 f22 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 149 f22 135 140 := ⟨by decide +kernel⟩
theorem h25 : Cut 149 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c23) (checked4 c24))
abbrev f26 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 149 f26 112 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 149 f26 129 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 149 f26 140 141 := ⟨by decide +kernel⟩
theorem h30 : Cut 149 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c27) (cutJoin (checked4 c28) (checked4 c29)))
abbrev f31 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T4 149 f31 112 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T4 149 f31 131 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 149 f31 141 142 := ⟨by decide +kernel⟩
theorem h35 : Cut 149 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c32) (cutJoin (checked4 c33) (checked4 c34)))
abbrev f36 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c37 : T4 149 f36 112 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 149 f36 130 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 149 f36 140 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 149 f36 141 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 149 f36 142 143 := ⟨by decide +kernel⟩
theorem h42 : Cut 149 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c37) (checked4 c38)) (cutJoin (checked4 c39) (cutJoin (checked4 c40) (checked4 c41))))
abbrev f43 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 149 f43 112 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 149 f43 132 143 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 149 f43 143 144 := ⟨by decide +kernel⟩
theorem h47 : Cut 149 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c44) (cutJoin (checked4 c45) (checked4 c46)))
theorem row : Cut 149 6 145 146 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) h11))) (cutJoin (cutJoin (cutJoin h15 (checked5 c16)) (cutJoin h20 (checked5 c21))) (cutJoin (cutJoin h25 h30) (cutJoin h35 (cutJoin h42 h47)))))

end B149C145
namespace B149C146

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 149 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 149 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 149 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 149 thirdMask 134 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 149 thirdMask 135 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 149 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f9 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 149 f9 112 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 149 f9 125 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 149 f9 136 137 := ⟨by decide +kernel⟩
theorem h13 : Cut 149 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c10) (cutJoin (checked4 c11) (checked4 c12)))
abbrev f14 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 149 f14 112 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 149 f14 136 138 := ⟨by decide +kernel⟩
theorem h17 : Cut 149 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c15) (checked4 c16))
abbrev f18 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 149 f18 112 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 149 f18 137 139 := ⟨by decide +kernel⟩
theorem h21 : Cut 149 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c19) (checked4 c20))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T5 149 thirdMask 140 141 := ⟨by decide +kernel⟩
abbrev f23 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 149 f23 112 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 149 f23 136 141 := ⟨by decide +kernel⟩
theorem h26 : Cut 149 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c24) (checked4 c25))
abbrev f27 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 149 f27 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 149 f27 135 142 := ⟨by decide +kernel⟩
theorem h30 : Cut 149 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c28) (checked4 c29))
abbrev f31 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T4 149 f31 112 120 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T4 149 f31 120 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 149 f31 124 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 149 f31 127 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 149 f31 129 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c37 : T4 149 f31 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 149 f31 132 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 149 f31 136 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 149 f31 139 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 149 f31 142 143 := ⟨by decide +kernel⟩
theorem h42 : Cut 149 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked4 c32) (checked4 c33)) (cutJoin (checked4 c34) (cutJoin (checked4 c35) (checked4 c36)))) (cutJoin (cutJoin (checked4 c37) (checked4 c38)) (cutJoin (checked4 c39) (cutJoin (checked4 c40) (checked4 c41)))))
abbrev f43 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 149 f43 112 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 149 f43 136 144 := ⟨by decide +kernel⟩
theorem h46 : Cut 149 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c44) (checked4 c45))
abbrev f47 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c48 : T4 149 f47 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c49 : T4 149 f47 135 144 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c50 : T4 149 f47 144 145 := ⟨by decide +kernel⟩
theorem h51 : Cut 149 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c48) (cutJoin (checked4 c49) (checked4 c50)))
theorem row : Cut 149 6 146 147 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) (checked5 c8)))) (cutJoin (cutJoin (cutJoin h13 h17) (cutJoin h21 (checked5 c22))) (cutJoin (cutJoin h26 h30) (cutJoin h42 (cutJoin h46 h51)))))

end B149C146
namespace B149C147

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 147
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 149 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 149 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 149 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 149 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 149 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 149 f8 112 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 149 f8 132 135 := ⟨by decide +kernel⟩
theorem h11 : Cut 149 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
abbrev f12 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 149 f12 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 149 f12 133 136 := ⟨by decide +kernel⟩
theorem h15 : Cut 149 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T5 149 thirdMask 137 138 := ⟨by decide +kernel⟩
abbrev f17 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 149 f17 112 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 149 f17 134 138 := ⟨by decide +kernel⟩
theorem h20 : Cut 149 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
abbrev f21 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 149 f21 112 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 149 f21 127 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 149 f21 136 139 := ⟨by decide +kernel⟩
theorem h25 : Cut 149 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (cutJoin (checked4 c23) (checked4 c24)))
abbrev f26 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 149 f26 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 149 f26 133 140 := ⟨by decide +kernel⟩
theorem h29 : Cut 149 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c27) (checked4 c28))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T5 149 thirdMask 141 142 := ⟨by decide +kernel⟩
abbrev f31 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T4 149 f31 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T4 149 f31 135 142 := ⟨by decide +kernel⟩
theorem h34 : Cut 149 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c32) (checked4 c33))
abbrev f35 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 149 f35 112 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c37 : T4 149 f35 131 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 149 f35 139 143 := ⟨by decide +kernel⟩
theorem h39 : Cut 149 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c36) (cutJoin (checked4 c37) (checked4 c38)))
abbrev f40 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 149 f40 112 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 149 f40 132 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 149 f40 140 144 := ⟨by decide +kernel⟩
theorem h44 : Cut 149 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c41) (cutJoin (checked4 c42) (checked4 c43)))
abbrev f45 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 149 f45 112 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c47 : T4 149 f45 128 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c48 : T4 149 f45 135 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c49 : T4 149 f45 142 145 := ⟨by decide +kernel⟩
theorem h50 : Cut 149 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c46) (checked4 c47)) (cutJoin (checked4 c48) (checked4 c49)))
abbrev f51 := descend thirdMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c52 : T4 149 f51 112 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c53 : T4 149 f51 136 145 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c54 : T4 149 f51 145 146 := ⟨by decide +kernel⟩
theorem h55 : Cut 149 5 146 147 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c52) (cutJoin (checked4 c53) (checked4 c54)))
theorem row : Cut 149 6 147 148 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) (cutJoin h11 h15)))) (cutJoin (cutJoin (cutJoin (checked5 c16) h20) (cutJoin h25 (cutJoin h29 (checked5 c30)))) (cutJoin (cutJoin h34 h39) (cutJoin h44 (cutJoin h50 h55)))))

end B149C147
namespace B149C148

abbrev secondMask := descend mask155 149
abbrev thirdMask := descend secondMask 148
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 149 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 149 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 149 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 149 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 149 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 149 thirdMask 133 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 149 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 149 f8 112 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 149 f8 132 135 := ⟨by decide +kernel⟩
theorem h11 : Cut 149 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
abbrev f12 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 149 f12 112 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 149 f12 131 136 := ⟨by decide +kernel⟩
theorem h15 : Cut 149 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
abbrev f16 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 149 f16 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 149 f16 135 137 := ⟨by decide +kernel⟩
theorem h19 : Cut 149 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (checked4 c18))
abbrev f20 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 149 f20 112 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 149 f20 133 138 := ⟨by decide +kernel⟩
theorem h23 : Cut 149 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c21) (checked4 c22))
abbrev f24 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 149 f24 112 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 149 f24 134 139 := ⟨by decide +kernel⟩
theorem h27 : Cut 149 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (checked4 c26))
abbrev f28 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 149 f28 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 149 f28 135 140 := ⟨by decide +kernel⟩
theorem h31 : Cut 149 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c29) (checked4 c30))
abbrev f32 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T4 149 f32 112 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 149 f32 127 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 149 f32 133 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 149 f32 139 141 := ⟨by decide +kernel⟩
theorem h37 : Cut 149 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c33) (checked4 c34)) (cutJoin (checked4 c35) (checked4 c36)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T5 149 thirdMask 142 143 := ⟨by decide +kernel⟩
abbrev f39 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 149 f39 112 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 149 f39 128 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 149 f39 134 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 149 f39 140 143 := ⟨by decide +kernel⟩
theorem h44 : Cut 149 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c40) (checked4 c41)) (cutJoin (checked4 c42) (checked4 c43)))
abbrev f45 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 149 f45 112 135 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c47 : T4 149 f45 135 144 := ⟨by decide +kernel⟩
theorem h48 : Cut 149 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c46) (checked4 c47))
abbrev f49 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c50 : T4 149 f49 112 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c51 : T4 149 f49 132 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c52 : T4 149 f49 141 145 := ⟨by decide +kernel⟩
theorem h53 : Cut 149 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c50) (cutJoin (checked4 c51) (checked4 c52)))
abbrev f54 := descend thirdMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c55 : T4 149 f54 112 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c56 : T4 149 f54 136 144 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c57 : T4 149 f54 144 146 := ⟨by decide +kernel⟩
theorem h58 : Cut 149 5 146 147 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c55) (cutJoin (checked4 c56) (checked4 c57)))
abbrev f59 := descend thirdMask 147
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c60 : T4 149 f59 112 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c61 : T4 149 f59 127 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c62 : T4 149 f59 134 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c63 : T4 149 f59 139 144 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c64 : T4 149 f59 144 147 := ⟨by decide +kernel⟩
theorem h65 : Cut 149 5 147 148 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c60) (checked4 c61)) (cutJoin (checked4 c62) (cutJoin (checked4 c63) (checked4 c64))))
theorem row : Cut 149 6 148 149 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin (checked5 c4) (checked5 c5)))) (cutJoin (cutJoin (checked5 c6) (checked5 c7)) (cutJoin h11 (cutJoin h15 h19)))) (cutJoin (cutJoin (cutJoin h23 h27) (cutJoin h31 (cutJoin h37 (checked5 c38)))) (cutJoin (cutJoin h44 h48) (cutJoin h53 (cutJoin h58 h65)))))

end B149C148
theorem full149 : Cut 149 6 (lowerRank 149 7) 149 (descend mask155 149) :=
  (cutJoin (cutJoin (cutJoin B149C138.row B149C139.row) (cutJoin B149C140.row (cutJoin B149C141.row B149C142.row))) (cutJoin (cutJoin B149C143.row (cutJoin B149C144.row B149C145.row)) (cutJoin B149C146.row (cutJoin B149C147.row B149C148.row))))
namespace B150C138

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
abbrev f6 := descend thirdMask 131
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 150 f6 110 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 150 f6 129 131 := ⟨by decide +kernel⟩
theorem h9 : Cut 150 5 131 132 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c7) (checked4 c8))
abbrev f10 := descend thirdMask 132
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 150 f10 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 150 f10 131 132 := ⟨by decide +kernel⟩
theorem h13 : Cut 150 5 132 133 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c11) (checked4 c12))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T5 150 thirdMask 133 134 := ⟨by decide +kernel⟩
abbrev f15 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 150 f15 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 150 f15 131 134 := ⟨by decide +kernel⟩
theorem h18 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
abbrev f19 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 150 f19 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 150 f19 132 135 := ⟨by decide +kernel⟩
theorem h22 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c20) (checked4 c21))
abbrev f23 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 150 f23 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 150 f23 132 136 := ⟨by decide +kernel⟩
theorem h26 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c24) (checked4 c25))
abbrev f27 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 150 f27 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 150 f27 131 137 := ⟨by decide +kernel⟩
theorem h30 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c28) (checked4 c29))
theorem row : Cut 150 6 138 139 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (checked5 c4) (cutJoin (checked5 c5) h9))) (cutJoin (cutJoin h13 (cutJoin (checked5 c14) h18)) (cutJoin h22 (cutJoin h26 h30))))

end B150C138
namespace B150C139

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
abbrev f3 := descend thirdMask 128
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T4 150 f3 110 126 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 150 f3 126 128 := ⟨by decide +kernel⟩
theorem h6 : Cut 150 5 128 129 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c4) (checked4 c5))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 150 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 150 thirdMask 132 133 := ⟨by decide +kernel⟩
abbrev f11 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 150 f11 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 150 f11 131 133 := ⟨by decide +kernel⟩
theorem h14 : Cut 150 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T5 150 thirdMask 134 135 := ⟨by decide +kernel⟩
abbrev f16 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 150 f16 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 150 f16 131 135 := ⟨by decide +kernel⟩
theorem h19 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (checked4 c18))
abbrev f20 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 150 f20 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 150 f20 132 136 := ⟨by decide +kernel⟩
theorem h23 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c21) (checked4 c22))
abbrev f24 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 150 f24 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 150 f24 131 137 := ⟨by decide +kernel⟩
theorem h27 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (checked4 c26))
abbrev f28 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 150 f28 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 150 f28 132 138 := ⟨by decide +kernel⟩
theorem h31 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c29) (checked4 c30))
theorem row : Cut 150 6 139 140 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) h6)) (cutJoin (checked5 c7) (cutJoin (checked5 c8) (checked5 c9)))) (cutJoin (cutJoin (checked5 c10) (cutJoin h14 (checked5 c15))) (cutJoin (cutJoin h19 h23) (cutJoin h27 h31))))

end B150C139
namespace B150C140

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
abbrev f5 := descend thirdMask 130
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 150 f5 110 123 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 150 f5 123 130 := ⟨by decide +kernel⟩
theorem h8 : Cut 150 5 130 131 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c6) (checked4 c7))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 150 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 150 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T5 150 thirdMask 133 134 := ⟨by decide +kernel⟩
abbrev f12 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 150 f12 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 150 f12 132 134 := ⟨by decide +kernel⟩
theorem h15 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T5 150 thirdMask 135 136 := ⟨by decide +kernel⟩
abbrev f17 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 150 f17 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 150 f17 132 136 := ⟨by decide +kernel⟩
theorem h20 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
abbrev f21 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 150 f21 110 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 150 f21 134 137 := ⟨by decide +kernel⟩
theorem h24 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (checked4 c23))
abbrev f25 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 150 f25 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 150 f25 132 138 := ⟨by decide +kernel⟩
theorem h28 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c26) (checked4 c27))
abbrev f29 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 150 f29 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 150 f29 133 139 := ⟨by decide +kernel⟩
theorem h32 : Cut 150 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (checked4 c31))
theorem row : Cut 150 6 140 141 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (cutJoin (checked5 c4) h8) (cutJoin (checked5 c9) (checked5 c10)))) (cutJoin (cutJoin (checked5 c11) (cutJoin h15 (checked5 c16))) (cutJoin (cutJoin h20 h24) (cutJoin h28 h32))))

end B150C140
namespace B150C141

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
abbrev f6 := descend thirdMask 131
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 150 f6 110 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 150 f6 130 131 := ⟨by decide +kernel⟩
theorem h9 : Cut 150 5 131 132 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c7) (checked4 c8))
abbrev f10 := descend thirdMask 132
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 150 f10 110 126 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 150 f10 126 132 := ⟨by decide +kernel⟩
theorem h13 : Cut 150 5 132 133 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c11) (checked4 c12))
abbrev f14 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 150 f14 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 150 f14 132 133 := ⟨by decide +kernel⟩
theorem h17 : Cut 150 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c15) (checked4 c16))
abbrev f18 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 150 f18 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 150 f18 132 134 := ⟨by decide +kernel⟩
theorem h21 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c19) (checked4 c20))
abbrev f22 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 150 f22 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 150 f22 132 135 := ⟨by decide +kernel⟩
theorem h25 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c23) (checked4 c24))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T5 150 thirdMask 136 137 := ⟨by decide +kernel⟩
abbrev f27 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 150 f27 110 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 150 f27 130 137 := ⟨by decide +kernel⟩
theorem h30 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c28) (checked4 c29))
abbrev f31 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T4 150 f31 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T4 150 f31 132 138 := ⟨by decide +kernel⟩
theorem h34 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c32) (checked4 c33))
abbrev f35 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 150 f35 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c37 : T4 150 f35 132 139 := ⟨by decide +kernel⟩
theorem h38 : Cut 150 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c36) (checked4 c37))
abbrev f39 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 150 f39 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 150 f39 133 140 := ⟨by decide +kernel⟩
theorem h42 : Cut 150 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c40) (checked4 c41))
theorem row : Cut 150 6 141 142 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked5 c1) (cutJoin (checked5 c2) (checked5 c3))) (cutJoin (cutJoin (checked5 c4) (checked5 c5)) (cutJoin h9 h13))) (cutJoin (cutJoin (cutJoin h17 h21) (cutJoin h25 (checked5 c26))) (cutJoin (cutJoin h30 h34) (cutJoin h38 h42))))

end B150C141
namespace B150C142

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
abbrev f4 := descend thirdMask 129
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T4 150 f4 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 150 f4 125 129 := ⟨by decide +kernel⟩
theorem h7 : Cut 150 5 129 130 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c5) (checked4 c6))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T5 150 thirdMask 131 132 := ⟨by decide +kernel⟩
abbrev f10 := descend thirdMask 132
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 150 f10 110 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 150 f10 129 132 := ⟨by decide +kernel⟩
theorem h13 : Cut 150 5 132 133 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c11) (checked4 c12))
abbrev f14 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 150 f14 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 150 f14 132 133 := ⟨by decide +kernel⟩
theorem h17 : Cut 150 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c15) (checked4 c16))
abbrev f18 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 150 f18 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 150 f18 124 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 150 f18 133 134 := ⟨by decide +kernel⟩
theorem h22 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c19) (cutJoin (checked4 c20) (checked4 c21)))
abbrev f23 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 150 f23 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 150 f23 132 135 := ⟨by decide +kernel⟩
theorem h26 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c24) (checked4 c25))
abbrev f27 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c28 : T4 150 f27 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 150 f27 132 136 := ⟨by decide +kernel⟩
theorem h30 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c28) (checked4 c29))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T5 150 thirdMask 137 138 := ⟨by decide +kernel⟩
abbrev f32 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T4 150 f32 110 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 150 f32 134 138 := ⟨by decide +kernel⟩
theorem h35 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c33) (checked4 c34))
abbrev f36 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c37 : T4 150 f36 110 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 150 f36 129 139 := ⟨by decide +kernel⟩
theorem h39 : Cut 150 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c37) (checked4 c38))
abbrev f40 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 150 f40 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 150 f40 133 140 := ⟨by decide +kernel⟩
theorem h43 : Cut 150 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c41) (checked4 c42))
abbrev f44 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 150 f44 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 150 f44 132 141 := ⟨by decide +kernel⟩
theorem h47 : Cut 150 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c45) (checked4 c46))
theorem row : Cut 150 6 142 143 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) h7)) (cutJoin (cutJoin (checked5 c8) (checked5 c9)) (cutJoin h13 h17))) (cutJoin (cutJoin (cutJoin h22 h26) (cutJoin h30 (checked5 c31))) (cutJoin (cutJoin h35 h39) (cutJoin h43 h47))))

end B150C142
namespace B150C143

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
abbrev f6 := descend thirdMask 131
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 150 f6 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 150 f6 125 131 := ⟨by decide +kernel⟩
theorem h9 : Cut 150 5 131 132 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c7) (checked4 c8))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T5 150 thirdMask 132 133 := ⟨by decide +kernel⟩
abbrev f11 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c12 : T4 150 f11 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 150 f11 131 133 := ⟨by decide +kernel⟩
theorem h14 : Cut 150 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c12) (checked4 c13))
abbrev f15 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c16 : T4 150 f15 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 150 f15 132 134 := ⟨by decide +kernel⟩
theorem h18 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c16) (checked4 c17))
abbrev f19 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c20 : T4 150 f19 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 150 f19 132 135 := ⟨by decide +kernel⟩
theorem h22 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c20) (checked4 c21))
abbrev f23 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c24 : T4 150 f23 110 122 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 150 f23 122 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 150 f23 132 136 := ⟨by decide +kernel⟩
theorem h27 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c24) (cutJoin (checked4 c25) (checked4 c26)))
abbrev f28 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 150 f28 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 150 f28 133 137 := ⟨by decide +kernel⟩
theorem h31 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c29) (checked4 c30))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T5 150 thirdMask 138 139 := ⟨by decide +kernel⟩
abbrev f33 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 150 f33 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 150 f33 131 139 := ⟨by decide +kernel⟩
theorem h36 : Cut 150 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c34) (checked4 c35))
abbrev f37 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 150 f37 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 150 f37 132 140 := ⟨by decide +kernel⟩
theorem h40 : Cut 150 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c38) (checked4 c39))
abbrev f41 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 150 f41 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 150 f41 131 141 := ⟨by decide +kernel⟩
theorem h44 : Cut 150 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c42) (checked4 c43))
abbrev f45 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 150 f45 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c47 : T4 150 f45 133 142 := ⟨by decide +kernel⟩
theorem h48 : Cut 150 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c46) (checked4 c47))
theorem row : Cut 150 6 143 144 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) h9) (cutJoin (checked5 c10) h14))) (cutJoin (cutJoin (cutJoin h18 h22) (cutJoin h27 h31)) (cutJoin (cutJoin (checked5 c32) h36) (cutJoin h40 (cutJoin h44 h48)))))

end B150C143
namespace B150C144

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 150 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 150 thirdMask 132 133 := ⟨by decide +kernel⟩
abbrev f8 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 150 f8 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 150 f8 124 133 := ⟨by decide +kernel⟩
theorem h11 : Cut 150 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c9) (checked4 c10))
abbrev f12 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 150 f12 110 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 150 f12 130 134 := ⟨by decide +kernel⟩
theorem h15 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
abbrev f16 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 150 f16 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 150 f16 133 135 := ⟨by decide +kernel⟩
theorem h19 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (checked4 c18))
abbrev f20 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 150 f20 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 150 f20 133 136 := ⟨by decide +kernel⟩
theorem h23 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c21) (checked4 c22))
abbrev f24 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 150 f24 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 150 f24 133 137 := ⟨by decide +kernel⟩
theorem h27 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (checked4 c26))
abbrev f28 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c29 : T4 150 f28 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 150 f28 124 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 150 f28 134 138 := ⟨by decide +kernel⟩
theorem h32 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c29) (cutJoin (checked4 c30) (checked4 c31)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c33 : T5 150 thirdMask 139 140 := ⟨by decide +kernel⟩
abbrev f34 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 150 f34 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 150 f34 132 140 := ⟨by decide +kernel⟩
theorem h37 : Cut 150 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c35) (checked4 c36))
abbrev f38 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 150 f38 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 150 f38 133 141 := ⟨by decide +kernel⟩
theorem h41 : Cut 150 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c39) (checked4 c40))
abbrev f42 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 150 f42 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 150 f42 132 142 := ⟨by decide +kernel⟩
theorem h45 : Cut 150 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c43) (checked4 c44))
abbrev f46 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c47 : T4 150 f46 110 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c48 : T4 150 f46 130 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c49 : T4 150 f46 141 143 := ⟨by decide +kernel⟩
theorem h50 : Cut 150 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c47) (cutJoin (checked4 c48) (checked4 c49)))
theorem row : Cut 150 6 144 145 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (checked5 c4))) (cutJoin (cutJoin (checked5 c5) (checked5 c6)) (cutJoin (checked5 c7) (cutJoin h11 h15)))) (cutJoin (cutJoin (cutJoin h19 h23) (cutJoin h27 h32)) (cutJoin (cutJoin (checked5 c33) h37) (cutJoin h41 (cutJoin h45 h50)))))

end B150C144
namespace B150C145

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 145
abbrev f1 := descend thirdMask 126
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T4 150 f1 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T4 150 f1 125 126 := ⟨by decide +kernel⟩
theorem h4 : Cut 150 5 126 127 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c2) (checked4 c3))
abbrev f5 := descend thirdMask 127
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T4 150 f5 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T4 150 f5 125 127 := ⟨by decide +kernel⟩
theorem h8 : Cut 150 5 127 128 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c6) (checked4 c7))
abbrev f9 := descend thirdMask 128
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 150 f9 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 150 f9 125 128 := ⟨by decide +kernel⟩
theorem h12 : Cut 150 5 128 129 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c10) (checked4 c11))
abbrev f13 := descend thirdMask 129
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 150 f13 110 123 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 150 f13 123 129 := ⟨by decide +kernel⟩
theorem h16 : Cut 150 5 129 130 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c14) (checked4 c15))
abbrev f17 := descend thirdMask 130
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 150 f17 110 121 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 150 f17 121 130 := ⟨by decide +kernel⟩
theorem h20 : Cut 150 5 130 131 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
abbrev f21 := descend thirdMask 131
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 150 f21 110 123 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 150 f21 123 131 := ⟨by decide +kernel⟩
theorem h24 : Cut 150 5 131 132 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (checked4 c23))
abbrev f25 := descend thirdMask 132
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 150 f25 110 123 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 150 f25 123 132 := ⟨by decide +kernel⟩
theorem h28 : Cut 150 5 132 133 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c26) (checked4 c27))
abbrev f29 := descend thirdMask 133
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 150 f29 110 122 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 150 f29 122 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T4 150 f29 132 133 := ⟨by decide +kernel⟩
theorem h33 : Cut 150 5 133 134 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (cutJoin (checked4 c31) (checked4 c32)))
abbrev f34 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 150 f34 110 122 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 150 f34 122 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c37 : T4 150 f34 131 134 := ⟨by decide +kernel⟩
theorem h38 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c35) (cutJoin (checked4 c36) (checked4 c37)))
abbrev f39 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 150 f39 110 115 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 150 f39 115 119 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 150 f39 119 121 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 150 f39 121 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 150 f39 124 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 150 f39 128 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 150 f39 132 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c47 : T4 150 f39 134 135 := ⟨by decide +kernel⟩
theorem h48 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (checked4 c40) (checked4 c41)) (cutJoin (checked4 c42) (checked4 c43))) (cutJoin (cutJoin (checked4 c44) (checked4 c45)) (cutJoin (checked4 c46) (checked4 c47))))
abbrev f49 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c50 : T4 150 f49 110 122 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c51 : T4 150 f49 122 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c52 : T4 150 f49 130 136 := ⟨by decide +kernel⟩
theorem h53 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c50) (cutJoin (checked4 c51) (checked4 c52)))
abbrev f54 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c55 : T4 150 f54 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c56 : T4 150 f54 124 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c57 : T4 150 f54 133 137 := ⟨by decide +kernel⟩
theorem h58 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c55) (cutJoin (checked4 c56) (checked4 c57)))
abbrev f59 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c60 : T4 150 f59 110 123 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c61 : T4 150 f59 123 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c62 : T4 150 f59 131 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c63 : T4 150 f59 136 138 := ⟨by decide +kernel⟩
theorem h64 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c60) (checked4 c61)) (cutJoin (checked4 c62) (checked4 c63)))
abbrev f65 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c66 : T4 150 f65 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c67 : T4 150 f65 124 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c68 : T4 150 f65 132 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c69 : T4 150 f65 137 139 := ⟨by decide +kernel⟩
theorem h70 : Cut 150 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c66) (checked4 c67)) (cutJoin (checked4 c68) (checked4 c69)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c71 : T5 150 thirdMask 140 141 := ⟨by decide +kernel⟩
abbrev f72 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c73 : T4 150 f72 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c74 : T4 150 f72 125 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c75 : T4 150 f72 132 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c76 : T4 150 f72 137 141 := ⟨by decide +kernel⟩
theorem h77 : Cut 150 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c73) (checked4 c74)) (cutJoin (checked4 c75) (checked4 c76)))
abbrev f78 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c79 : T4 150 f78 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c80 : T4 150 f78 124 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c81 : T4 150 f78 131 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c82 : T4 150 f78 136 142 := ⟨by decide +kernel⟩
theorem h83 : Cut 150 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c79) (checked4 c80)) (cutJoin (checked4 c81) (checked4 c82)))
abbrev f84 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c85 : T4 150 f84 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c86 : T4 150 f84 125 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c87 : T4 150 f84 132 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c88 : T4 150 f84 137 143 := ⟨by decide +kernel⟩
theorem h89 : Cut 150 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c85) (checked4 c86)) (cutJoin (checked4 c87) (checked4 c88)))
abbrev f90 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c91 : T4 150 f90 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c92 : T4 150 f90 124 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c93 : T4 150 f90 131 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c94 : T4 150 f90 136 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c95 : T4 150 f90 142 144 := ⟨by decide +kernel⟩
theorem h96 : Cut 150 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c91) (checked4 c92)) (cutJoin (checked4 c93) (cutJoin (checked4 c94) (checked4 c95))))
theorem row : Cut 150 6 145 146 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin h4 h8) (cutJoin h12 h16)) (cutJoin (cutJoin h20 h24) (cutJoin h28 (cutJoin h33 h38)))) (cutJoin (cutJoin (cutJoin h48 h53) (cutJoin h58 (cutJoin h64 h70))) (cutJoin (cutJoin (checked5 c71) h77) (cutJoin h83 (cutJoin h89 h96)))))

end B150C145
namespace B150C146

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 150 thirdMask 131 132 := ⟨by decide +kernel⟩
abbrev f7 := descend thirdMask 132
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T4 150 f7 110 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c9 : T4 150 f7 130 132 := ⟨by decide +kernel⟩
theorem h10 : Cut 150 5 132 133 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c8) (checked4 c9))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T5 150 thirdMask 133 134 := ⟨by decide +kernel⟩
abbrev f12 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c13 : T4 150 f12 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 150 f12 132 134 := ⟨by decide +kernel⟩
theorem h15 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c13) (checked4 c14))
abbrev f16 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c17 : T4 150 f16 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 150 f16 132 135 := ⟨by decide +kernel⟩
theorem h19 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c17) (checked4 c18))
abbrev f20 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c21 : T4 150 f20 110 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 150 f20 128 136 := ⟨by decide +kernel⟩
theorem h23 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c21) (checked4 c22))
abbrev f24 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c25 : T4 150 f24 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 150 f24 124 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 150 f24 131 137 := ⟨by decide +kernel⟩
theorem h28 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c25) (cutJoin (checked4 c26) (checked4 c27)))
abbrev f29 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 150 f29 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 150 f29 132 138 := ⟨by decide +kernel⟩
theorem h32 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (checked4 c31))
abbrev f33 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 150 f33 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 150 f33 132 139 := ⟨by decide +kernel⟩
theorem h36 : Cut 150 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c34) (checked4 c35))
abbrev f37 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 150 f37 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 150 f37 132 140 := ⟨by decide +kernel⟩
theorem h40 : Cut 150 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c38) (checked4 c39))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T5 150 thirdMask 141 142 := ⟨by decide +kernel⟩
abbrev f42 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 150 f42 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 150 f42 125 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 150 f42 131 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 150 f42 136 142 := ⟨by decide +kernel⟩
theorem h47 : Cut 150 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c43) (checked4 c44)) (cutJoin (checked4 c45) (checked4 c46)))
abbrev f48 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c49 : T4 150 f48 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c50 : T4 150 f48 132 143 := ⟨by decide +kernel⟩
theorem h51 : Cut 150 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c49) (checked4 c50))
abbrev f52 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c53 : T4 150 f52 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c54 : T4 150 f52 133 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c55 : T4 150 f52 142 144 := ⟨by decide +kernel⟩
theorem h56 : Cut 150 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c53) (cutJoin (checked4 c54) (checked4 c55)))
abbrev f57 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c58 : T4 150 f57 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c59 : T4 150 f57 125 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c60 : T4 150 f57 132 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c61 : T4 150 f57 137 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c62 : T4 150 f57 142 145 := ⟨by decide +kernel⟩
theorem h63 : Cut 150 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c58) (checked4 c59)) (cutJoin (checked4 c60) (cutJoin (checked4 c61) (checked4 c62))))
theorem row : Cut 150 6 146 147 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin (checked5 c4) (checked5 c5)))) (cutJoin (cutJoin (checked5 c6) h10) (cutJoin (checked5 c11) (cutJoin h15 h19)))) (cutJoin (cutJoin (cutJoin h23 h28) (cutJoin h32 (cutJoin h36 h40))) (cutJoin (cutJoin (checked5 c41) h47) (cutJoin h51 (cutJoin h56 h63)))))

end B150C146
namespace B150C147

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 147
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 150 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 150 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 150 thirdMask 133 134 := ⟨by decide +kernel⟩
abbrev f9 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 150 f9 110 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 150 f9 128 134 := ⟨by decide +kernel⟩
theorem h12 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c10) (checked4 c11))
abbrev f13 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 150 f13 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 150 f13 133 135 := ⟨by decide +kernel⟩
theorem h16 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c14) (checked4 c15))
abbrev f17 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 150 f17 110 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 150 f17 134 136 := ⟨by decide +kernel⟩
theorem h20 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
abbrev f21 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 150 f21 110 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 150 f21 128 137 := ⟨by decide +kernel⟩
theorem h24 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (checked4 c23))
abbrev f25 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 150 f25 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 150 f25 131 138 := ⟨by decide +kernel⟩
theorem h28 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c26) (checked4 c27))
abbrev f29 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 150 f29 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 150 f29 124 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c32 : T4 150 f29 130 139 := ⟨by decide +kernel⟩
theorem h33 : Cut 150 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (cutJoin (checked4 c31) (checked4 c32)))
abbrev f34 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 150 f34 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c36 : T4 150 f34 133 140 := ⟨by decide +kernel⟩
theorem h37 : Cut 150 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c35) (checked4 c36))
abbrev f38 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 150 f38 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 150 f38 132 141 := ⟨by decide +kernel⟩
theorem h41 : Cut 150 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c39) (checked4 c40))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T5 150 thirdMask 142 143 := ⟨by decide +kernel⟩
abbrev f43 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 150 f43 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 150 f43 133 143 := ⟨by decide +kernel⟩
theorem h46 : Cut 150 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c44) (checked4 c45))
abbrev f47 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c48 : T4 150 f47 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c49 : T4 150 f47 125 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c50 : T4 150 f47 132 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c51 : T4 150 f47 138 144 := ⟨by decide +kernel⟩
theorem h52 : Cut 150 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c48) (checked4 c49)) (cutJoin (checked4 c50) (checked4 c51)))
abbrev f53 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c54 : T4 150 f53 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c55 : T4 150 f53 125 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c56 : T4 150 f53 132 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c57 : T4 150 f53 136 143 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c58 : T4 150 f53 143 145 := ⟨by decide +kernel⟩
theorem h59 : Cut 150 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c54) (checked4 c55)) (cutJoin (checked4 c56) (cutJoin (checked4 c57) (checked4 c58))))
abbrev f60 := descend thirdMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c61 : T4 150 f60 110 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c62 : T4 150 f60 130 139 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c63 : T4 150 f60 139 145 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c64 : T4 150 f60 145 146 := ⟨by decide +kernel⟩
theorem h65 : Cut 150 5 146 147 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c61) (checked4 c62)) (cutJoin (checked4 c63) (checked4 c64)))
theorem row : Cut 150 6 147 148 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin (checked5 c4) (checked5 c5)))) (cutJoin (cutJoin (checked5 c6) (checked5 c7)) (cutJoin (checked5 c8) (cutJoin h12 h16)))) (cutJoin (cutJoin (cutJoin h20 h24) (cutJoin h28 (cutJoin h33 h37))) (cutJoin (cutJoin h41 (cutJoin (checked5 c42) h46)) (cutJoin h52 (cutJoin h59 h65)))))

end B150C147
namespace B150C148

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 148
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 150 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 150 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 150 thirdMask 133 134 := ⟨by decide +kernel⟩
abbrev f9 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 150 f9 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 150 f9 133 134 := ⟨by decide +kernel⟩
theorem h12 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c10) (checked4 c11))
abbrev f13 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 150 f13 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 150 f13 131 135 := ⟨by decide +kernel⟩
theorem h16 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c14) (checked4 c15))
abbrev f17 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 150 f17 110 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 150 f17 127 136 := ⟨by decide +kernel⟩
theorem h20 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
abbrev f21 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 150 f21 110 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 150 f21 129 137 := ⟨by decide +kernel⟩
theorem h24 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (checked4 c23))
abbrev f25 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 150 f25 110 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 150 f25 128 138 := ⟨by decide +kernel⟩
theorem h28 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c26) (checked4 c27))
abbrev f29 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 150 f29 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 150 f29 133 139 := ⟨by decide +kernel⟩
theorem h32 : Cut 150 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (checked4 c31))
abbrev f33 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 150 f33 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 150 f33 131 140 := ⟨by decide +kernel⟩
theorem h36 : Cut 150 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c34) (checked4 c35))
abbrev f37 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 150 f37 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 150 f37 125 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c40 : T4 150 f37 131 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c41 : T4 150 f37 138 141 := ⟨by decide +kernel⟩
theorem h42 : Cut 150 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c38) (checked4 c39)) (cutJoin (checked4 c40) (checked4 c41)))
abbrev f43 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c44 : T4 150 f43 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c45 : T4 150 f43 131 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 150 f43 141 142 := ⟨by decide +kernel⟩
theorem h47 : Cut 150 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c44) (cutJoin (checked4 c45) (checked4 c46)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c48 : T5 150 thirdMask 143 144 := ⟨by decide +kernel⟩
abbrev f49 := descend thirdMask 144
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c50 : T4 150 f49 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c51 : T4 150 f49 133 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c52 : T4 150 f49 141 144 := ⟨by decide +kernel⟩
theorem h53 : Cut 150 5 144 145 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c50) (cutJoin (checked4 c51) (checked4 c52)))
abbrev f54 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c55 : T4 150 f54 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c56 : T4 150 f54 124 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c57 : T4 150 f54 132 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c58 : T4 150 f54 136 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c59 : T4 150 f54 142 145 := ⟨by decide +kernel⟩
theorem h60 : Cut 150 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c55) (checked4 c56)) (cutJoin (checked4 c57) (cutJoin (checked4 c58) (checked4 c59))))
abbrev f61 := descend thirdMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c62 : T4 150 f61 110 124 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c63 : T4 150 f61 124 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c64 : T4 150 f61 132 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c65 : T4 150 f61 137 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c66 : T4 150 f61 142 145 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c67 : T4 150 f61 145 146 := ⟨by decide +kernel⟩
theorem h68 : Cut 150 5 146 147 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c62) (cutJoin (checked4 c63) (checked4 c64))) (cutJoin (checked4 c65) (cutJoin (checked4 c66) (checked4 c67))))
abbrev f69 := descend thirdMask 147
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c70 : T4 150 f69 110 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c71 : T4 150 f69 136 146 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c72 : T4 150 f69 146 147 := ⟨by decide +kernel⟩
theorem h73 : Cut 150 5 147 148 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c70) (cutJoin (checked4 c71) (checked4 c72)))
theorem row : Cut 150 6 148 149 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin (checked5 c4) (checked5 c5)))) (cutJoin (cutJoin (checked5 c6) (cutJoin (checked5 c7) (checked5 c8))) (cutJoin h12 (cutJoin h16 h20)))) (cutJoin (cutJoin (cutJoin h24 h28) (cutJoin h32 (cutJoin h36 h42))) (cutJoin (cutJoin h47 (cutJoin (checked5 c48) h53)) (cutJoin h60 (cutJoin h68 h73)))))

end B150C148
namespace B150C149

abbrev secondMask := descend mask155 150
abbrev thirdMask := descend secondMask 149
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1 : T5 150 thirdMask 126 127 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2 : T5 150 thirdMask 127 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3 : T5 150 thirdMask 128 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4 : T5 150 thirdMask 129 130 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5 : T5 150 thirdMask 130 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6 : T5 150 thirdMask 131 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7 : T5 150 thirdMask 132 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c8 : T5 150 thirdMask 133 134 := ⟨by decide +kernel⟩
abbrev f9 := descend thirdMask 134
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c10 : T4 150 f9 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c11 : T4 150 f9 132 134 := ⟨by decide +kernel⟩
theorem h12 : Cut 150 5 134 135 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c10) (checked4 c11))
abbrev f13 := descend thirdMask 135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c14 : T4 150 f13 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c15 : T4 150 f13 131 135 := ⟨by decide +kernel⟩
theorem h16 : Cut 150 5 135 136 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c14) (checked4 c15))
abbrev f17 := descend thirdMask 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c18 : T4 150 f17 110 129 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c19 : T4 150 f17 129 136 := ⟨by decide +kernel⟩
theorem h20 : Cut 150 5 136 137 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c18) (checked4 c19))
abbrev f21 := descend thirdMask 137
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c22 : T4 150 f21 110 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c23 : T4 150 f21 133 137 := ⟨by decide +kernel⟩
theorem h24 : Cut 150 5 137 138 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c22) (checked4 c23))
abbrev f25 := descend thirdMask 138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c26 : T4 150 f25 110 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c27 : T4 150 f25 128 138 := ⟨by decide +kernel⟩
theorem h28 : Cut 150 5 138 139 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c26) (checked4 c27))
abbrev f29 := descend thirdMask 139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c30 : T4 150 f29 110 128 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c31 : T4 150 f29 128 139 := ⟨by decide +kernel⟩
theorem h32 : Cut 150 5 139 140 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c30) (checked4 c31))
abbrev f33 := descend thirdMask 140
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c34 : T4 150 f33 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c35 : T4 150 f33 132 140 := ⟨by decide +kernel⟩
theorem h36 : Cut 150 5 140 141 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c34) (checked4 c35))
abbrev f37 := descend thirdMask 141
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c38 : T4 150 f37 110 131 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c39 : T4 150 f37 131 141 := ⟨by decide +kernel⟩
theorem h40 : Cut 150 5 141 142 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c38) (checked4 c39))
abbrev f41 := descend thirdMask 142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c42 : T4 150 f41 110 134 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c43 : T4 150 f41 134 142 := ⟨by decide +kernel⟩
theorem h44 : Cut 150 5 142 143 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c42) (checked4 c43))
abbrev f45 := descend thirdMask 143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c46 : T4 150 f45 110 126 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c47 : T4 150 f45 126 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c48 : T4 150 f45 132 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c49 : T4 150 f45 136 141 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c50 : T4 150 f45 141 143 := ⟨by decide +kernel⟩
theorem h51 : Cut 150 5 143 144 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c46) (checked4 c47)) (cutJoin (checked4 c48) (cutJoin (checked4 c49) (checked4 c50))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c52 : T5 150 thirdMask 144 145 := ⟨by decide +kernel⟩
abbrev f53 := descend thirdMask 145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c54 : T4 150 f53 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c55 : T4 150 f53 125 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c56 : T4 150 f53 133 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c57 : T4 150 f53 137 142 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c58 : T4 150 f53 142 145 := ⟨by decide +kernel⟩
theorem h59 : Cut 150 5 145 146 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c54) (checked4 c55)) (cutJoin (checked4 c56) (cutJoin (checked4 c57) (checked4 c58))))
abbrev f60 := descend thirdMask 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c61 : T4 150 f60 110 136 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c62 : T4 150 f60 136 146 := ⟨by decide +kernel⟩
theorem h63 : Cut 150 5 146 147 thirdMask :=
  cutDescend (by decide) (cutJoin (checked4 c61) (checked4 c62))
abbrev f64 := descend thirdMask 147
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c65 : T4 150 f64 110 132 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c66 : T4 150 f64 132 140 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c67 : T4 150 f64 140 145 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c68 : T4 150 f64 145 147 := ⟨by decide +kernel⟩
theorem h69 : Cut 150 5 147 148 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c65) (checked4 c66)) (cutJoin (checked4 c67) (checked4 c68)))
abbrev f70 := descend thirdMask 148
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c71 : T4 150 f70 110 125 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c72 : T4 150 f70 125 133 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c73 : T4 150 f70 133 138 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c74 : T4 150 f70 138 145 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c75 : T4 150 f70 145 146 := ⟨by decide +kernel⟩
abbrev f76 := descend f70 146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c77 : T3 150 f76 87 137 := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c78 : T3 150 f76 137 146 := ⟨by decide +kernel⟩
theorem h79 : Cut 150 4 146 147 f70 :=
  cutDescend (by decide) (cutJoin (checked3 c77) (checked3 c78))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c80 : T4 150 f70 147 148 := ⟨by decide +kernel⟩
theorem h81 : Cut 150 5 148 149 thirdMask :=
  cutDescend (by decide) (cutJoin (cutJoin (checked4 c71) (cutJoin (checked4 c72) (checked4 c73))) (cutJoin (cutJoin (checked4 c74) (checked4 c75)) (cutJoin h79 (checked4 c80))))
theorem row : Cut 150 6 149 150 secondMask :=
  cutDescend (by decide) (cutJoin (cutJoin (cutJoin (cutJoin (checked5 c1) (checked5 c2)) (cutJoin (checked5 c3) (cutJoin (checked5 c4) (checked5 c5)))) (cutJoin (cutJoin (checked5 c6) (cutJoin (checked5 c7) (checked5 c8))) (cutJoin h12 (cutJoin h16 h20)))) (cutJoin (cutJoin (cutJoin h24 (cutJoin h28 h32)) (cutJoin h36 (cutJoin h40 h44))) (cutJoin (cutJoin h51 (cutJoin (checked5 c52) h59)) (cutJoin h63 (cutJoin h69 h81)))))

end B150C149
theorem full150 : Cut 150 6 (lowerRank 150 7) 150 (descend mask155 150) :=
  (cutJoin (cutJoin (cutJoin B150C138.row (cutJoin B150C139.row B150C140.row)) (cutJoin B150C141.row (cutJoin B150C142.row B150C143.row))) (cutJoin (cutJoin B150C144.row (cutJoin B150C145.row B150C146.row)) (cutJoin B150C147.row (cutJoin B150C148.row B150C149.row))))
theorem allWidths (b : ℕ) (lo : 143 ≤ b) (hi : b ≤ 150) :
    Cut b 6 (lowerRank b 7) b (descend mask155 b) := by
  interval_cases b
  · exact full143
  · exact full144
  · exact full145
  · exact full146
  · exact full147
  · exact full148
  · exact full149
  · exact full150
end OMA.SumDistinct9.TwoWidths
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro A hsub hmax hsecond card _ _ _
  exact OMA.SumDistinct9.TwoWidths.collisionOfWidths OMA.SumDistinct9.TwoWidths.allWidths A hsub hmax hsecond card
