module

public import SixthOptimum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

public section

open Finset

namespace Erdos542Packing.SixthComponents

open SixthLayer SixthOptimum

private theorem layer_bounds {n a k : ℕ} (positive : 0 < a) (layer : n/a=k) :
    k*a≤n ∧ n<(k+1)*a :=
  ⟨(Nat.le_div_iff_mul_le positive).mp layer.ge,
    (Nat.div_lt_iff_lt_mul positive).mp (by omega)⟩

private theorem lcm_multipliers {n a b i j : ℕ} (ap : 0<a) (bp : 0<b)
    (ai : n/a=i) (bj : n/b=j) (hit : a.lcm b≤n) :
    ∃ k l : ℕ, 0 < k ∧ k ≤ i ∧ 0 < l ∧ l ≤ j ∧ k*a = l*b := by
  obtain ⟨k,hk⟩ := Nat.dvd_lcm_left a b
  obtain ⟨l,hl⟩ := Nat.dvd_lcm_right a b
  have pos := Nat.lcm_pos ap bp
  rw [Nat.mul_comm a] at hk
  rw [Nat.mul_comm b] at hl
  have ki := (Nat.le_div_iff_mul_le ap).mpr (by omega : k*a≤n)
  have lj := (Nat.le_div_iff_mul_le bp).mpr (by omega : l*b≤n)
  have kp : 0<k := by by_contra! h; rw [show k=0 by omega,zero_mul] at hk; omega
  have lp : 0<l := by by_contra! h; rw [show l=0 by omega,zero_mul] at hl; omega
  exact ⟨k,l,kp,by omega,lp,by omega,hk.symm.trans hl⟩

private theorem no_same_layer_edge {n a b k : ℕ} (ap : 0<a) (bp : 0<b)
    (aq : n/a=k) (bq : n/b=k) (range : k=3 ∨ k=4 ∨ k=6)
    (different : a≠b) : n<a.lcm b := by
  by_contra! hit
  obtain ⟨i,j,ip,ii,jp,jj,eq⟩ := lcm_multipliers ap bp aq bq hit
  obtain ⟨al,au⟩ := layer_bounds ap aq
  obtain ⟨bl,bu⟩ := layer_bounds bp bq
  rcases range with rfl|rfl|rfl <;> interval_cases i <;> interval_cases j <;> omega

private theorem conflict_three_four {n a b : ℕ} (ap : 0<a) (bp : 0<b)
    (aq : n/a=3) (bq : n/b=4) (odd : a%2=1) (hit : a.lcm b≤n) : 2*a=3*b := by
  obtain ⟨i,j,ip,ii,jp,jj,eq⟩ := lcm_multipliers ap bp aq bq hit
  obtain ⟨al,au⟩ := layer_bounds ap aq
  obtain ⟨bl,bu⟩ := layer_bounds bp bq
  interval_cases i <;> interval_cases j <;> omega

/-- All possible ways a positive fourth-layer vertex can join two different
sixth-layer vertices, with the smaller sixth-layer vertex first. -/
private theorem bridge_shape {n a r s : ℕ} (ap : 0<a) (rp : 0<r) (sp : 0<s)
    (aq : n/a=4) (rq : n/r=6) (sq : n/s=6) (order : r<s)
    (gain_pos : a%2=1 ∨ 9*a≤2*n)
    (left : r.lcm a≤n) (right : s.lcm a≤n) :
    (3*r=2*a ∧ 4*s=3*a) ∨
    (5*r=3*a ∧ 3*s=2*a ∧ a%2=1) ∨
    (4*r=3*a ∧ 5*s=4*a) := by
  obtain ⟨al,au⟩ := layer_bounds ap aq
  obtain ⟨rl,ru⟩ := layer_bounds rp rq
  obtain ⟨sl,su⟩ := layer_bounds sp sq
  rcases (conflict_four_six ap rp aq rq).mp left with l|l|l|l <;>
    rcases (conflict_four_six ap sp aq sq).mp right with h|h|h|h <;> omega

private theorem bridge_split {n a r s : ℕ} (ap : 0<a) (rp : 0<r) (sp : 0<s)
    (aq : n/a=4) (rq : n/r=6) (sq : n/s=6) (order : r<s)
    (gain_pos : a%2=1 ∨ 9*a≤2*n)
    (left : r.lcm a≤n) (right : s.lcm a≤n) :
    32*r≤5*n ∧ 5*n<32*s := by
  obtain ⟨al,au⟩ := layer_bounds ap aq
  obtain ⟨rl,ru⟩ := layer_bounds rp rq
  obtain ⟨sl,su⟩ := layer_bounds sp sq
  rcases bridge_shape ap rp sp aq rq sq order gain_pos left right with h|h|h
  all_goals obtain ⟨h1,h2⟩ := h; omega

private theorem bridge_low_partner {n a r s : ℕ} (ap : 0<a) (rp : 0<r) (sp : 0<s)
    (aq : n/a=4) (rq : n/r=6) (sq : n/s=6) (order : r<s)
    (gain_pos : a%2=1 ∨ 9*a≤2*n)
    (left : r.lcm a≤n) (right : s.lcm a≤n) :
    (20*r≤3*n ∧ r%2=0 ∧ 3*r=2*a) ∨
    (20*r≤3*n ∧ r%2=1 ∧ 5*r=3*a) ∨
    (3*n<20*r ∧ 4*r=3*a) := by
  obtain ⟨al,au⟩ := layer_bounds ap aq
  obtain ⟨rl,ru⟩ := layer_bounds rp rq
  obtain ⟨sl,su⟩ := layer_bounds sp sq
  rcases bridge_shape ap rp sp aq rq sq order gain_pos left right with h|h|h
  · obtain ⟨h1,h2⟩ := h; omega
  · obtain ⟨h1,h2,h3⟩ := h; omega
  · obtain ⟨h1,h2⟩ := h; omega

/-- The conflict graph for the positive additions over a fixed core. -/
@[expose] def conflictGraph (n : ℕ) (B : Finset ℕ) : SimpleGraph ℕ where
  Adj a b := a∈candidates n B ∧ b∈candidates n B ∧ a≠b ∧ a.lcm b≤n
  symm := ⟨by
    intro a b h
    exact ⟨h.2.1,h.1,h.2.2.1.symm,by simpa [Nat.lcm_comm] using h.2.2.2⟩⟩
  loopless := ⟨by intro a h; exact h.2.2.1 rfl⟩

private theorem candidate_pos {n a : ℕ} {B : Finset ℕ} (h : a∈candidates n B) : 0<a := by
  have := (mem_Ioc.mp (mem_filter.mp h).1).1
  omega

private theorem candidate_three_odd {n a : ℕ} {B : Finset ℕ} (h : a∈candidates n B)
    (q : n/a=3) : a%2=1 := by
  have bonus := (mem_filter.mp h).2.1
  change 0 < (1:ℚ)/a-ParityStrip.charge n a at bonus
  by_contra! odd
  rw [ThirdLayer.even_gain (candidate_pos h) q (by omega)] at bonus
  have nonnegative : 0 ≤ (1:ℚ)/(a:ℚ) := by positivity
  linarith

private theorem candidate_four_positive {n a : ℕ} {B : Finset ℕ} (h : a∈candidates n B)
    (q : n/a=4) : a%2=1 ∨ 9*a≤2*n := by
  by_contra! no
  have bonus := (mem_filter.mp h).2.1
  change 0 < (1:ℚ)/a-ParityStrip.charge n a at bonus
  rw [FourthLayer.fourth_gain (candidate_pos h) q, if_neg (not_or.mpr ⟨no.1, not_le_of_gt no.2⟩)] at bonus
  have nonnegative : 0 ≤ (1:ℚ)/(a:ℚ) := by positivity
  linarith

private theorem adj_not_same_layer {n a b : ℕ} {B : Finset ℕ}
    (h : (conflictGraph n B).Adj a b) : n/a≠n/b := by
  intro eq
  exact (not_le_of_gt (no_same_layer_edge (candidate_pos h.1) (candidate_pos h.2.1)
    (rfl : n/a=n/a) eq.symm (candidate_levels h.1) h.2.2.1)) h.2.2.2

/-- A quotient-three vertex has at most one neighbor. -/
theorem three_degree_at_most_one {n a b c : ℕ} {B : Finset ℕ}
    (aq : n/a=3) (left : (conflictGraph n B).Adj a b) (right : (conflictGraph n B).Adj a c) :
    b=c := by
  have ap := candidate_pos left.1
  have bp := candidate_pos left.2.1
  have cp := candidate_pos right.2.1
  have ao := candidate_three_odd left.1 aq
  have differentB := adj_not_same_layer left
  have differentC := adj_not_same_layer right
  have bq := (candidate_levels left.2.1).resolve_left (fun e => differentB (aq.trans e.symm))
  have cq := (candidate_levels right.2.1).resolve_left (fun e => differentC (aq.trans e.symm))
  have left' : b.lcm a≤n := left.symm.2.2.2
  have right' : c.lcm a≤n := right.symm.2.2.2
  rcases bq with bq|bq <;> rcases cq with cq|cq
  · have eq := conflict_three_four ap bp aq bq ao left.2.2.2
    have eq' := conflict_three_four ap cp aq cq ao right.2.2.2
    omega
  · have eq := conflict_three_four ap bp aq bq ao left.2.2.2
    have eq' := (conflict_three_six ap cp aq cq ao).mp right'
    have bbound := (layer_bounds bp bq).2
    have cbound := (layer_bounds cp cq).1
    omega
  · have eq := (conflict_three_six ap bp aq bq ao).mp left'
    have eq' := conflict_three_four ap cp aq cq ao right.2.2.2
    have bbound := (layer_bounds bp bq).1
    have cbound := (layer_bounds cp cq).2
    omega
  · have eq := (conflict_three_six ap bp aq bq ao).mp left'
    have eq' := (conflict_three_six ap cp aq cq ao).mp right'
    omega

private theorem graph_bridge_split {n a r s : ℕ} {B : Finset ℕ}
    (aq : n/a=4) (rq : n/r=6) (sq : n/s=6) (order : r<s)
    (left : (conflictGraph n B).Adj r a) (right : (conflictGraph n B).Adj s a) :
    32*r≤5*n ∧ 5*n<32*s :=
  bridge_split (candidate_pos left.2.1) (candidate_pos left.1) (candidate_pos right.1)
    aq rq sq order (candidate_four_positive left.2.1 aq) left.2.2.2 right.2.2.2

@[expose] def bridgeVertex (n : ℕ) (B : Finset ℕ) (a : ℕ) : Prop :=
  ∃ r s : ℕ, n/r=6 ∧ n/s=6 ∧ r≠s ∧ (conflictGraph n B).Adj r a ∧ (conflictGraph n B).Adj s a

private theorem bridge_other {n a r : ℕ} {B : Finset ℕ} (br : bridgeVertex n B a) :
    ∃ s, n/s=6 ∧ r≠s ∧ (conflictGraph n B).Adj s a := by
  obtain ⟨x,y,hx,hy,ne,ax,ay⟩ := br
  by_cases eq : r=x
  · exact ⟨y,hy,eq.trans_ne ne,ay⟩
  · exact ⟨x,hx,eq,ax⟩

private theorem low_bridge_data {n a r : ℕ} {B : Finset ℕ}
    (aq : n/a=4) (rq : n/r=6) (low : 32*r≤5*n)
    (adj : (conflictGraph n B).Adj r a) (br : bridgeVertex n B a) :
    (20*r≤3*n ∧ r%2=0 ∧ 3*r=2*a) ∨
    (20*r≤3*n ∧ r%2=1 ∧ 5*r=3*a) ∨
    (3*n<20*r ∧ 4*r=3*a) := by
  obtain ⟨s,sq,ne,other⟩ := bridge_other (r:=r) br
  have ord : r<s := by
    by_contra! no
    have split := graph_bridge_split aq sq rq (by omega : s<r) other adj
    omega
  exact bridge_low_partner (candidate_pos adj.2.1) (candidate_pos adj.1) (candidate_pos other.1)
    aq rq sq ord (candidate_four_positive adj.2.1 aq) adj.2.2.2 other.2.2.2

/-- A low quotient-six vertex belongs to at most one bridge through the
fourth quotient. The three possible ratios occupy disjoint parity or size classes. -/
theorem low_bridge_unique {n a b r : ℕ} {B : Finset ℕ}
    (aq : n/a=4) (bq : n/b=4) (rq : n/r=6) (low : 32*r≤5*n)
    (left : (conflictGraph n B).Adj r a) (right : (conflictGraph n B).Adj r b)
    (ba : bridgeVertex n B a) (bb : bridgeVertex n B b) : a=b := by
  rcases low_bridge_data aq rq low left ba with ha|ha|ha <;>
    rcases low_bridge_data bq rq low right bb with hb|hb|hb <;>
    omega


/-- Third-layer vertices come first. A fourth-layer bridge lies above
its low sixth neighbor and below its high one. -/
noncomputable def conflictRank (n : ℕ) (B : Finset ℕ) (a : ℕ) : ℕ := by
  classical
  exact if n/a=3 then 0 else
    if n/a=4 then if bridgeVertex n B a then 3 else 1 else
    if 32*a≤5*n then 2 else 4

private theorem rank_three {n a : ℕ} {B : Finset ℕ} (q : n/a=3) :
    conflictRank n B a=0 := by simp [conflictRank,q]

private theorem rank_four {n a : ℕ} {B : Finset ℕ} (q : n/a=4) :
    (bridgeVertex n B a → conflictRank n B a=3) ∧
    (¬bridgeVertex n B a → conflictRank n B a=1) := by
  exact ⟨fun yes => by simp [conflictRank,q,yes], fun no => by simp [conflictRank,q,no]⟩

private theorem rank_six {n a : ℕ} {B : Finset ℕ} (q : n/a=6) :
    (32*a≤5*n → conflictRank n B a=2) ∧ (5*n<32*a → conflictRank n B a=4) := by
  exact ⟨fun low => by simp [conflictRank,q,low],
    fun high => by simp [conflictRank,q,not_le_of_gt high]⟩

private theorem rank_le_four {n a : ℕ} {B : Finset ℕ} : conflictRank n B a≤4 := by
  by_cases three : n/a=3
  · simp [conflictRank,three]
  by_cases four : n/a=4
  · by_cases bridge : bridgeVertex n B a <;> simp [conflictRank,four,bridge]
  · by_cases low : 32*a≤5*n <;> simp [conflictRank,three,four,low]

private theorem rank_ranges {n a : ℕ} {B : Finset ℕ} (h : a∈candidates n B) :
    (n/a=3 ∧ conflictRank n B a=0) ∨
    (n/a=4 ∧ (conflictRank n B a=1 ∨ conflictRank n B a=3)) ∨
    (n/a=6 ∧ (conflictRank n B a=2 ∨ conflictRank n B a=4)) := by
  rcases candidate_levels h with q|q|q
  · exact Or.inl ⟨q,rank_three q⟩
  · by_cases br : bridgeVertex n B a
    · exact Or.inr (Or.inl ⟨q,Or.inr ((rank_four q).1 br)⟩)
    · exact Or.inr (Or.inl ⟨q,Or.inl ((rank_four q).2 br)⟩)
  · by_cases low : 32*a≤5*n
    · exact Or.inr (Or.inr ⟨q,Or.inl ((rank_six q).1 low)⟩)
    · exact Or.inr (Or.inr ⟨q,Or.inr ((rank_six q).2 (lt_of_not_ge low))⟩)

/-- Adjacent positive candidates have distinct ranks. -/
theorem adj_rank_ne {n a b : ℕ} {B : Finset ℕ} (adj : (conflictGraph n B).Adj a b) :
    conflictRank n B a≠conflictRank n B b := by
  have different := adj_not_same_layer adj
  rcases rank_ranges adj.1 with ha|ha|ha <;>
    rcases rank_ranges adj.2.1 with hb|hb|hb <;> omega

/-- Orienting conflict edges toward increasing rank gives each vertex at most
one parent, including when the fixed core discards some candidates. -/
theorem higher_neighbor_unique {n a b c : ℕ} {B : Finset ℕ}
    (left : (conflictGraph n B).Adj a b) (right : (conflictGraph n B).Adj a c)
    (lb : conflictRank n B a<conflictRank n B b)
    (lc : conflictRank n B a<conflictRank n B c) : b=c := by
  have diffB := adj_not_same_layer left
  have diffC := adj_not_same_layer right
  have bp := candidate_levels left.2.1
  have cp := candidate_levels right.2.1
  have nb3 : n/b≠3 := fun q => by rw [rank_three q] at lb; omega
  have nc3 : n/c≠3 := fun q => by rw [rank_three q] at lc; omega
  rcases candidate_levels left.1 with aq|aq|aq
  · exact three_degree_at_most_one aq left right
  · have bq : n/b=6 := by omega
    have cq : n/c=6 := by omega
    by_contra ne
    have br : bridgeVertex n B a := ⟨b,c,bq,cq,ne,left.symm,right.symm⟩
    rw [(rank_four aq).1 br] at lb lc
    have bh : 5*n<32*b := by
      by_contra! low
      rw [(rank_six bq).1 low] at lb
      omega
    have ch : 5*n<32*c := by
      by_contra! low
      rw [(rank_six cq).1 low] at lc
      omega
    rcases lt_or_gt_of_ne ne with bc|cb
    · exact (not_le_of_gt bh) (graph_bridge_split aq bq cq bc left.symm right.symm).1
    · exact (not_le_of_gt ch) (graph_bridge_split aq cq bq cb right.symm left.symm).1
  · have bq : n/b=4 := by omega
    have cq : n/c=4 := by omega
    have low : 32*a≤5*n := by
      by_contra! high
      rw [(rank_six aq).2 high] at lb
      linarith [rank_le_four (n:=n) (B:=B) (a:=b)]
    rw [(rank_six aq).1 low] at lb lc
    have bb : bridgeVertex n B b := by
      by_contra no
      rw [(rank_four bq).2 no] at lb
      omega
    have cb : bridgeVertex n B c := by
      by_contra no
      rw [(rank_four cq).2 no] at lc
      omega
    exact low_bridge_unique bq cq aq low left right bb cb

/-- The positive conflict graph through quotient six is a forest. Thus the
classes in the exact optimum can be optimized by tree independent-set
recursion rather than an unrestricted search through all subsets. -/
theorem acyclic (n : ℕ) (B : Finset ℕ) : (conflictGraph n B).IsAcyclic := by
  classical
  intro a walk cycle
  let ranks := walk.support.toFinset.image (conflictRank n B)
  have nonempty : ranks.Nonempty :=
    ⟨conflictRank n B a,mem_image_of_mem _ (List.mem_toFinset.mpr walk.start_mem_support)⟩
  obtain ⟨v, hv, ve⟩ := mem_image.mp (min'_mem ranks nonempty)
  have vm : v∈walk.support := List.mem_toFinset.mp hv
  have lower (w : ℕ) (wm : w∈walk.support) : conflictRank n B v≤conflictRank n B w := by
    rw [ve]
    exact min'_le ranks _ (mem_image_of_mem _ (List.mem_toFinset.mpr wm))
  let rotated := walk.rotate v vm
  have rc : rotated.IsCycle := cycle.rotate vm
  have snd_mem : rotated.snd∈walk.support :=
    (walk.mem_support_rotate_iff v vm).mp (rotated.getVert_mem_support 1)
  have pen_mem : rotated.penultimate∈walk.support :=
    (walk.mem_support_rotate_iff v vm).mp (rotated.getVert_mem_support (rotated.length-1))
  have left := rotated.adj_snd rc.not_nil
  have right := (rotated.adj_penultimate rc.not_nil).symm
  exact rc.snd_ne_penultimate (higher_neighbor_unique left right
    (lt_of_le_of_ne (lower _ snd_mem) (adj_rank_ne left))
    (lt_of_le_of_ne (lower _ pen_mem) (adj_rank_ne right)))

/-- Every simple path of positive candidates has at most eight edges.
Ranks rise and then fall, since an interior strict local minimum would
have two distinct higher neighbors. -/
theorem path_length_le_eight {n : ℕ} {B : Finset ℕ} {a b : ℕ}
    (walk : (conflictGraph n B).Walk a b) (path : walk.IsPath) : walk.length≤8 := by
  let rank := fun i : ℕ => conflictRank n B (walk.getVert i)
  have rank_bound (i : ℕ) : rank i≤4 := rank_le_four
  have adjacent_ranks (i : ℕ) (iok : i<walk.length) : rank i≠rank (i+1) :=
    adj_rank_ne (walk.adj_getVert_succ iok)
  have descent (i : ℕ) (iok : i+1<walk.length)
      (drop : rank (i+1)<rank i) : rank (i+2)<rank (i+1) := by
    by_contra! no
    have ne : rank (i+1)≠rank (i+2) := by
      simpa only [Nat.add_assoc] using adjacent_ranks (i+1) iok
    have rise : rank (i+1)<rank (i+2) := by omega
    have left := (walk.adj_getVert_succ (i:=i) (by omega)).symm
    have right := walk.adj_getVert_succ iok
    have eq := higher_neighbor_unique left right drop rise
    have index_eq : i=i+2 := path.getVert_injOn (by change i≤walk.length; omega)
      (by change i+2≤walk.length; omega) eq
    omega
  by_contra! too_long
  have first_drop : ∃ i<5, rank (i+1)<rank i := by
    by_contra! increasing
    have lower (i : ℕ) (hi : i≤5) : i≤rank i := by
      induction i with
      | zero => omega
      | succ i ih =>
        have lo := ih (by omega)
        have neq := adjacent_ranks i (by omega)
        have bigger := increasing i (by omega)
        omega
    have impossible := lower 5 le_rfl
    have bounded := rank_bound 5
    omega
  obtain ⟨i,hi,drop⟩ := first_drop
  have fall (k : ℕ) (hk : k<5) : rank (i+k+1)<rank (i+k) := by
    induction k with
    | zero => simpa using drop
    | succ k ih =>
      have one_step := descent (i+k) (by omega) (ih (by omega))
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using one_step
  have upper (k : ℕ) (hk : k≤5) : rank (i+k)+k≤rank i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have lo := ih (by omega)
      have step := fall k (by omega)
      change rank (i+(k+1))+(k+1)≤rank i
      rw [←Nat.add_assoc i k 1]
      omega
  have impossible := upper 5 le_rfl
  have bound := rank_bound i
  omega

private theorem walk_multipliers {n : ℕ} {B : Finset ℕ} {a b : ℕ}
    (walk : (conflictGraph n B).Walk a b) :
    ∃ k l : ℕ, 1≤k ∧ k≤6^walk.length ∧ 1≤l ∧ l≤6^walk.length ∧ k*a=l*b := by
  induction walk with
  | nil => exact ⟨1,1,by simp,by simp,by simp,by simp,rfl⟩
  | @cons a b c edge rest ih =>
    obtain ⟨k,l,kp,kb,lp,lb,eq⟩ := ih
    obtain ⟨x,y,xp,xb,yp,yb,link⟩ :=
      lcm_multipliers (candidate_pos edge.1) (candidate_pos edge.2.1)
        rfl rfl edge.2.2.2
    have a_limit : n/a≤6 := by rcases candidate_levels edge.1 with h|h|h <;> omega
    have b_limit : n/b≤6 := by rcases candidate_levels edge.2.1 with h|h|h <;> omega
    refine ⟨k*x,l*y, Nat.mul_pos kp xp, ?_, Nat.mul_pos lp yp, ?_, ?_⟩
    · simpa only [SimpleGraph.Walk.length_cons, pow_succ] using
        Nat.mul_le_mul kb (xb.trans a_limit)
    · simpa only [SimpleGraph.Walk.length_cons, pow_succ] using
        Nat.mul_le_mul lb (yb.trans b_limit)
    · calc
        (k*x)*a = k*(x*a) := Nat.mul_assoc k x a
        _ = k*(y*b) := by rw [link]
        _ = y*(k*b) := by rw [Nat.mul_left_comm]
        _ = y*(l*c) := by rw [eq]
        _ = (l*y)*c := by rw [Nat.mul_assoc, Nat.mul_left_comm]

private theorem card_le_multiplier_grid {S : Finset ℕ} {a limit : ℕ}
    (witness : ∀ b∈S, ∃ k l : ℕ, 1≤k ∧ k≤limit ∧ 1≤l ∧ l≤limit ∧ k*a=l*b) :
    S.card≤limit*limit := by
  let interval := Icc 1 limit
  let grid := (interval ×ˢ interval).image (fun pair => pair.1*a/pair.2)
  have contained : S⊆grid := by
    intro b hb
    obtain ⟨k,l,kp,kb,lp,lb,eq⟩ := witness b hb
    apply mem_image.mpr
    refine ⟨(k,l), mem_product.mpr ⟨mem_Icc.mpr ⟨kp,kb⟩, mem_Icc.mpr ⟨lp,lb⟩⟩, ?_⟩
    change k*a/l=b
    rw [eq, Nat.mul_comm, Nat.mul_div_cancel _ lp]
  calc
    S.card ≤ grid.card := card_le_card contained
    _ ≤ (interval ×ˢ interval).card := card_image_le
    _ = limit*limit := by simp [interval, card_product]

/-- A fixed finite multiplier grid contains every vertex of a component. -/
theorem reachable_component_card_le {n : ℕ} {B S : Finset ℕ} {a : ℕ}
    (connected : ∀ b∈S, (conflictGraph n B).Reachable a b) :
    S.card≤(6:ℕ)^16 := by
  change S.card≤(6:ℕ)^8*(6:ℕ)^8
  apply card_le_multiplier_grid (a:=a)
  intro b hb
  obtain ⟨path,hp⟩ := (connected b hb).exists_isPath
  obtain ⟨k,l,kp,kb,lp,lb,eq⟩ := walk_multipliers path
  have small : 6^path.length≤(6:ℕ)^8 :=
    Nat.pow_le_pow_right (by decide) (path_length_le_eight path hp)
  exact ⟨k,l,kp,kb.trans small,lp,lb.trans small,eq⟩

#print axioms three_degree_at_most_one
#print axioms low_bridge_unique
#print axioms adj_rank_ne
#print axioms higher_neighbor_unique
#print axioms acyclic
#print axioms path_length_le_eight
#print axioms reachable_component_card_le

end Erdos542Packing.SixthComponents
