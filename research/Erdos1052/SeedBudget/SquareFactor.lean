import SeedBudget.TripleFactor

namespace Erdos1052SeedBudget
open Finset ForestSix

/-- Removing a seed prime preserves closure because it divides no successor. -/
theorem admissible_erase_seed {n w r : ℕ} (hn : RegisteredNumber n)
    (hr : r∈seedRoots n) (abs17 : 17∉seedComponent n w)
    (budget : (∑ p∈(seedComponent n w).erase r,(p+1).factorization 3)≤6) :
    HalfForest.Admissible ((seedComponent n w).erase r) := by
  let S := seedComponent n w
  have sub : S.erase r⊆residualSupport n := (erase_subset _ _).trans (filter_subset _ _)
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨closed,uniq⟩ := residual_edges pr (fun m => ex 3 m (by decide)) bal
  refine ⟨fun p h => pr p (sub h),?_,?_,?_,?_,budget⟩
  · intro p h
    have old := ex p (sub h)
    have ne : p≠17 := fun e => abs17 (e ▸ mem_of_mem_erase h)
    simp only [mem_insert,mem_singleton] at old ⊢
    tauto
  · intro q qp q2 q3 p pm edge
    have qm := closed q qp q2 q3 p (sub pm) edge
    have eq := componentRoot_of_edge hn qm (sub pm) edge
    refine mem_erase.mpr ⟨fun e => (seed_root_position hn hr).2 p (sub pm) (e ▸ edge),?_⟩
    exact mem_filter.mpr ⟨qm,eq.symm ▸ (mem_filter.mp (mem_of_mem_erase pm)).2⟩
  · intro q qp q2 q3 p pm t tm
    exact uniq q qp q2 q3 p (sub pm) t (sub tm)
  · intro p pm q q2 q3
    have eq := (balance_coordinates pr (fun h => ex 3 h (by decide)) bal).2 q q2 q3
    have le := single_le_sum (f:=fun t : ℕ => (t+1).factorization q) (fun _ _ => Nat.zero_le _) (sub pm)
    split at eq <;> omega

/-- In a complementary cell of cost seven, a large chargeable root would
put the remaining forest into the forbidden half-abundance interval. -/
theorem complementary_root_bound {n p k w r : ℕ} (hn : RegisteredNumber n)
    (op : Odd p) (ok : Odd k) (k2 : 2≤k) (form : padicValNat 2 n=p*k)
    (key : (2^p+1)*w=2^(padicValNat 2 n)+1)
    (rp : r.Prime) (rd : r∣w) (rm : r%3=2) :
    p<33*2^33+12 ∨ r<2^64 := by
  classical
  by_contra! bad
  obtain ⟨hp,hr⟩ := bad
  have big : 64≤p := by omega
  let d := 2^p+1
  let S := seedComponent n w
  let T := S.erase r
  have hit : d*w∣2^(padicValNat 2 n)+1 := dvd_of_eq key
  obtain ⟨un,dj⟩ := component_split hn hit
  obtain ⟨base,ab⟩ := proper_odd_subseed_balance hn (by omega : 6≤p) op ok k2 form
  have no : 17∉S := by
    apply disjoint_left.mp dj
    by_contra miss
    exact HalfForest.absent_seventeen_half_exclusion (HalfForest.component_admissible hn miss base) big ab
  have root : r∈seedRoots n := mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr
    ⟨rp,rd.trans ((dvd_mul_left w d).trans hit),by positivity⟩⟩
  have member : r∈S := mem_filter.mpr ⟨(seed_root_position hn root).1,by rwa [componentRoot_of_seed hn root]⟩
  have cost := componentCost_mul hn hit
  rw [key,total_component_cost hn] at cost
  have seven := proper_odd_subseed_cost hn (by omega : 6≤p) op ok k2 form
  change componentCost n d=7 at seven
  change 14=componentCost n d+(w.factorization 3+∑ t∈S,(t+1).factorization 3) at cost
  have paid := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) (show 3∣r+1 by omega)
  change 0<(r+1).factorization 3 at paid
  have erase := sum_erase_add S (fun t : ℕ => (t+1).factorization 3) member
  have adm := admissible_erase_seed hn root no (show (∑ t∈T,(t+1).factorization 3)≤6 by
    change (∑ t∈S.erase r,(t+1).factorization 3)≤6
    omega)
  let A : ℚ := ∏ t∈seedComponent n d,abundance t
  let B : ℚ := ∏ t∈S,abundance t
  let C : ℚ := ∏ t∈T,abundance t
  let x : ℚ := 2^p
  let y : ℚ := 2^(padicValNat 2 n)
  have whole : seedComponent n (d*w)=residualSupport n := by
    rw [key]; ext t
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,Nat.dvd_of_mem_primeFactors (mem_erase.mp (componentRoot_mem hn h)).2⟩⟩
  obtain ⟨pr,_,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have prod := abundance_formula pr bal
  rw [←whole,un,prod_union dj] at prod
  change A*B=3^14*y/(2^22*(y+1)) at prod
  change A*(x+1)*2048=2187*x at ab
  have xp : 0<x := by dsimp [x]; positivity
  have yp : 0<y := by dsimp [y]; positivity
  have xy : x≤y := by
    apply pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2)
    rw [form]; exact Nat.le_mul_of_pos_right _ (by omega)
  have eq : B*2048*(x*(y+1))=2187*y*(x+1) := by
    field_simp at prod
    linear_combination ((x+1)*prod-B*(y+1)*2048*ab)/2187
  have rr : (0:ℚ)<r := by exact_mod_cast rp.pos
  have cr := prod_erase_mul S abundance member
  change C*(((r:ℚ)+1)/r)=B at cr
  field_simp at cr
  have lo : 2187≤B*2048 := by
    apply le_of_mul_le_mul_right (a:=x*(y+1)) _ (by positivity)
    rw [eq]; nlinarith only [xy]
  have gap : 2187*(HalfForest.gapDen:ℚ)<x := by
    have D : HalfForest.gapDen≤2^(33*2^33) := by unfold HalfForest.gapDen; exact half_den_cap 33
    dsimp only [x]
    exact_mod_cast half_scale_large D hp
  have gd : (0:ℚ)<HalfForest.gapDen := by exact_mod_cast HalfForest.gapDen_pos
  have hi : B*2048<2187+1/(HalfForest.gapDen:ℚ) := by
    apply lt_of_mul_lt_mul_right (a:=x*(y+1)) _ (by positivity)
    rw [eq]; field_simp [gd.ne']
    nlinarith only [mul_lt_mul_of_pos_right gap yp,mul_pos gd xp,xp]
  have cp : 0≤C := by
    apply prod_nonneg
    intro t ht
    unfold abundance
    positivity
  have cb : C≤B := by
    apply le_of_mul_le_mul_right (a:=(r:ℚ)) _ rr
    linarith
  apply HalfForest.two_sided_exclusion adm _ (lt_of_le_of_lt (mul_le_mul_of_nonneg_right cb (by norm_num)) hi)
  change 2187*(2:ℚ)^64/(2048*(2^64+1))≤C
  apply (div_le_iff₀ (by positivity)).mpr
  have rg : (2:ℚ)^64≤r := by exact_mod_cast hr
  apply le_of_mul_le_mul_right (a:=(r:ℚ)+1) _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right lo (show (0:ℚ)≤r by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo rr.le) (show (0:ℚ)≤2^64 by positivity),
    cr,congrArg (·*(2048*(2^64+1):ℚ)) cr,rg]

/-- A complementary root has order p² for −2; a common root would
belong to two disjoint seed components. -/
theorem square_complement_order {n p w q : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (op : Odd p) (form : padicValNat 2 n=p*p)
    (key : (2^p+1)*w=2^(padicValNat 2 n)+1)
    (qp : q.Prime) (q2 : q≠2) (q3 : q≠3) (qd : q∣w) : p^2∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have div := qd.trans ((dvd_mul_left w (2^p+1)).trans (dvd_of_eq key))
  have root : q∈seedRoots n := mem_erase.mpr ⟨q3,Nat.mem_primeFactors.mpr ⟨qp,div,by positivity⟩⟩
  have mem (d : ℕ) (h : q∣d) : q∈seedComponent n d := mem_filter.mpr
    ⟨(seed_root_position hn root).1,by rwa [componentRoot_of_seed hn root]⟩
  have old : ¬q∣2^p+1 := fun h => disjoint_left.mp (component_split hn (dvd_of_eq key)).2 (mem _ h) (mem _ qd)
  let x := -(2:ZMod q)
  have powTest (a : ℕ) (oa : Odd a) : x^a=1 ↔ q∣2^a+1 := by
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    dsimp [x]
    rw [oa.neg_pow]
    constructor <;> intro h <;> linear_combination -h
  rw [form,←pow_two] at div
  have od := orderOf_dvd_of_pow_eq_one ((powTest _ op.pow).mpr div)
  obtain ⟨h,le,eq⟩ := (Nat.dvd_prime_pow pp).mp od
  have hh : h=2 := by
    by_contra bad
    have dh : orderOf x∣p := by rw [eq]; simpa using (pow_dvd_pow p (show h≤1 by omega))
    exact old ((powTest _ op).mp (orderOf_dvd_iff_pow_eq_one.mp dh))
  have nz : (2:ZMod q)≠0 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  simpa only [eq,hh] using orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (show x≠0 from neg_ne_zero.mpr nz))

/-- All registered squares of primes in the class 2 modulo 3 have bounded base. -/
theorem square_two_mod_three_bound {n p : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (pm : p%3=2) (form : padicValNat 2 n=p*p) : p<33*2^33+12 := by
  by_contra! huge
  have op := pp.odd_of_ne_two (by omega)
  have d3 : 3∣2^p+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 op
  obtain ⟨w,eq,wm⟩ := odd_lift_factor (x:=2^p) (by omega) op
  have wm' := wm.trans pm
  have existsRoot : ∃ r∈w.primeFactors,r%3=2 := by
    by_contra! none
    have pos := modThreeWeight_positive wm'
    have zero : modThreeWeight w=0 := by
      unfold modThreeWeight Finsupp.sum
      apply Finset.sum_eq_zero
      intro r hr
      rw [Nat.support_factorization] at hr
      simp [none r hr]
    omega
  obtain ⟨r,hr,rm⟩ := existsRoot
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
  have key : (2^p+1)*w=2^(padicValNat 2 n)+1 := by rw [form,pow_mul,eq]
  have rt : r∣2^(p^2)+1 := by
    rw [pow_two,pow_mul,eq]; exact rd.trans (dvd_mul_left _ _)
  have r2 : r≠2 := by
    have even : 2∣2^(p^2) := dvd_pow_self _ (pow_ne_zero _ pp.ne_zero)
    intro h; subst r; omega
  have sz := Nat.le_of_dvd (show 0<r-1 by have := rp.one_lt; omega)
    (square_complement_order hn pp op form key rp r2 (by omega) rd)
  have sq : 2^64≤p^2 := by exact (show 2^64≤(33*2^33+12:ℕ)^2 by decide).trans (Nat.pow_le_pow_left huge 2)
  rcases complementary_root_bound hn op op pp.two_le form key rp rd rm with h|h <;> omega

/-- For an unbounded square case every prime of its complementary cell must
be 1 modulo 3, even when the base is already 1 modulo 3. -/
theorem square_pure_residues {n p w : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (form : padicValNat 2 n=p*p) (huge : 33*2^33+12≤p)
    (key : (2^p+1)*w=2^(padicValNat 2 n)+1) :
    p%3=1 ∧ ∀ r, r.Prime → r∣w → r%3=1 := by
  have op := pp.odd_of_ne_two (by omega)
  have pm : p%3=1 := by
    have n2 : p%3≠2 := fun m => (square_two_mod_three_bound hn pp m form).not_ge huge
    have n0 : ¬3∣p := fun h => (show p≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
    omega
  have d3 : 3∣2^p+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 op
  obtain ⟨v,ve,vm⟩ := odd_lift_factor (x:=2^p) (by omega) op
  rw [form,pow_mul,ve] at key
  have wv : w=v := Nat.eq_of_mul_eq_mul_left (by positivity) key
  have wm : w%3=1 := wv ▸ vm.trans pm
  refine ⟨pm,?_⟩
  intro r rp rd
  have nz : ¬3∣r := fun h => (show ¬3∣w by omega) (h.trans rd)
  by_contra fail
  have rm : r%3=2 := by omega
  have rt : r∣2^(p^2)+1 := by rw [pow_two,pow_mul,ve,←wv]; exact rd.trans (dvd_mul_left _ _)
  have r2 : r≠2 := by
    have ev : 2∣2^(p^2) := dvd_pow_self _ (pow_ne_zero _ pp.ne_zero)
    intro h; subst r; omega
  rw [←ve,←pow_mul,←form] at key
  have sz := Nat.le_of_dvd (show 0<r-1 by have := rp.one_lt; omega)
    (square_complement_order hn pp op form key rp r2 (by omega) rd)
  have sq : 2^64≤p^2 := by exact (show 2^64≤(33*2^33+12:ℕ)^2 by decide).trans (Nat.pow_le_pow_left huge 2)
  rcases complementary_root_bound hn op op pp.two_le form key rp rd rm with h|h <;> omega

/-- In the square branch only bases and complementary prime factors which
are all 1 modulo 3 remain necessary for the exact registered task. -/
theorem exact_H3_iff_even_prime_pure_square :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ B : ℕ, ∀ n, RegisteredNumber n → 2≤(seedRoots n).card →
        (Even (padicValNat 2 n) ∨ (padicValNat 2 n).Prime ∨
          ∃ p w : ℕ,p.Prime ∧ padicValNat 2 n=p*p ∧ p%3=1 ∧
            (2^p+1)*w=2^(padicValNat 2 n)+1 ∧ ∀ r,r.Prime → r∣w → r%3=1) →
          padicValNat 2 n≤B := by
  constructor
  · intro sol
    obtain ⟨B,h⟩ := exact_H3_iff_two_seed_roots.mp sol
    exact ⟨B,fun n hn roots _ => h n hn roots⟩
  · rintro ⟨B,h⟩
    apply exact_H3_iff_even_prime_square.mpr
    refine ⟨max B ((33*2^33+12)^2),fun n hn roots shape => ?_⟩
    have use := fun shape => (h n hn roots shape).trans (le_max_left B ((33*2^33+12)^2))
    rcases shape with ev|pr|⟨p,pp,form⟩
    · exact use (Or.inl ev)
    · exact use (Or.inr (Or.inl pr))
    by_cases huge : 33*2^33+12≤p
    · have op := pp.odd_of_ne_two (by omega)
      obtain ⟨w,hw⟩ := seed_div op form
      have key := hw.symm
      obtain ⟨pm,allr⟩ := square_pure_residues hn pp form huge key
      exact use (Or.inr (Or.inr ⟨p,w,pp,form,pm,key,allr⟩))
    · rw [form,←pow_two]
      exact (Nat.pow_le_pow_left (by omega : p≤33*2^33+12) 2).trans (le_max_right _ _)

end Erdos1052SeedBudget
