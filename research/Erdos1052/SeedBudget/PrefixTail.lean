import SeedBudget.BoundaryTail

namespace Erdos1052SeedBudget
open Finset ForestSix
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime)

/-- Erasing a set with a single possible missing child bounds the remaining
abundance by one exceptional bottom vertex and the sparse Mersenne leaves. -/
theorem erased_component_cap {n w s D : ℕ} {A : Finset ℕ} (hn : RegisteredNumber n)
    (free : componentCost n w=0) (asub : A ⊆ seedComponent n w) (sm : s∈A)
    (edgeOnly : ∀ r∈seedComponent n w \ A, ∀ q∈A, q∣r+1 → q=s)
    (far : ∀ r∈seedComponent n w, s∣r+1 → 8*s≤r+1)
    (dmin : 4≤D)
    (leafMin : ∀ r∈seedComponent n w \ A, ∀ t, r+1=2^t → D≤r+1) :
    (∏ q∈seedComponent n w \ A,abundance q) ≤
      geometric (8*s-1) * (3*(D:ℚ)/(3*D-8)) := by
  classical
  let S := seedComponent n w
  let V := S \ A
  let B := bottomVertices V
  let P := B.filter (fun r => s∣r+1)
  let M := B.filter (fun r => ¬s∣r+1)
  have vs : V⊆S := sdiff_subset
  have bv : B⊆V := filter_subset _ _
  have ss : S⊆residualSupport n := filter_subset _ _
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨closed,uniq⟩ := residual_edges pr (fun m => abs 3 m (by decide)) bal
  have no2 {p : ℕ} (h : p∈S) : p≠2 := fun e => abs 2 (e ▸ ss h) (by decide)
  have no3 {p : ℕ} (h : p∈S) : p≠3 := fun e => abs 3 (e ▸ ss h) (by decide)
  have tern {q : ℕ} (h : q∈S) : ¬3∣q+1 := by
    intro d
    have pos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) d
    change 0<(q+1).factorization 3 at pos
    have le := single_le_sum (f:=fun r : ℕ => (r+1).factorization 3) (fun _ _ => Nat.zero_le _) h
    change w.factorization 3+(∑ r∈S,(r+1).factorization 3)=0 at free
    omega
  have support : (∏ q∈V,abundance q) ≤ ∏ q∈B,geometric q := abundance_le_bottom
    (fun p m => pr p (ss (vs m))) (fun m => no2 (vs m) rfl)
    (fun q qm p pm r rm => uniq q (pr q (ss (vs qm))) (no2 (vs qm)) (no3 (vs qm)) p (ss (vs pm)) r (ss (vs rm)))
  have has (q : ℕ) (h : q∈M) : ∃ t,q+1=2^t := by
    obtain ⟨bm,ns⟩ := mem_filter.mp h
    obtain ⟨vm,off⟩ := mem_filter.mp bm
    apply two_pow_of_no_odd_prime
    intro r hp n2 rd
    have n3 : r≠3 := by rintro rfl; exact tern (vs vm) rd
    have m := closed r hp n2 n3 q (ss (vs vm)) rd
    have edge := componentRoot_of_edge hn m (ss (vs vm)) rd
    have rs : r∈S := mem_filter.mpr ⟨m,edge.symm ▸ (mem_filter.mp (vs vm)).2⟩
    have diff : r∉A := fun ar => ns (edgeOnly q vm r ar rd ▸ rd)
    exact off r (mem_sdiff.mpr ⟨rs,diff⟩) rd
  have oddPow (q : ℕ) (h : q∈M) (t : ℕ) (eq : q+1=2^t) : Odd t :=
    leaf_odd hn (ss (vs (bv (mem_filter.mp h).1))) eq
  have powjump {i j : ℕ} (h : i+2≤j) : 4*2^i≤2^j := by
    have t := Nat.pow_le_pow_right (by decide : 0<2) h
    rw [pow_add] at t
    omega
  have mcap := sparse_four M D dmin (by
    intro r h
    obtain ⟨t,eq⟩ := has r h
    exact leafMin r (bv (mem_filter.mp h).1) t eq) (by
    intro r hr q hq lt
    obtain ⟨t,rt⟩ := has r hr
    obtain ⟨k,qk⟩ := has q hq
    have tk : t<k := by by_contra! le; have := Nat.pow_le_pow_right (by decide : 0<2) le; omega
    obtain ⟨a,ea⟩ := oddPow r hr t rt
    obtain ⟨b,eb⟩ := oddPow q hq k qk
    rw [rt,qk]
    exact powjump (by omega))
  have spr := (pr s (ss (asub sm))).two_le
  have pcard : P.card≤1 := card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨aa,da⟩ := mem_filter.mp ha
    obtain ⟨bb,db⟩ := mem_filter.mp hb
    exact uniq s (pr s (ss (asub sm))) (no2 (asub sm)) (no3 (asub sm)) a (ss (vs (bv aa))) b (ss (vs (bv bb))) da db)
  have pos {q : ℕ} (qs : 2≤q) : 0<geometric q := (abundance_pos qs).trans_le (abundance_le_geometric qs)
  have pcap : (∏ r∈P,geometric r)≤geometric (8*s-1) := by
    rcases P.eq_empty_or_nonempty with e|ne
    · rw [e,prod_empty]
      unfold geometric
      have gt : (1:ℚ)<(8*s-1:ℕ) := by exact_mod_cast (by omega : 1<8*s-1)
      rw [le_div_iff₀ (by linarith)]
      linarith
    · obtain ⟨r,eq⟩ := card_eq_one.mp (show P.card=1 by have := card_pos.mpr ne; omega)
      have rm : r∈P := eq ▸ mem_singleton_self _
      obtain ⟨rb,rd⟩ := mem_filter.mp rm
      have le := far r (vs (bv rb)) rd
      rw [eq,prod_singleton]
      exact geometric_anti (by omega) (by omega)
  have part : (∏ q∈P,geometric q)*(∏ q∈M,geometric q)=∏ q∈B,geometric q :=
    prod_filter_mul_prod_filter_not B (fun r => s∣r+1) geometric
  have nneg : 0≤∏ q∈M,geometric q := prod_nonneg fun q h => (pos (pr q (ss (vs (bv (mem_filter.mp h).1)))).two_le).le
  have combined := mul_le_mul pcap mcap nneg (pos (by omega : 2≤8*s-1)).le
  rw [part] at combined
  exact support.trans combined

/-- The exact layer balance leaves more abundance than a sparse tail
can supply after any of the first four doubling vertices. -/
private theorem sparse_tail_gap {x y K : ℚ} (hx : 64≤x) (hy : x*x≤y)
    (klo : 2≤K) (khi : K≤16) :
    (8*(K*(x-1)+1))/(8*(K*(x-1)+1)-2) * (3*(8192*x)/(3*(8192*x)-8))
      < (x+1)*y/(x*y+1) / (K*x/(K*(x-1)+1)) := by
  let s := K*(x-1)+1
  have x0 : 0<x := by linarith
  have y0 : 0<y := lt_of_lt_of_le (mul_pos x0 x0) hy
  have kx : 0<K*x := mul_pos (by linarith) x0
  have s0 : 0<s := by nlinarith [mul_nonneg (show 0≤K-2 by linarith) (show 0≤x-1 by linarith)]
  have dd : 0<8*s-2 := by nlinarith [mul_nonneg (show 0≤K-2 by linarith) (show 0≤x-1 by linarith)]
  have ee : 0<3*(8192*x)-8 := by linarith
  have g₁ : (8*s)/(8*s-2) ≤ 1+1/(3*K*x) := by
    rw [show (8*s)/(8*s-2)=1+2/(8*s-2) by field_simp; ring]
    rw [add_le_add_iff_left,div_le_div_iff₀ dd (by positivity)]
    dsimp [s]
    nlinarith [mul_nonneg (show 0≤K-2 by linarith) (show 0≤x-64 by linarith)]
  have g₂ : 3*(8192*x)/(3*(8192*x)-8) ≤ 1+1/(32*K*x) := by
    rw [show 3*(8192*x)/(3*(8192*x)-8)=1+8/(3*(8192*x)-8) by
      rw [eq_comm,eq_div_iff ee.ne',add_mul,div_mul_cancel₀ _ ee.ne']; ring]
    rw [add_le_add_iff_left,div_le_div_iff₀ ee (by positivity)]
    nlinarith [mul_nonneg (show 0≤16-K by linarith) x0.le]
  change (8*s)/(8*s-2) * (3*(8192*x)/(3*(8192*x)-8)) <
    (x+1)*y/(x*y+1)/(K*x/s)
  calc
    _ ≤ (1+1/(3*K*x))*(1+1/(32*K*x)) :=
      mul_le_mul g₁ g₂ (by positivity) (by positivity)
    _ < 1+1/(2*K*x) := by
      have h : 1<K*x := by nlinarith [mul_nonneg (show 0≤K-2 by linarith) x0.le]
      field_simp
      nlinarith only [h]
    _ < _ := by
      have dy : 0<x*y+1 := by positivity
      rw [show (x+1)*y/(x*y+1)/(K*x/s) = ((x+1)*y*s)/((x*y+1)*(K*x)) by
        field_simp [s0.ne',dy.ne',kx.ne']]
      have hK : 2*K≤x := by linarith
      have hh : 0 < y*(x+1-K-x/2) - K*x - 1/2 := by
        have le : 1≤x+1-K-x/2 := by linarith
        have ty := mul_le_mul_of_nonneg_left le y0.le
        have tz : K*x≤x*x/2 := by
          nlinarith [mul_nonneg (show 0≤x/2-K by linarith) x0.le]
        nlinarith [mul_nonneg (show 0≤x-64 by linarith) x0.le]
      apply (lt_div_iff₀ (mul_pos dy kx)).mpr
      field_simp
      dsimp [s]
      nlinarith [mul_pos hh kx]

private theorem sparse_tail_sharp_gap {x y K : ℚ} (hx : 512≤x) (hy : x*x≤y)
    (klo : 2≤K) (khi : K≤64) :
    (8*(K*(x-1)+1))/(8*(K*(x-1)+1)-2) * (3*(512*x)/(3*(512*x)-8))
      < (x+1)*y/(x*y+1)/(K*x/(K*(x-1)+1)) := by
  let s := K*(x-1)+1
  have x0 : 0<x := by linarith
  have y0 : 0<y := lt_of_lt_of_le (mul_pos x0 x0) hy
  have kx : 0<K*x := mul_pos (by linarith) x0
  have s0 : 0<s := by nlinarith [mul_nonneg (show 0≤K-2 by linarith) (show 0≤x-1 by linarith)]
  have dd : 0<8*s-2 := by nlinarith [mul_nonneg (show 0≤K-2 by linarith) (show 0≤x-1 by linarith)]
  have ee : 0<3*(512*x)-8 := by linarith
  have g₁ : (8*s)/(8*s-2) ≤ 1+1/(3*K*x) := by
    rw [show (8*s)/(8*s-2)=1+2/(8*s-2) by field_simp; ring]
    rw [add_le_add_iff_left,div_le_div_iff₀ dd (by positivity)]
    dsimp [s]
    nlinarith [mul_nonneg (show 0≤K-2 by linarith) (show 0≤x-512 by linarith)]
  have g₂ : 3*(512*x)/(3*(512*x)-8) ≤ 1+3/(8*K*x) := by
    rw [show 3*(512*x)/(3*(512*x)-8)=1+8/(3*(512*x)-8) by
      rw [eq_comm,eq_div_iff ee.ne',add_mul,div_mul_cancel₀ _ ee.ne']; ring]
    rw [add_le_add_iff_left,div_le_div_iff₀ ee (by positivity)]
    nlinarith [mul_nonneg (show 0≤64-K by linarith) x0.le]
  change (8*s)/(8*s-2) * (3*(512*x)/(3*(512*x)-8)) < (x+1)*y/(x*y+1)/(K*x/s)
  calc
    _ ≤ (1+1/(3*K*x))*(1+3/(8*K*x)) :=
      mul_le_mul g₁ g₂ (by positivity) (by positivity)
    _ < 1+3/(4*K*x) := by
      have h : 3<K*x := by nlinarith [mul_nonneg (show 0≤K-2 by linarith) x0.le]
      field_simp
      nlinarith only [h]
    _ < _ := by
      have dy : 0<x*y+1 := by positivity
      rw [show (x+1)*y/(x*y+1)/(K*x/s) = ((x+1)*y*s)/((x*y+1)*(K*x)) by
        field_simp [s0.ne',dy.ne',kx.ne']]
      have hK : 8*K≤x := by linarith
      have hh : 0 < y*(x+1-K-3*x/4) - K*x - 3/4 := by
        have le : 1≤x+1-K-3*x/4 := by linarith
        have ty := mul_le_mul_of_nonneg_left le y0.le
        have tz : K*x≤x*x/8 := by
          nlinarith [mul_nonneg (show 0≤x/8-K by linarith) x0.le]
        nlinarith [mul_nonneg (show 0≤x-512 by linarith) x0.le]
      apply (lt_div_iff₀ (mul_pos dy kx)).mpr
      field_simp
      dsimp [s]
      nlinarith [mul_pos hh kx]

@[expose] def runVertex (u j : ℕ) := 2^(j+1)*(2^u-1)+1

private theorem runVertex_add (u j : ℕ) : runVertex u (j+1)+1=2*runVertex u j := by
  unfold runVertex
  rw [pow_succ]
  ring

private theorem runVertex_strict {u : ℕ} (hu : 0<u) : StrictMono (runVertex u) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h : 2≤2^u := Nat.le_self_pow (by omega) 2
  have p : 0<2^(i+1) := by positivity
  have q : 0<2^u-1 := by omega
  have r : 1<runVertex u i := by unfold runVertex; have := Nat.mul_pos p q; omega
  have := runVertex_add u i
  omega

private theorem runVertex_zero (u : ℕ) : runVertex u 0=2^(u+1)-1 := by
  have := Nat.one_le_two_pow (n:=u)
  unfold runVertex
  rw [pow_succ]
  norm_num
  omega

private theorem runVertex_product (u j : ℕ) :
    (∏ i ∈ range (j+1), abundance (runVertex u i)) =
      (2:ℚ)^(j+1)*2^u/(runVertex u j : ℚ) := by
  have rpos (i : ℕ) : (0:ℚ)<runVertex u i := by
    exact_mod_cast (show 0<runVertex u i by unfold runVertex; omega)
  induction j with
  | zero =>
    rw [prod_range_one,abundance_eq,runVertex_zero,pow_one]
    have add : (2^(u+1)-1:ℕ)+1=2^(u+1) := Nat.sub_add_cancel Nat.one_le_two_pow
    have h : ((2^(u+1)-1:ℕ):ℚ)+1=(2:ℚ)^(u+1) := by exact_mod_cast add
    rw [h,pow_succ,mul_comm (2:ℚ)]
  | succ j ih =>
    have h : (runVertex u (j+1):ℚ)+1=2*(runVertex u j:ℚ) := by
      exact_mod_cast runVertex_add u j
    rw [prod_range_succ,ih,abundance_eq,h,pow_succ]
    field_simp [(rpos j).ne',(rpos (j+1)).ne']
    ring

/-- A missing small shift can be excluded whenever the exact balance
exceeds the cap on the remaining sparse leaves and one possible parent. -/
private theorem pure_layer_run_of_gap {n u k w d m : ℕ} (hn : RegisteredNumber n)
    (umin : 6≤u) (kmin : 3≤k)
    (eqn : (2^u+1)*w=2^(u*k)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0)
    (gap : ∀ t, u+1<t → t<u+d → Odd t → 2^t-1∉seedComponent n w)
    (tailBound : ∀ j<m,
      let x : ℚ := 2^u
      let y : ℚ := 2^(u*(k-1))
      let K : ℚ := 2^(j+1)
      let s := K*(x-1)+1
      (8*s)/(8*s-2)*(3*(2^d*x)/(3*(2^d*x)-8)) < (x+1)*y/(x*y+1)/(K*x/s)) :
    ∀ i ≤ m, runVertex u i ∈ seedComponent n w := by
  classical
  let S := seedComponent n w
  let x : ℚ := 2^u
  let y : ℚ := 2^(u*(k-1))
  obtain ⟨_,sm,above,ab⟩ := pure_layer_info hn (by omega) (by omega : 2≤k) eqn div free
  have first : runVertex u 0∈S := by rwa [runVertex_zero]
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sr : S⊆residualSupport n := filter_subset _ _
  have no2 {r : ℕ} (h : r∈S) : r≠2 := fun e => abs 2 (e ▸ sr h) (by decide)
  have no3 {r : ℕ} (h : r∈S) : r≠3 := fun e => abs 3 (e ▸ sr h) (by decide)
  have unique := (residual_edges pr (fun m => abs 3 m (by decide)) bal).2
  have residue (r : ℕ) (h : r∈S) : r%3=1 := by
    have nz : ¬3∣r := fun d => no3 h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr r (sr h))).mp d).symm
    have nz' : ¬3∣r+1 := by
      intro d
      have paid : 0<(r+1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) d
      have le := single_le_sum (f:=fun t : ℕ => (t+1).factorization 3) (fun _ _ => Nat.zero_le _) h
      change w.factorization 3+(∑ t∈S,(t+1).factorization 3)=0 at free
      omega
    omega
  have same : (x+1)*w=x*y+1 := by
    have e := congrArg (fun z : ℕ => (z:ℚ)) eqn
    push_cast at e
    have expo : u*k=u+u*(k-1) := by calc
      _ = u*(1+(k-1)) := by congr 1; omega
      _ = _ := by ring
    rwa [expo,pow_add] at e
  have total : (∏ q∈S,abundance q)=(x+1)*y/(x*y+1) := by
    apply (eq_div_iff (by positivity : x*y+1≠0)).mpr
    rw [←same]
    change (∏ q∈S,abundance q)*w=y at ab
    linear_combination (x+1)*ab
  have next (j : ℕ) (short : j<m) (initial : ∀ i≤j, runVertex u i∈S) :
      runVertex u (j+1)∈S := by
    let A := (range (j+1)).image (runVertex u)
    let s := runVertex u j
    by_contra miss
    have sub : A⊆S := by
      intro q h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact initial i (by have := mem_range.mp hi; omega)
    have sm' : s∈A := mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
    have edgeOnly (r : ℕ) (hr : r∈(S \ A)) (q : ℕ) (hq : q∈A) (ed : q∣r+1) : q=s := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      have il := mem_range.mp hi
      by_cases h : i=j
      · subst i; rfl
      have mem : runVertex u (i+1)∈A := mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
      have prim := pr _ (sr (sub hq))
      have dv : runVertex u i ∣ runVertex u (i+1)+1 := ⟨2, by rw [runVertex_add,mul_comm]⟩
      have eq := unique _ prim (no2 (sub hq)) (no3 (sub hq)) _ (sr (mem_sdiff.mp hr).1) _ (sr (sub mem)) ed dv
      exact ((mem_sdiff.mp hr).2 (eq ▸ mem)).elim
    have far (r : ℕ) (hr : r∈S) (ed : s∣r+1) : 8*s≤r+1 := by
      obtain ⟨m,hm⟩ := ed
      by_contra! small
      have ml : m<8 := by
        by_contra! h
        exact small.not_ge (by rw [hm,mul_comm]; exact Nat.mul_le_mul_left _ h)
      have odd := (pr r (sr hr)).odd_of_ne_two (no2 hr)
      have so := (pr s (sr (sub sm'))).odd_of_ne_two (no2 (sub sm'))
      have mod := congrArg (·%3) hm
      rw [Nat.mul_mod,residue s (sub sm')] at mod
      obtain ⟨a,ha⟩ := odd
      obtain ⟨b,hb⟩ := so
      have rr := residue r hr
      have m2 : m=2 := by interval_cases m <;> simp at hm mod <;> omega
      rw [m2,mul_comm,←runVertex_add u j] at hm
      exact miss ((show r=runVertex u (j+1) by omega) ▸ hr)
    have leafMin (r : ℕ) (hr : r∈(S \ A)) (t : ℕ) (eq : r+1=2^t) : 2^(u+d)≤r+1 := by
      have gt := above r (mem_sdiff.mp hr).1
      have tu : u<t := by
        by_contra! bad
        have := Nat.pow_le_pow_right (by decide : 0<2) bad
        omega
      have ne : t≠u+1 := by
        intro h
        have rr : r=runVertex u 0 := by rw [h] at eq; rw [runVertex_zero]; omega
        exact (mem_sdiff.mp hr).2 (mem_image.mpr ⟨0,mem_range.mpr (by omega),rr.symm⟩)
      have big : u+d≤t := by
        by_contra! neg
        exact gap t (by omega) neg (leaf_odd hn (sr (mem_sdiff.mp hr).1) eq)
          ((show 2^t-1=r by omega) ▸ (mem_sdiff.mp hr).1)
      rw [eq]
      exact Nat.pow_le_pow_right (by decide) big
    have cap := erased_component_cap hn free sub sm' edgeOnly far
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤u+d)) leafMin
    have prefixEq : (∏ q∈A,abundance q)=(2:ℚ)^(j+1)*x/(s:ℚ) := by
      rw [prod_image (runVertex_strict (by omega : 0<u)).injective.injOn]
      exact runVertex_product u j
    have part := prod_sdiff (f:=abundance) sub
    rw [total,prefixEq] at part
    let K : ℚ := 2^(j+1)
    have se : (s:ℚ)=K*(x-1)+1 := by
      unfold s runVertex K x
      push_cast [Nat.cast_sub Nat.one_le_two_pow]
      rfl
    have spos : (0:ℚ)<s := by exact_mod_cast (show 0<s by unfold s runVertex; omega)
    have pe : 0<K*x/(s:ℚ) := by positivity
    change (∏ q∈(S \ A),abundance q)*(K*x/(s:ℚ))=_ at part
    have part' := (eq_div_iff pe.ne').mpr part
    have low := tailBound j short
    change (8*(K*(x-1)+1))/(8*(K*(x-1)+1)-2)*(3*((2:ℚ)^d*x)/(3*((2:ℚ)^d*x)-8)) <
      (x+1)*y/(x*y+1)/(K*x/(K*(x-1)+1)) at low
    rw [←se,←part'] at low
    have eight : ((8*s-1:ℕ):ℚ)=8*(s:ℚ)-1 := by
      rw [Nat.cast_sub (by have := (pr s (sr (sub sm'))).two_le; omega)]
      push_cast
      rfl
    unfold geometric at cap
    rw [eight,Nat.cast_pow,Nat.cast_ofNat,pow_add] at cap
    change (∏ q∈(S \ A),abundance q) ≤
      (8*(s:ℚ)-1+1)/(8*(s:ℚ)-1-1)*(3*(x*(2:ℚ)^d)/(3*(x*(2:ℚ)^d)-8)) at cap
    rw [sub_add_cancel,sub_sub,show (1:ℚ)+1=2 by norm_num,mul_comm x ((2:ℚ)^d)] at cap
    exact (low.not_ge cap)
  intro i bound
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact first
    | succ j => exact next j (by omega) (fun i hi => ih i (by omega) (by omega))

/-- When the next five possible Mersenne exponents are composite, a free
layer with an odd multiplier contains the first five doubling vertices. -/
theorem pure_layer_five_vertices {n u k w : ℕ} (hn : RegisteredNumber n)
    (umin : 6≤u) (kmin : 3≤k)
    (eqn : (2^u+1)*w=2^(u*k)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0)
    (gap : ∀ t, u+1<t → t<u+13 → Odd t → ¬t.Prime) :
    ∀ i ≤ 4, runVertex u i ∈ seedComponent n w := by
  apply pure_layer_run_of_gap (d:=13) (m:=4) hn umin kmin eqn div free
  · intro t lo hi odd member
    have q := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 _ (mem_filter.mp member).1
    exact gap t lo hi odd (Nat.prime_of_pow_sub_one_prime (by omega : t≠1) q).2
  · intro j short
    dsimp
    have x64 : (64:ℚ)≤2^u := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) umin
    have xxy : (2:ℚ)^u*2^u≤2^(u*(k-1)) := by
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by
        have h := Nat.mul_le_mul_left u (show 2≤k-1 by omega)
        omega)
    have klo : (2:ℚ)≤2^(j+1) := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : 1≤j+1)
    have khi : (2:ℚ)^(j+1)≤16 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : j+1≤4)
    simpa only [show (2:ℚ)^13=8192 by norm_num] using sparse_tail_gap x64 xxy klo khi

/-- A free layer with no other nearby Mersenne leaf forces all seven
initial doubling vertices. -/
theorem pure_layer_seven_vertices {n u k w : ℕ} (hn : RegisteredNumber n)
    (umin : 9≤u) (kmin : 3≤k)
    (eqn : (2^u+1)*w=2^(u*k)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0)
    (gap : ∀ t, u+1<t → t<u+9 → Odd t → 2^t-1∉seedComponent n w) :
    ∀ i ≤ 6, runVertex u i ∈ seedComponent n w := by
  apply pure_layer_run_of_gap (d:=9) (m:=6) hn (by omega) kmin eqn div free gap
  intro j short
  dsimp
  have x512 : (512:ℚ)≤2^u := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) umin
  have xxy : (2:ℚ)^u*2^u≤2^(u*(k-1)) := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by
      have h := Nat.mul_le_mul_left u (show 2≤k-1 by omega)
      omega)
  have klo : (2:ℚ)≤2^(j+1) := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : 1≤j+1)
  have khi : (2:ℚ)^(j+1)≤64 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : j+1≤6)
  simpa only [show (2:ℚ)^9=512 by norm_num] using sparse_tail_sharp_gap x512 xxy klo khi

end Erdos1052SeedBudget
