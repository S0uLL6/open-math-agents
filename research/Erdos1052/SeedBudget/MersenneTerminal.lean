import SeedBudget.InteriorCriterion

namespace Erdos1052SeedBudget

open Finset

private theorem mersenne_exponent_odd {s t : ℕ} (sp : s.Prime) (s3 : s≠3)
    (pure : s+1=2^t) : 2≤t ∧ Odd t := by
  have tq : 2 ≤ t := by
    by_contra! h
    have := sp.two_le
    interval_cases t <;> norm_num at pure <;> omega
  have ot : Odd t := by
    rcases Nat.even_or_odd t with ⟨z,hz⟩|odd
    · have powSplit : 2^t=2^z*2^z := by rw [hz,pow_add]
      have zp : 1 < 2^z := Nat.one_lt_pow (by omega) (by decide)
      have eq : s=(2^z-1)*(2^z+1) := by
        have diff : 2^z-1+1=2^z := by omega
        nlinarith only [pure,powSplit,diff,congrArg (fun u : ℕ => u*(2^z+1)) diff]
      have one := (Nat.prime_mul_iff.mp (eq ▸ sp))
      rcases one with ⟨_,h⟩|⟨_,h⟩
      · omega
      · have zz : 2^z=2 := by omega
        rw [zz] at powSplit
        exact False.elim (s3 (by omega))
    · exact odd
  exact ⟨tq,ot⟩

private theorem mersenne_layer_period {p k q j m s : ℕ} (pp : p.Prime) (op : Odd p)
    (qp : q.Prime) (q2 : q≠2) (root : q ∣ 2^(p^(k+1))+1) (old : ¬q ∣ 2^(p^k)+1)
    (edge : q-1=2^j*(s-1)) (pure : s+1=2^(m+1)) : p^(k+1) ∣ 2^m-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := -2
  have zz : (2:ZMod q) ≠ 0 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have powTest (a : ℕ) (oa : Odd a) : x^a=1 ↔ q ∣ 2^a+1 := by
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    change (- (2:ZMod q))^a=1 ↔ _
    rw [oa.neg_pow]
    constructor <;> intro e <;> linear_combination -e
  have od := (orderOf_dvd_of_pow_eq_one ((powTest _ (op.pow)).mpr root))
  obtain ⟨h,le,eq⟩ := (Nat.dvd_prime_pow pp).mp od
  have exactOrder : orderOf x=p^(k+1) := by
    by_cases small : h≤k
    · exact False.elim (old ((powTest _ op.pow).mp (orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow p small))))
    · rwa [show h=k+1 by omega] at eq
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (show x≠0 from neg_ne_zero.mpr zz))
  rw [exactOrder,edge] at dv
  have cop := (Nat.coprime_primes pp Nat.prime_two).mpr (fun eq => op.not_two_dvd_nat (eq ▸ dvd_refl p))
  have ds := ((cop.pow_left (k+1)).pow_right j).dvd_of_dvd_mul_left dv
  have ms : s-1=2*(2^m-1) := by
    rw [pow_succ] at pure
    have z := Nat.two_pow_pos m
    omega
  rw [ms] at ds
  exact (cop.pow_left (k+1)).dvd_of_dvd_mul_left ds

/-- A Mersenne starting prime whose run can lead to a seed for p^k
produces a positive even period of 2 strictly below Euler's totient of
one of the moduli p, ..., p^k. -/
theorem mersenne_terminal_short_period {p k s t : ℕ} (pp : p.Prime) (op : Odd p)
    (sp : s.Prime) (s3 : s≠3) (pure : s+1=2^t)
    (terminal : EndsAtSeed (p^k) s) :
    ∃ i < k, ∃ m : ℕ, 0 < m ∧ Even m ∧ m < p^i*(p-1) ∧ p^(i+1) ∣ 2^m-1 := by
  obtain ⟨q,j,qp,q2,q3,root,_,edge⟩ := terminal
  obtain ⟨tq,ot⟩ := mersenne_exponent_odd sp s3 pure
  induction k with
  | zero =>
    have d : q ∣ 3 := by simpa using root
    exact False.elim (q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp d))
  | succ k ih =>
    by_cases old : q ∣ 2^(p^k)+1
    · obtain ⟨i,lt,m,h⟩ := ih old
      exact ⟨i,lt.trans (Nat.lt_succ_self k),m,h⟩
    let d := p^k
    let m := t-1
    have tm : t=m+1 := by dsimp [m]; omega
    have mp : 0 < m := by omega
    have period := mersenne_layer_period pp op qp q2 root old edge (show s+1=2^(m+1) by rwa [←tm])
    have gap : d*(p-1)+d=d*p := by rw [←Nat.mul_add_one,Nat.sub_add_cancel pp.pos]
    obtain ⟨w,prod⟩ := (show 2^d+1 ∣ 2^(p^(k+1))+1 from by
      simpa only [pow_succ p,pow_mul,one_pow,d] using Odd.nat_add_dvd_pow_add_pow (2^d) 1 op)
    have qdw := (qp.dvd_mul.mp (prod ▸ root)).resolve_left old
    have wp : 0 < w := by by_contra! h; rw [show w=0 by omega,mul_zero] at prod; exact Nat.noConfusion prod
    have wlim : w ≤ 2^(d*(p-1)) := by
      change 2^(d*p)+1=(2^d+1)*w at prod
      rw [←gap,pow_add] at prod
      nlinarith only [prod,wp,Nat.two_pow_pos d]
    have qs : s ≤ q := by
      have h := Nat.mul_le_mul_right (s-1) (Nat.one_le_two_pow (n:=j))
      rw [one_mul,←edge] at h
      have := qp.two_le
      omega
    have wt := qs.trans ((Nat.le_of_dvd wp qdw).trans wlim)
    have mlt : m < d*(p-1) := by
      by_contra! bad
      have lo := Nat.pow_le_pow_right (by decide : 0<2) bad
      rw [tm,pow_succ] at pure
      have mpow := Nat.one_lt_pow mp.ne' (by decide : 1<2)
      omega
    exact ⟨k,Nat.lt_succ_self k,m,mp,by obtain ⟨z,hz⟩ := ot; exact ⟨z,by omega⟩,mlt,period⟩

/-- Full order of 2 at every prime-power layer rules out even arithmetic
terminal witnesses at Mersenne starting vertices. -/
theorem no_terminal_mersenne_of_full_order {p k s t : ℕ} (pp : p.Prime) (op : Odd p)
    (sp : s.Prime) (s3 : s≠3) (pure : s+1=2^t)
    (full : ∀ i < k, orderOf (2 : ZMod (p^(i+1))) = p^i*(p-1)) :
    ¬EndsAtSeed (p^k) s := by
  intro term
  obtain ⟨i,ik,m,mp,_,lt,dv⟩ := mersenne_terminal_short_period pp op sp s3 pure term
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [Nat.cast_sub (Nat.one_le_two_pow (n:=m)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at zero
  have one : (2 : ZMod (p^(i+1)))^m=1 := sub_eq_zero.mp zero
  have div := orderOf_dvd_of_pow_eq_one one
  rw [full i ik] at div
  exact (not_le_of_gt lt) (Nat.le_of_dvd mp div)

/-- On full-order prime powers the interior marked count alone bounds
the exponent uniformly, even while the base prime and height both vary. -/
theorem full_order_exponent_bound {n p k M : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (op : Odd p) (form : padicValNat 2 n=p^k)
    (full : ∀ i < k, orderOf (2 : ZMod (p^(i+1))) = p^i*(p-1))
    (mi : (interiorFactors n).card ≤ M) :
    padicValNat 2 n ≤ peelBound M (M+12) 1 := by
  classical
  obtain ⟨pr,absent,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sub : mersenneLeaves n ⊆ interiorFactors n := by
    intro s hs
    obtain ⟨e,t,pure⟩ := mem_mersenneLeaves.mp hs
    have res := (mem_uncharged_nonseed.mp (successor_subset n e)).1
    have sp := pr s res
    have s3 : s≠3 := fun eq => absent s res (by rw [eq]; decide)
    have t3 : 3≤t := by
      by_contra! h
      interval_cases t <;> norm_num at pure <;> have := sp.two_le <;> omega
    have d8 : 8 ∣ s+1 := pure ▸ pow_dvd_pow 2 t3
    have no := (mem_uncharged_nonseed.mp (successor_subset n e)).2.1
    have no3 : ¬3 ∣ s := fun d => s3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three sp).mp d).symm
    have mod3 : s%3=1 := by omega
    have mark : SimpleSeven s := ⟨by omega,Or.inl ⟨t,pure⟩⟩
    apply mem_interiorFactors.mpr
    refine ⟨mem_filter.mpr ⟨residual_prime_factor res,mark⟩,?_⟩
    rw [form]
    exact no_terminal_mersenne_of_full_order pp op sp s3 pure full
  have ml := (card_le_card sub).trans mi
  have eq : padicValNat 2 n=1*p^k := by simpa using form
  have om := odd_multiplier_registered hn.1 hn.2.1 hn.2.2.1 eq op.pow
  exact interior_cofactor_bound hn.1 hn.2.1 hn.2.2.1 mi (M+12) 1 (p^k) eq op.pow (by omega)

private theorem triangular_sum (B : Finset ℕ) (positive : ∀ x ∈ B, 0<x) :
    B.card*(B.card+1) ≤ 2*∑ x ∈ B, x := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert a B top ih =>
    have fresh : a ∉ B := fun h => (Nat.lt_irrefl a) (top a h)
    have pos := positive a (mem_insert_self _ _)
    have smaller := ih (fun x hx => positive x (mem_insert_of_mem hx))
    have sub : B ⊆ Ico 1 a := fun x hx => mem_Ico.mpr
      ⟨positive x (mem_insert_of_mem hx),top x hx⟩
    have size := card_le_card sub
    rw [Nat.card_Ico] at size
    rw [card_insert_of_notMem fresh,sum_insert fresh]
    nlinarith only [smaller,show B.card+1≤a by omega]

/-- The least even period bounds the total number of distinct Mersenne
starts in one layer quadratically. The bound also charges their shifts. -/
theorem mersenne_layer_count (S : Finset ℕ) (endpoint shift m : ℕ → ℕ)
    {p k : ℕ} (pp : p.Prime) (op : Odd p)
    (mark : ∀ s ∈ S, s%24=7 ∧ s.Prime ∧ s+1=2^(m s+1))
    (ends : ∀ s ∈ S, (endpoint s).Prime ∧ endpoint s≠2 ∧ endpoint s ∣ 2^(p^(k+1))+1 ∧
      ¬endpoint s ∣ 2^(p^k)+1 ∧ endpoint s-1=2^(shift s)*(s-1)) :
    let D := Nat.lcm 2 (orderOf (2 : ZMod (p^(k+1))))
    D*S.card*(S.card+1) + 2*∑ s ∈ S, shift s < 2*(p^k*(p-1)) := by
  classical
  let D := Nat.lcm 2 (orderOf (2 : ZMod (p^(k+1))))
  change D*S.card*(S.card+1) + _ < _
  have spec (s : ℕ) (hs : s ∈ S) : 0<m s ∧ D ∣ m s ∧ 2^(m s)≤s-1 := by
    obtain ⟨seven,sp,pure⟩ := mark s hs
    obtain ⟨qp,q2,root,old,edge⟩ := ends s hs
    obtain ⟨tq,ot⟩ := mersenne_exponent_odd sp (by omega) pure
    have mp : 0<m s := by omega
    have ev : 2 ∣ m s := by obtain ⟨u,hu⟩ := ot; exact ⟨u,by omega⟩
    have dv := mersenne_layer_period pp op qp q2 root old edge pure
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    rw [Nat.cast_sub (Nat.one_le_two_pow (n:=m s)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at zero
    have div := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp zero)
    rw [pow_succ] at pure
    exact ⟨mp,Nat.lcm_dvd ev div,by have := Nat.one_lt_pow mp.ne' (by decide : 1<2); omega⟩
  have budget := terminal_layer_budget S endpoint shift m (pow_pos pp.pos k) op pp.one_lt
    (fun s hs => (mark s hs).1) (fun s hs => (spec s hs).2.2) (by
      intro s hs
      obtain ⟨qp,_,root,old,edge⟩ := ends s hs
      exact ⟨qp,by simpa only [pow_succ p] using root,old,edge⟩)
  let idx := fun s => m s / D
  have eq (s : ℕ) (hs : s ∈ S) : idx s * D=m s := Nat.div_mul_cancel (spec s hs).2.1
  have inj : Set.InjOn idx S := by
    intro s hs t ht h
    have same : m s=m t := (eq s hs).symm.trans (h ▸ eq t ht)
    have ps := (mark s hs).2.2
    have pt := (mark t ht).2.2
    rw [same] at ps
    omega
  have tri := triangular_sum (S.image idx) (by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    have h := eq s hs
    have pos := (spec s hs).1
    by_contra! bad
    rw [show idx s=0 by omega,zero_mul] at h
    omega)
  rw [card_image_of_injOn inj,sum_image (f:=fun x : ℕ => x) inj] at tri
  have weighted := Nat.mul_le_mul_right D tri
  have sum : (∑ s ∈ S, idx s)*D=∑ s ∈ S,m s := by
    rw [sum_mul]
    exact sum_congr rfl eq
  change S.card*(S.card+1)*D ≤ (2*∑ s ∈ S,idx s)*D at weighted
  rw [Nat.mul_assoc 2,sum] at weighted
  rw [sum_add_distrib] at budget
  nlinarith only [weighted,budget]

end Erdos1052SeedBudget
