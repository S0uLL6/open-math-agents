import SeedBudget.ComponentBranches
import SeedBudget.InteriorOnly
import Mathlib.Algebra.Order.Field.GeomSum

namespace Erdos1052SeedBudget

open Finset
open ForestSix

/-- Below the square of the lower scale, a vertex of a free layer
has affine form in that scale with a power-of-two coefficient. -/
theorem pure_layer_affine_below_square {n u k w : ℕ} (hn : RegisteredNumber n)
    (umin : 3≤u) (kmin : 2≤k)
    (eqn : (2^u+1)*w=2^(u*k)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0) :
    ∀ q∈seedComponent n w, q<2^u*2^u →
      ∃ j B : ℕ, 0<B ∧ B<2^j ∧ q+B=2^j*2^u := by
  classical
  let S := seedComponent n w
  let x : ℕ := 2^u
  have above : ∀ s∈S, x<s := (pure_layer_info hn umin kmin eqn div free).2.2.1
  have pr (q : ℕ) (hq : q∈S) : q.Prime :=
    (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 q (mem_filter.mp hq).1
  have balance := seed_component_balance hn div
  rw [free,pow_zero,mul_one] at balance
  have closed {q r : ℕ} (hq : q∈S) (rp : r.Prime) (r2 : r≠2) (ed : r∣q+1) : r∈S := by
    have hit := (ed.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hq)).trans
      (dvd_mul_left (∏ q∈S,(q+1)) w)
    rw [balance] at hit
    rcases rp.dvd_mul.mp hit with h|h
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
        (rp.dvd_of_dvd_pow h))).elim
    · obtain ⟨v,hv,rv⟩ := (rp.prime.dvd_finsetProd_iff id).mp h
      exact ((Nat.prime_dvd_prime_iff_eq rp (pr v hv)).mp rv) ▸ hv
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro mem small
    let e := (q+1).factorization 2
    let D := successorOddPart q
    have split : 2^e*D=q+1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    have dp : 0<D := Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)
    have dn : ¬2∣D := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
    have span : x<q := above q mem
    have power : 1<2^e := by
      have q2 : q≠2 := by
        have two : 2≤x := Nat.le_self_pow (by omega) 2
        omega
      obtain ⟨a,ha⟩ := (pr q mem).odd_of_ne_two q2
      by_contra! h
      have one : 2^e=1 := by have := Nat.one_le_two_pow (n:=e); omega
      rw [one,one_mul] at split
      omega
    by_cases leaf : D=1
    · rw [leaf,mul_one] at split
      have high : u<e := by
        by_contra! low
        have pw := Nat.pow_le_pow_right (by decide : 0<2) low
        change 2^e≤x at pw
        omega
      refine ⟨e-u,1,by decide,?_,?_⟩
      · exact Nat.one_lt_pow (by omega) (by decide)
      · rw [←pow_add, Nat.sub_add_cancel high.le,split]
    · let r := D.minFac
      have rp : r.Prime := Nat.minFac_prime leaf
      have rd : r∣D := Nat.minFac_dvd _
      have dD : D∣q+1 := split ▸ dvd_mul_left D _
      have rm := closed mem rp (fun eq => dn (eq ▸ rd)) (rd.trans dD)
      have dr : D=r := by
        obtain ⟨v,hv⟩ := rd
        have vpos : 0<v := by by_contra! no; simp [show v=0 by omega] at hv; omega
        by_contra notSame
        have v1 : v≠1 := by intro he; simp [he] at hv; exact notSame hv
        let t := v.minFac
        have tp : t.Prime := Nat.minFac_prime v1
        have tv : t∣v := Nat.minFac_dvd _
        have td : t∣D := hv ▸ tv.trans (dvd_mul_left v r)
        have tm := closed mem tp (fun eq => dn (eq ▸ td)) (td.trans dD)
        have prod : r*t∣D := hv ▸ Nat.mul_dvd_mul_left r tv
        have min := Nat.le_of_dvd dp prod
        have bound := Nat.le_of_dvd (Nat.succ_pos q) dD
        change q<x*x at small
        have gap := Nat.mul_lt_mul'' (above r rm) (above t tm)
        omega
      rw [dr] at split
      have twice := Nat.mul_le_mul_right r (show 2≤2^e by omega)
      have rlt : r<q := by have := rp.two_le; omega
      obtain ⟨j,B,bpos,bsmall,affine⟩ := ih r rlt rm (rlt.trans small)
      refine ⟨e+j,2^e*B+1,by omega,?_,?_⟩
      · rw [pow_add]
        have delta := Nat.mul_le_mul_left (2^e) (show B+1≤2^j by omega)
        rw [mul_add,mul_one] at delta
        omega
      · rw [pow_add]
        change r+B=2^j*x at affine
        change q+(2^e*B+1)=(2^e*2^j)*x
        rw [mul_assoc,←affine,mul_add,split]
        omega

/-- Distinct roots of the second square cell lie in the same residue class
modulo p², by the order of minus 2^b at each root. -/
theorem even_square_cell_root_spacing {n b p w q : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (op : Odd p) (bpos : 0<b) (even : Even b) (form : padicValNat 2 n=b*p^2)
    (key : (2^(b*p)+1)*w=2^(b*p^2)+1) (qp : q.Prime) (qd : q∣w) : p^2∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have hit := qd.trans ((dvd_mul_left w (2^(b*p)+1)).trans (dvd_of_eq key))
  have q2 : q≠2 := by
    intro e
    have pow : 2∣2^(b*p^2) :=
      dvd_pow_self 2 (Nat.mul_ne_zero bpos.ne' (pow_ne_zero _ pp.ne_zero))
    rw [e] at hit
    omega
  have sq : Squarefree (2^(b*p^2)+1) := by
    have ev : Even (padicValNat 2 n) := form ▸ even.mul_right (p^2)
    simpa only [form] using (registered_even_seed hn ev).1
  have old : ¬q∣2^(b*p)+1 := fun h =>
    (Nat.squarefree_iff_prime_squarefree.mp sq) q qp (key ▸ Nat.mul_dvd_mul h qd)
  let X := -((2:ZMod q)^b)
  have test (a : ℕ) (oa : Odd a) : X^a=1 ↔ q∣2^(b*a)+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,pow_mul,Nat.cast_pow,Nat.cast_pow]
    dsimp [X]
    rw [oa.neg_pow]
    constructor <;> intro h <;> simp only [Nat.cast_one] at h ⊢ <;> linear_combination -h
  obtain ⟨i,bound,shape⟩ := (Nat.dvd_prime_pow pp).mp
    (orderOf_dvd_of_pow_eq_one ((test _ op.pow).mpr hit))
  have eq : i=2 := by
    by_contra wrong
    have di : orderOf X∣p := by rw [shape]; simpa using pow_dvd_pow p (show i≤1 by omega)
    exact old ((test _ op).mp (orderOf_dvd_iff_pow_eq_one.mp di))
  have nz : (2:ZMod q)≠0 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  simpa only [shape,eq] using orderOf_dvd_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one (show X≠0 from neg_ne_zero.mpr (pow_ne_zero _ nz)))

/-- Each root of a free height-two square cell has size at least on
the scale p(2^(4p)−1)/16, not merely on the polynomial order scale. -/
theorem four_square_free_root_lower {n p w q : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (op : Odd p) (form : padicValNat 2 n=4*p^2)
    (key : (2^(4*p)+1)*w=2^(4*p^2)+1) (free : componentCost n w=0)
    (qp : q.Prime) (qd : q∣w) : p*(2^(4*p)-1)<16*q := by
  let x : ℕ := 2^(4*p)
  change p*(x-1)<16*q
  have px : p≤x := p.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  have x1 : 1≤x := Nat.one_le_two_pow
  by_cases small : q<x*x
  · have ev : Even (padicValNat 2 n) := form ▸ (show Even (4:ℕ) by decide).mul_right (p^2)
    have div : w∣2^(padicValNat 2 n)+1 := form.symm ▸ ((dvd_mul_left w (2^(4*p)+1)).trans (dvd_of_eq key))
    have root : q∈seedRoots n := mem_erase.mpr
      ⟨fun e => (registered_even_seed hn ev).2 (e ▸ qd.trans div),
        Nat.mem_primeFactors.mpr ⟨qp,qd.trans div,by positivity⟩⟩
    have mem : q∈seedComponent n w := mem_filter.mpr
      ⟨(seed_root_position hn root).1,by rwa [componentRoot_of_seed hn root]⟩
    have expanded : (2^(4*p)+1)*w=2^((4*p)*p)+1 := by
      simpa only [pow_two,mul_assoc] using key
    obtain ⟨j,B,b1,bA,hform⟩ := pure_layer_affine_below_square hn (by have := pp.two_le; omega)
      pp.two_le expanded div free q mem small
    let A : ℕ := 2^j
    change q+B=A*x at hform
    change B<A at bA
    have pd := (dvd_pow_self p (by decide : 2≠0)).trans
      (even_square_cell_root_spacing hn pp op (by decide) (by decide : Even (4:ℕ)) form key qp qd)
    let : Fact p.Prime := ⟨pp⟩
    have q1 := (ZMod.natCast_eq_zero_iff _ _).mpr pd
    rw [Nat.cast_sub (show 1≤q by have := qp.two_le; omega),Nat.cast_one,sub_eq_zero] at q1
    have xf : (x:ZMod p)=16 := by
      dsimp [x]
      rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul,ZMod.pow_card]
      norm_num
    have hf := congrArg (fun t : ℕ => (t:ZMod p)) hform
    push_cast at hf
    rw [q1,xf] at hf
    have c : B+1≤16*A := by omega
    have z : ((16*A-(B+1):ℕ):ZMod p)=0 := by
      rw [Nat.cast_sub c]
      push_cast
      linear_combination -hf
    have pA : p≤16*A := (Nat.le_of_dvd (by omega : 0<16*A-(B+1))
      ((ZMod.natCast_eq_zero_iff _ _).mp z)).trans (Nat.sub_le _ _)
    have ax := congrArg (A*·) (Nat.sub_add_cancel x1)
    rw [mul_add,mul_one] at ax
    have lo := Nat.mul_le_mul_right (x-1) pA
    rw [mul_assoc] at lo
    omega
  · have mul := Nat.mul_le_mul px (Nat.sub_le x 1)
    have q2 := qp.two_le
    omega

/-- At the natural scale 2^(4p)−1, the total reciprocal contribution
of the square-cell roots is at most 33/p. -/
theorem four_square_free_root_mass {n p w : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (op : Odd p) (form : padicValNat 2 n=4*p^2)
    (key : (2^(4*p)+1)*w=2^(4*p^2)+1) (free : componentCost n w=0) :
    (∑ q∈w.primeFactors, ((2^(4*p)-1 : ℕ):ℚ)/q)≤33/(p:ℚ) := by
  classical
  let x : ℕ := 2^(4*p)
  let D := x-1
  let R := w.primeFactors
  let L := R.filter (fun q => q<p^2*D)
  have px : p<x := p.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  have x1 : 1≤x := Nat.one_le_two_pow
  have d0 : 0<D := by dsimp [D]; have := pp.two_le; omega
  have dcast : (0:ℚ)<D := by exact_mod_cast d0
  have ppos : (0:ℚ)<p := by exact_mod_cast pp.pos
  have ppCast : (1:ℚ)<p := by exact_mod_cast pp.one_lt
  have p2x : p^2≤x := (show p^2≤2*p^2+1 by omega).trans
    ((Nat.two_mul_sq_add_one_le_two_pow_two_mul p).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
  have ev : Even (padicValNat 2 n) := form ▸ (show Even (4:ℕ) by decide).mul_right (p^2)
  have div : w∣2^(padicValNat 2 n)+1 := form.symm ▸ ((dvd_mul_left w (2^(4*p)+1)).trans (dvd_of_eq key))
  have wx : (x+1)*w=x^p+1 := by simpa only [x,pow_mul,pow_two,mul_assoc] using key
  have expanded : (2^(4*p)+1)*w=2^((4*p)*p)+1 := by
    simpa only [pow_two,mul_assoc] using key
  have info := pure_layer_info hn (by have := pp.two_le; omega) pp.two_le expanded div free
  have prime {q : ℕ} (hq : q∈R) : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hit {q : ℕ} (hq : q∈R) : q∣w := Nat.dvd_of_mem_primeFactors hq
  have inside {q : ℕ} (hq : q∈R) : q∈seedComponent n w := by
    have root : q∈seedRoots n := mem_erase.mpr
      ⟨fun e => (registered_even_seed hn ev).2 (e ▸ (hit hq).trans div),
        Nat.mem_primeFactors.mpr ⟨prime hq,(hit hq).trans div,by positivity⟩⟩
    exact mem_filter.mpr ⟨(seed_root_position hn root).1,by
      rw [componentRoot_of_seed hn root]
      exact hit hq⟩
  have spacing {q : ℕ} (hq : q∈R) : 1 ≡ q [MOD p^2] :=
    (Nat.modEq_iff_dvd' (prime hq).one_lt.le).mpr
      (even_square_cell_root_spacing hn pp op (by decide) (by decide : Even (4:ℕ)) form key (prime hq) (hit hq))
  have wpos : 0<w := by
    by_contra! h
    simp [show w=0 by omega] at wx
  have wlt : w<x^p := by
    by_contra! h
    have m := Nat.mul_le_mul_left (x+1) h
    rw [wx,add_mul,one_mul] at m
    have big : 1<x*x^p := by
      have := Nat.le_mul_of_pos_right x (by positivity : 0<x^p)
      have := pp.two_le
      omega
    omega
  have card : R.card<p := by
    have lower : x^R.card ≤ ∏ q∈R,q := by
      rw [←Finset.prod_const]
      exact Finset.prod_le_prod' fun q hq => (info.2.2.1 q (inside hq)).le
    have upper : (∏ q∈R,q)≤w := Nat.le_of_dvd wpos (Nat.prod_primeFactors_dvd w)
    by_contra! bad
    have := Nat.pow_le_pow_right (by omega : 0<x) bad
    omega
  have low_sub : L⊆R := filter_subset _ _
  have forms (q : ℕ) (hq : q∈L) : ∃ j B : ℕ, 0<B ∧ B<2^j ∧ q+B=2^j*x := by
    have qcut := (mem_filter.mp hq).2
    change q<p^2*D at qcut
    have le : p^2*D≤x*x := Nat.mul_le_mul p2x (Nat.sub_le x 1)
    have small : q<x*x := by omega
    exact pure_layer_affine_below_square hn (by have := pp.two_le; omega) pp.two_le
      expanded div free q (inside (low_sub hq)) small
  choose! j B bpos bsmall affine using forms
  have band_lo (q : ℕ) (hq : q∈L) : 2^(j q)*D<q := by
    have eq := affine q hq
    have times := congrArg (2^(j q)*·) (Nat.sub_add_cancel x1)
    rw [mul_add,mul_one] at times
    change 2^(j q)*D+2^(j q)=2^(j q)*x at times
    have small := bsmall q hq
    omega
  have band_cap (q : ℕ) (hq : q∈L) : 2^(j q)<p^2 := by
    by_contra! h
    have prod := Nat.mul_le_mul_right D h
    have start := band_lo q hq
    have stop := (mem_filter.mp hq).2
    exact (stop.not_ge (prod.trans start.le))
  have jinj : Set.InjOn j (↑L) := by
    intro q hq r hr same
    have qm := low_sub hq
    have rm := low_sub hr
    have aq := affine q hq
    have ar := affine r hr
    have bq := bsmall q hq
    have br := bsmall r hr
    have cap := band_cap q hq
    rw [←same] at ar br
    have mod := (spacing qm).symm.trans (spacing rm)
    rcases lt_trichotomy q r with lo|eq|hi
    · have dvd := (Nat.modEq_iff_dvd' lo.le).mp mod
      have := Nat.le_of_dvd (by omega : 0<r-q) dvd
      omega
    · exact eq
    · have dvd := (Nat.modEq_iff_dvd' hi.le).mp mod.symm
      have := Nat.le_of_dvd (by omega : 0<q-r) dvd
      omega
  have low_sum : (∑ q∈L,(D:ℚ)/q)≤32/(p:ℚ) := by
    by_cases empty : L=∅
    · simp [empty]
      positivity
    have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    let J := L.image j
    have jm : J.Nonempty := nonempty.image j
    let m := J.min' jm
    obtain ⟨r,rl,jr⟩ := mem_image.mp (min'_mem J jm)
    have min_scale : p≤16*2^m := by
      have qr := four_square_free_root_lower hn pp op form key free (prime (low_sub rl)) (hit (low_sub rl))
      have af := affine r rl
      change p*D<16*r at qr
      rw [jr] at af
      by_contra! h
      have mlt := Nat.mul_le_mul_right x (show 16*2^m+1≤p by omega)
      have rel := congrArg (p*·) (Nat.sub_add_cancel x1)
      rw [mul_add,mul_one] at rel
      nlinarith only [mlt,rel,af,qr,px,Nat.zero_le (B r)]
    have sub : J⊆Ico m (J.sup id+1) := fun z hz =>
      mem_Ico.mpr ⟨min'_le J z hz, Nat.lt_succ_of_le (Finset.le_sup (f:=id) hz)⟩
    have geom := geom_sum_Ico_le_of_lt_one (K:=ℚ) (x:=1/2) (m:=m) (n:=J.sup id+1)
      (by norm_num) (by norm_num)
    calc
      _ ≤ ∑ q∈L, (1/2:ℚ)^(j q) := by
        apply Finset.sum_le_sum
        intro q hq
        have qp' : (0:ℚ)<q := by exact_mod_cast (prime (low_sub hq)).pos
        have h : (2:ℚ)^j q * D ≤ q := by exact_mod_cast (band_lo q hq).le
        rw [div_pow,one_pow,div_le_div_iff₀ qp' (by positivity)]
        nlinarith only [h]
      _ = ∑ i∈J, (1/2:ℚ)^i := by rw [Finset.sum_image jinj]
      _ ≤ ∑ i∈Ico m (J.sup id+1), (1/2:ℚ)^i :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ (1/2:ℚ)^m/(1-1/2) := geom
      _ ≤ 32/(p:ℚ) := by
        have f : (p:ℚ)≤16*2^m := by exact_mod_cast min_scale
        rw [div_pow,one_pow,div_div,div_le_div_iff₀ (by positivity) ppos]
        linarith
  have high_sum : (∑ q∈R\L,(D:ℚ)/q)≤1/(p:ℚ) := by
    calc
      _ ≤ ∑ _q∈R\L, (1:ℚ)/(p:ℚ)^2 := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨qm,out⟩ := mem_sdiff.mp hq
        have stop : p^2*D≤q := by by_contra! lt; exact out (mem_filter.mpr ⟨qm,lt⟩)
        have plus : (0:ℚ)<q := by exact_mod_cast (prime qm).pos
        have mul : (p:ℚ)^2*D≤q := by exact_mod_cast stop
        rw [div_le_div_iff₀ plus (by positivity)]
        nlinarith only [mul]
      _ = ((R\L).card:ℚ)/((p:ℚ)^2) := by simp [div_eq_mul_inv]
      _ ≤ 1/(p:ℚ) := by
        have c : ((R\L).card:ℚ)≤p := by
          exact_mod_cast ((Finset.card_le_card (sdiff_subset : R\L⊆R)).trans card.le)
        rw [div_le_div_iff₀ (by positivity) ppos]
        nlinarith only [mul_le_mul_of_nonneg_right c ppos.le]
  change (∑ q∈R,(D:ℚ)/q)≤33/(p:ℚ)
  rw [←sum_sdiff low_sub]
  linarith [show (33:ℚ)/p=32/(p:ℚ)+1/(p:ℚ) by ring]

private theorem finite_product_reciprocal (S : Finset ℕ) (f : ℕ → ℚ)
    (pos : ∀ q∈S,0≤f q) :
    (1-(∑ q∈S,f q))*(∏ q∈S,(1+f q))≤1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have fa := pos a (mem_insert_self _ _)
    have each (q : ℕ) (hq : q∈S) := pos q (mem_insert_of_mem hq)
    have total := sum_nonneg each
    have pr : 0≤∏ q∈S,(1+f q) := Finset.prod_nonneg fun q hq => by linarith [each q hq]
    rw [sum_insert ha,prod_insert ha,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ pr).trans (ih each)
    nlinarith only [mul_nonneg fa total,sq_nonneg (f a)]

/-- The multiplicative abundance of the roots themselves has uniformly
small excess compared with the full free cell's excess. -/
theorem four_square_free_root_abundance {n p w : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (op : Odd p) (large : 67≤p) (form : padicValNat 2 n=4*p^2)
    (key : (2^(4*p)+1)*w=2^(4*p^2)+1) (free : componentCost n w=0) :
    (∏ q∈w.primeFactors,abundance q)≤1+66/((p:ℚ)*((2^(4*p)-1 : ℕ):ℚ)) := by
  let R := w.primeFactors
  let D := ((2^(4*p)-1 : ℕ):ℚ)
  let f (q : ℕ) : ℚ := 1/q
  let σ := ∑ q∈R,f q
  have dp : (1:ℚ)≤D := by
    change (1:ℚ)≤((2^(4*p)-1 : ℕ):ℚ)
    exact_mod_cast (show 1≤2^(4*p)-1 by
      have := Nat.one_lt_two_pow (show 4*p≠0 by omega)
      omega)
  have pbig : (67:ℚ)≤p := by exact_mod_cast large
  have pd : 0<(p:ℚ)*D := by positivity
  have total := four_square_free_root_mass hn pp op form key free
  change (∑ q∈R,D/q)≤33/(p:ℚ) at total
  have mass : D*σ≤33/p := by
    dsimp only [σ]
    rw [mul_sum]
    simpa only [f,mul_one_div] using total
  have cap : σ≤33/((p:ℚ)*D) := by
    rw [←div_div,le_div_iff₀ (by linarith)]
    simpa only [mul_comm σ D] using mass
  have half : σ≤1/2 := cap.trans (by
    rw [div_le_iff₀ pd]
    nlinarith only [mul_nonneg (show 0≤(p:ℚ) by linarith) (show 0≤D-1 by linarith),pbig])
  have product := finite_product_reciprocal R f (fun _ _ => by positivity)
  have eq : (∏ q∈R,(1+f q))=∏ q∈R,abundance q := by
    apply Finset.prod_congr rfl
    intro q qm
    have hp : (0:ℚ)<q := by exact_mod_cast (Nat.prime_of_mem_primeFactors qm).pos
    rw [abundance_eq]
    dsimp [f]
    rw [add_div,div_self hp.ne']
  rw [eq] at product
  change (1-σ)*(∏ q∈R,abundance q)≤1 at product
  have hσ : 0≤σ := Finset.sum_nonneg fun _ _ => by positivity
  have inv := (le_div_iff₀ (show (0:ℚ)<1-σ by linarith)).mpr
    (by simpa only [mul_comm] using product)
  apply inv.trans
  rw [div_le_iff₀ (show (0:ℚ)<1-σ by linarith)]
  have haux := mul_nonneg hσ (show (0:ℚ)≤1-2*σ by linarith)
  have hcap : 2*σ≤66/((p:ℚ)*D) := by
    rw [show 66/((p:ℚ)*D)=2*(33/((p:ℚ)*D)) by ring]
    exact mul_le_mul_of_nonneg_left cap (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hcap (show 0≤1-σ by linarith)
  nlinarith only [haux,hmul]

/-- Removing every seed root of a large free square cell leaves more
than half its natural abundance scale in the internal vertices. -/
theorem four_square_free_internal_excess {n p w : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (op : Odd p) (large : 1024≤p) (form : padicValNat 2 n=4*p^2)
    (key : (2^(4*p)+1)*w=2^(4*p^2)+1) (free : componentCost n w=0) :
    1+1/(2*(2:ℚ)^(4*p)) < ∏ q∈seedComponent n w \ w.primeFactors,abundance q := by
  let R := w.primeFactors
  let S := seedComponent n w
  let x : ℚ := 2^(4*p)
  let y : ℚ := 2^(4*p*(p-1))
  have xbig : (8:ℚ)≤x := by
    dsimp [x]
    simpa only [show (2:ℚ)^3=8 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 3≤4*p by omega))
  have xy : x*x≤y := by
    dsimp [x,y]
    rw [←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have h := Nat.mul_le_mul_left (4*p) (show 2≤p-1 by omega)
    omega
  have div : w∣2^(padicValNat 2 n)+1 :=
    form.symm ▸ ((dvd_mul_left w (2^(4*p)+1)).trans (dvd_of_eq key))
  have ev : Even (padicValNat 2 n) := form ▸ (show Even (4:ℕ) by decide).mul_right (p^2)
  have sub : R⊆S := by
    intro q qm
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm
    have root : q∈seedRoots n := mem_erase.mpr
      ⟨fun e => (registered_even_seed hn ev).2 (e ▸ qd.trans div),
        Nat.mem_primeFactors.mpr ⟨qp,qd.trans div,by positivity⟩⟩
    exact mem_filter.mpr ⟨(seed_root_position hn root).1,by
      rw [componentRoot_of_seed hn root]; exact qd⟩
  have expanded : (2^(4*p)+1)*w=2^((4*p)*p)+1 := by
    simpa only [pow_two,mul_assoc] using key
  have info := (pure_layer_info hn (by omega) pp.two_le expanded div free).2.2.2
  change (∏ q∈S,abundance q)*(w:ℚ)=y at info
  have xyw : (x+1)*(w:ℚ)=x*y+1 := by
    have e := congrArg (fun z : ℕ => (z:ℚ)) expanded
    push_cast at e
    have ex : (4*p)*p=4*p+4*p*(p-1) := calc
      _ = (4*p)*(1+(p-1)) := by rw [show 1+(p-1)=p by omega]
      _ = _ := by ring
    rwa [ex,pow_add] at e
  have totals : (∏ q∈S,abundance q)=(x+1)*y/(x*y+1) := by
    apply (eq_div_iff (by positivity : x*y+1≠0)).mpr
    rw [←xyw]
    linear_combination (x+1)*info
  have lower : 1+3/(4*x)<(∏ q∈S,abundance q) := by
    rw [totals,lt_div_iff₀ (by positivity : 0<x*y+1)]
    have hx : 0<x := by linarith
    have ybig : (64:ℚ)≤y := by nlinarith [sq_nonneg (x-8)]
    have prod := mul_le_mul_of_nonneg_left ybig hx.le
    field_simp
    nlinarith only [prod,xbig]
  have cap := four_square_free_root_abundance hn pp op (by omega) form key free
  have D : ((2^(4*p)-1 : ℕ):ℚ)=x-1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [D] at cap
  have pbig : (1024:ℚ)≤p := by exact_mod_cast large
  have rootcap : (∏ q∈R,abundance q)≤1+1/(7*x) := by
    apply cap.trans
    apply add_le_add_right
    rw [div_le_div_iff₀ (by
      exact mul_pos (by linarith) (by linarith) : 0<(p:ℚ)*(x-1)) (by linarith : 0<7*x)]
    nlinarith only [mul_nonneg (show 0≤(p:ℚ)-1024 by linarith) (show 0≤x-1 by linarith),xbig]
  change 1+1/(2*x)<∏ q∈S \ R,abundance q
  by_contra! fail
  have nonneg : 0≤∏ q∈R,abundance q :=
    Finset.prod_nonneg fun q _ => by rw [abundance_eq]; positivity
  have prod := mul_le_mul fail rootcap nonneg (by positivity : 0≤1+1/(2*x))
  rw [prod_sdiff sub] at prod
  have strict : (1+1/(2*x))*(1+1/(7*x))<1+3/(4*x) := by
    have hx : 0<x := by linarith
    field_simp
    nlinarith only [xbig,sq_nonneg (x-2)]
  exact (lower.trans_le prod).not_ge strict.le

end Erdos1052SeedBudget
