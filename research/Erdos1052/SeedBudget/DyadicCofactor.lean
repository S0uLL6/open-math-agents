import SeedBudget.PureParent
import SeedBudget.EvenShape

namespace Erdos1052SeedBudget
open Finset

/-- In higher mixed even branches the odd cofactor has at most one distinct
prime. Every initial cyclotomic cell now has positive ternary cost. -/
theorem dyadic_cofactor_at_most_one {n e v : ℕ} (hn : RegisteredNumber n) (emin : 3≤e)
    (odd : Odd v) (form : padicValNat 2 n=2^e*v) : v.primeFactors.card≤1 := by
  classical
  let u := 2^e
  have even : Even u := even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
  have umin : 8≤u := Nat.pow_le_pow_right (by decide : 0<2) emin
  let F := v.primeFactors
  let X := 2^u
  let z := 2^(padicValNat 2 n)+1
  have baseDiv : X+1∣z := seed_div odd form
  obtain ⟨sq,_⟩ := registered_even_seed hn (form ▸ even.mul_right v)
  have select (p : ℕ) (h : p∈F) : ∃ w, (X+1)*w=X^p+1 ∧ (X^p+1)∣z := by
    obtain ⟨_,pv,_⟩ := Nat.mem_primeFactors.mp h
    have op := odd.of_dvd_nat pv
    obtain ⟨b,hb⟩ := pv
    have ob := odd.of_dvd_nat (hb ▸ dvd_mul_left b p)
    obtain ⟨w,eq⟩ := (show X+1∣X^p+1 by simpa using Odd.nat_add_dvd_pow_add_pow X 1 op)
    refine ⟨w,eq.symm,?_⟩
    change (2^u)^p+1∣2^(padicValNat 2 n)+1
    rw [←pow_mul]
    exact seed_div ob (by rw [form,hb,mul_assoc])
  choose! w eq cell using select
  have div (p : ℕ) (h : p∈F) : w p∣z :=
    (dvd_mul_left (w p) (X+1)).trans ((dvd_of_eq (eq p h)).trans (cell p h))
  have ord (p : ℕ) (h : p∈F) (q : ℕ) (qp : q.Prime) (hit : q∣w p) :
      orderOf (-(X:ZMod q))=p :=
    layer_order (Nat.prime_of_mem_primeFactors h) (odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors h))
      qp hit (eq p h) (sq.squarefree_of_dvd (cell p h))
  have cop (p : ℕ) (h : p∈F) : (w p).Coprime (X+1) := by
    by_contra bad
    obtain ⟨q,qp,qd,qx⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact Nat.squarefree_iff_prime_squarefree.mp (sq.squarefree_of_dvd (cell p h)) q qp
      ((Nat.mul_dvd_mul qx qd).trans (dvd_of_eq (eq p h)))
  have distinct (p : ℕ) (h : p∈F) (r : ℕ) (k : r∈F) (ne : p≠r) : (w p).Coprime (w r) := by
    by_contra bad
    obtain ⟨q,qp,qd,qr⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact ne ((ord p h q qp qd).symm.trans (ord r k q qp qr))
  let c := fun p => componentCost n (w p)
  have budget : componentCost n (X+1) + ∑ p∈F,c p ≤14 :=
    disjoint_cell_budget hn F w baseDiv div cop distinct
  have bigEq (p : ℕ) (h : p∈F) : (2^u+1)*w p=2^(u*p)+1 := by
    simpa only [X,pow_mul] using eq p h
  have bigDiv (p : ℕ) (h : p∈F) : 2^(u*p)+1∣z := by simpa only [X,pow_mul] using cell p h
  have add (p : ℕ) (h : p∈F) : componentCost n (2^(u*p)+1) = componentCost n (X+1)+c p := by
    rw [←bigEq p h]
    exact componentCost_mul hn ((dvd_of_eq (bigEq p h)).trans (bigDiv p h))
  have positive (p : ℕ) (m : p∈F) := dyadic_layer_positive hn emin
    (Nat.prime_of_mem_primeFactors m).two_le (bigEq p m) (div p m)
  apply card_le_one.mpr
  intro p pm r rm
  by_contra ne
  have sub : ({p,r}:Finset ℕ)⊆F := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · exact h ▸ pm
    · exact (mem_singleton.mp h) ▸ rm
  have pair := sum_le_sum_of_subset (f:=c) sub
  simp only [mem_singleton,ne,not_false_eq_true,sum_insert,sum_singleton] at pair
  have cp : 0<c p := positive p pm
  have cr : 0<c r := positive r rm
  have cases := layer_costs hn (by omega : 5≤u) (Nat.prime_of_mem_primeFactors pm).pos (bigEq p pm) (bigDiv p pm)
  change c p=0 ∨ _ at cases
  have sat := add p pm
  omega

private theorem obstruction_at_layer {n e v p i : ℕ} (hn : RegisteredNumber n) (emin : 3≤e)
    (odd : Odd v) (form : padicValNat 2 n=2^e*v) (pp : p.Prime) (op : Odd p) (ipos : 1 ≤ i)
    (obstruction : (2^e*p^i)%3=2 ∨ (2^e*p^i)%5=4 ∨ (2^e*p^i)%10=6) :
    ¬p^(i+1)∣v := by
  intro dv
  let u := 2^e
  let z := 2^(padicValNat 2 n)+1
  have big : 8≤u := Nat.pow_le_pow_right (by decide : 0<2) emin
  have divides (d : ℕ) (hd : d∣v) : 2^(u*d)+1∣z := by
    obtain ⟨b,hb⟩ := hd
    exact seed_div (odd.of_dvd_nat (hb ▸ dvd_mul_left b d)) (by rw [form,hb,mul_assoc])
  have ofive := divides _ dv
  have four := divides (p^i) ((pow_dvd_pow p (by omega : i ≤ i+1)).trans dv)
  have one := divides p ((dvd_pow_self p (by omega : i+1≠0)).trans dv)
  obtain ⟨w,hw⟩ := seed_div (b:=u) op (show u*p=u*p from rfl)
  have wd := (dvd_mul_left w (2^u+1)).trans ((dvd_of_eq hw.symm).trans one)
  have pos := dyadic_layer_positive hn emin pp.two_le hw.symm wd
  have sat := (layer_costs hn (by omega : 5≤u) pp.pos hw.symm one).resolve_left pos.ne'
  have sub : 2^(u*p)+1∣2^(u*p^i)+1 := seed_div (b:=u*p) (w:=p^(i-1)) op.pow (show u*p^i=u*p*p^(i-1) by rw [mul_assoc,←pow_succ',Nat.sub_add_cancel ipos])
  have mono := componentCost_mono hn sub four
  have top := componentCost_le hn four
  have sat4 : componentCost n (2^(u*p^i)+1)=14 := by omega
  obtain ⟨t,ht⟩ := seed_div (b:=u*p^i) op (show u*p^(i+1)=u*p^i*p by rw [pow_succ,mul_assoc])
  have both := (dvd_of_eq ht.symm).trans ofive
  have add := componentCost_mul hn both
  have cap := componentCost_le hn both
  have free : componentCost n t=0 := by omega
  have cut : 8≤u*p^i := big.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))
  have eq : (2^(u*p^i)+1)*t=2^((u*p^i)*p)+1 := by rw [←ht,pow_succ,mul_assoc]
  exact (layer_positive_of_congruences hn cut obstruction pp.two_le eq
    ((dvd_mul_left t _).trans both)).ne' free

/-- A fifth power of an odd prime greater than five cannot divide the
odd cofactor of any higher even branch. -/
theorem dyadic_no_fifth_power {n e v p : ℕ} (hn : RegisteredNumber n) (emin : 3≤e)
    (odd : Odd v) (form : padicValNat 2 n=2^e*v) (pp : p.Prime) (pl : 5<p) :
    ¬p^5∣v := by
  let u := 2^e
  have op := pp.odd_of_ne_two (by omega)
  have cop3 : ¬3∣p := fun h => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h)
  have cop5 : ¬5∣p := fun h => (show 5≠p by omega) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp h)
  have m3 : p^4%3=1 := by
    rw [Nat.pow_mod]; have h := Nat.mod_lt p (by decide : 0<3)
    have cases : p%3=1 ∨ p%3=2 := by omega
    rcases cases with h|h <;> rw [h] <;> decide
  have m5 : p^4%5=1 := by
    rw [Nat.pow_mod]; have h := Nat.mod_lt p (by decide : 0<5)
    have cases : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
    rcases cases with h|h|h|h <;> rw [h] <;> decide
  have m10 : p^4%10=1 := by
    rw [Nat.pow_mod]; obtain ⟨a,ha⟩ := op
    have h := Nat.mod_lt p (by decide : 0<10)
    have cases : p%10=1 ∨ p%10=3 ∨ p%10=7 ∨ p%10=9 := by omega
    rcases cases with h|h|h|h <;> rw [h] <;> decide
  have obstruction : (u*p^4)%3=2 ∨ (u*p^4)%5=4 ∨ (u*p^4)%10=6 := by
    simpa only [Nat.mul_mod u (p^4),m3,m5,m10,mul_one,Nat.mod_mod] using dyadic_obstruction emin
  exact obstruction_at_layer hn emin odd form pp op (by decide : 1≤4) obstruction

/-- This includes the exceptional primes 3 and 5. -/
theorem dyadic_no_prime_fifth {n e v p : ℕ} (hn : RegisteredNumber n) (emin : 3≤e)
    (odd : Odd v) (form : padicValNat 2 n=2^e*v) (pp : p.Prime) : ¬p^5∣v := by
  by_cases pl : 5<p
  · exact dyadic_no_fifth_power hn emin odd form pp pl
  intro dv
  have pv := (dvd_pow_self p (by decide : 5≠0)).trans dv
  have op := odd.of_dvd_nat pv
  let u := 2^e
  have chooseIndex (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 4)
      (bad : (u*p^i)%3=2 ∨ (u*p^i)%5=4 ∨ (u*p^i)%10=6) : False :=
    obstruction_at_layer hn emin odd form pp op lo bad ((pow_dvd_pow _ (by omega)).trans dv)
  have cases : p=3 ∨ p=5 := by
    have lp := pp.two_le
    obtain ⟨t,ht⟩ := op
    omega
  rcases cases with rfl|rfl
  · have nz : ¬5∣u := fun h => (show ¬5∣2 by decide) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h)
    have m := Nat.mod_lt u (by decide : 0<5)
    have res : u%5=1 ∨ u%5=2 ∨ u%5=3 ∨ u%5=4 := by omega
    rcases res with h|h|h|h
    · apply chooseIndex 2 (by decide) (by decide); right; left; rw [Nat.mul_mod,h]; decide
    · apply chooseIndex 3 (by decide) (by decide); right; left; rw [Nat.mul_mod,h]; decide
    · apply chooseIndex 1 (by decide) (by decide); right; left; rw [Nat.mul_mod,h]; decide
    · apply chooseIndex 4 (by decide) (by decide); right; left; rw [Nat.mul_mod,h]; decide
  · have nz : ¬3∣u := fun h => (show ¬3∣2 by decide) (Nat.prime_three.dvd_of_dvd_pow h)
    have m := Nat.mod_lt u (by decide : 0<3)
    have res : u%3=1 ∨ u%3=2 := by omega
    rcases res with h|h
    · apply chooseIndex 1 (by decide) (by decide); left; rw [Nat.mul_mod,h]; decide
    · apply chooseIndex 2 (by decide) (by decide); left; rw [Nat.mul_mod,h]; decide

theorem higher_even_exponent_shape {n e v : ℕ} (hn : RegisteredNumber n) (emin : 3≤e)
    (odd : Odd v) (form : padicValNat 2 n=2^e*v) :
    v=1 ∨ ∃ p k : ℕ, p.Prime ∧ 1≤k ∧ k≤4 ∧ v=p^k := by
  by_cases one : v=1
  · exact Or.inl one
  right
  obtain ⟨p,pp,pv⟩ := Nat.exists_prime_and_dvd one
  have nz : v≠0 := by obtain ⟨b,h⟩ := odd; omega
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pv,nz⟩
  have ct := dyadic_cofactor_at_most_one hn emin odd form
  have eq : v.primeFactors={p} := by
    ext q
    exact ⟨fun h => mem_singleton.mpr ((card_le_one.mp ct) q h p pm),fun h => (mem_singleton.mp h) ▸ pm⟩
  have prod := Nat.prod_primeFactors_pow_factorization nz
  rw [eq,prod_singleton] at prod
  have lo := pp.factorization_pos_of_dvd nz pv
  refine ⟨p,v.factorization p,pp,lo,?_,prod⟩
  by_contra! bad
  exact dyadic_no_prime_fifth hn emin odd form pp (prod ▸ pow_dvd_pow p bad)

end Erdos1052SeedBudget
