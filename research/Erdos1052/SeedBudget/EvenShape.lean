import SeedBudget.ExponentShape

namespace Erdos1052SeedBudget

open Finset

/-- Add the ternary costs of disjoint divisors of a single seed. -/
private theorem disjoint_cell_budget {n b : ℕ} (hn : RegisteredNumber n)
    (F : Finset ℕ) (w : ℕ → ℕ) (old : b ∣ 2^(padicValNat 2 n)+1)
    (hit : ∀ p∈F, w p ∣ 2^(padicValNat 2 n)+1)
    (base : ∀ p∈F, (w p).Coprime b)
    (disj : ∀ p∈F, ∀ r∈F, p≠r → (w p).Coprime (w r)) :
    componentCost n b + ∑ p∈F, componentCost n (w p) ≤ 14 := by
  classical
  have product (T : Finset ℕ) (sub : T⊆F) :
      (b*∏ p∈T,w p) ∣ 2^(padicValNat 2 n)+1 ∧
      componentCost n (b*∏ p∈T,w p) = componentCost n b + ∑ p∈T,componentCost n (w p) := by
    induction T using Finset.induction_on with
    | empty => simpa using old
    | @insert p T fresh ih =>
      have hp := sub (mem_insert_self p T)
      have rest : T⊆F := fun _ h => sub (mem_insert_of_mem h)
      obtain ⟨oldDiv,oldCost⟩ := ih rest
      have cp := Nat.coprime_prod_right_iff.mpr
        (fun r (hr : r∈T) => disj p hp r (rest hr) (fun e => fresh (e ▸ hr)))
      have cop := Nat.coprime_mul_iff_right.mpr ⟨base p hp,cp⟩
      have div := cop.mul_dvd_of_dvd_of_dvd (hit p hp) oldDiv
      have add := componentCost_mul hn div
      rw [oldCost] at add
      rw [prod_insert fresh,sum_insert fresh,mul_left_comm]
      exact ⟨div,by omega⟩
  obtain ⟨div,add⟩ := product F Subset.rfl
  exact add ▸ componentCost_le hn div

theorem componentCost_seventeen {n : ℕ} (hn : RegisteredNumber n)
    (div : 17∣2^(padicValNat 2 n)+1) : componentCost n 17=2 := by
  let c := componentCost n 17
  obtain ⟨b,lo,hi⟩ := component_bounds hn div
  change 17≤2^b*3^c at lo
  change 2^b*3^c*4194304<17*4782969 at hi
  have small : 2^b*3^c<20 := by omega
  have h2 : 2^b ≤ 2^b*3^c := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : 3^c ≤ 2^b*3^c := Nat.le_mul_of_pos_left _ (by positivity)
  have bl : b<5 := by
    by_contra! big
    have k := Nat.pow_le_pow_right (by decide : 0<2) big
    change 32≤2^b at k
    omega
  have cl : c<3 := by
    by_contra! big
    have k := Nat.pow_le_pow_right (by decide : 0<3) big
    change 27≤3^c at k
    omega
  have table : ∀ i : Fin 5, ∀ j : Fin 3, 17≤2^i.val*3^j.val →
      2^i.val*3^j.val<20 → j.val=2 := by decide +kernel
  exact table ⟨b,bl⟩ ⟨c,cl⟩ lo small

/-- In every even branch, the odd cofactor has at most two distinct
prime divisors, independently of the number of interior vertices. -/
theorem registered_even_cofactor_two {n u v : ℕ} (hn : RegisteredNumber n)
    (even : Even u) (umin : 4≤u) (odd : Odd v) (form : padicValNat 2 n=u*v) :
    v.primeFactors.card≤2 := by
  classical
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
  have forced (p : ℕ) (h : p∈F) (free : c p=0) : 2^(u+1)-1∈seedComponent n (w p) :=
    (pure_component_layer hn (by omega) (Nat.prime_of_mem_primeFactors h).two_le
      (bigEq p h) (div p h) free).2
  by_cases large : 5≤u
  · let A := F.filter (fun p => c p=0)
    let B := F.filter (fun p => ¬c p=0)
    have countA : A.card≤1 := card_le_one.mpr (by
      intro p hp r hr
      obtain ⟨h,h0⟩ := mem_filter.mp hp
      obtain ⟨k,k0⟩ := mem_filter.mp hr
      obtain ⟨hm,qd⟩ := mem_filter.mp (forced p h h0)
      obtain ⟨_,qr⟩ := mem_filter.mp (forced r k k0)
      have qp := Nat.prime_of_mem_primeFactors (mem_erase.mp (componentRoot_mem hn hm)).2
      exact (ord p h _ qp qd).symm.trans (ord r k _ qp qr))
    have sat (p : ℕ) (hp : p∈B) : componentCost n (X+1)+c p=14 := by
      obtain ⟨h,hc⟩ := mem_filter.mp hp
      rcases layer_costs hn large (Nat.prime_of_mem_primeFactors h).pos (bigEq p h) (bigDiv p h) with free|full
      · exact (hc free).elim
      · exact (add p h).symm.trans full
    have countB : B.card≤1 := card_le_one.mpr (by
      intro p hp r hr
      by_contra ne
      have hp' := (mem_filter.mp hp).1
      have hr' := (mem_filter.mp hr).1
      have sub : ({p,r}:Finset ℕ)⊆F := by
        intro x hx
        rcases mem_insert.mp hx with e|k
        · exact e ▸ hp'
        · exact (mem_singleton.mp k) ▸ hr'
      have pair := sum_le_sum_of_subset (f:=c) sub
      simp only [mem_singleton,ne,not_false_eq_true,sum_insert,sum_singleton] at pair
      have s := sat p hp
      have pos := (mem_filter.mp hr).2
      omega)
    have counts := card_filter_add_card_filter_not (s:=F) (p:=fun p => c p=0)
    change A.card+B.card=F.card at counts
    change F.card≤2
    omega
  · have four : u=4 := by omega
    have baseIs : X+1=17 := by norm_num [X,four]
    have cb := componentCost_seventeen hn (baseIs ▸ baseDiv)
    rw [←baseIs] at cb
    obtain ⟨_,ex,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
    have each (p : ℕ) (h : p∈F) : 5≤c p := by
      have pos : c p≠0 := by
        intro free
        have m := (mem_filter.mp (forced p h free)).1
        rw [four] at m
        exact ex 31 m (by decide)
      have pl := (Nat.prime_of_mem_primeFactors h).two_le
      have up : 5≤u*p := by rw [four]; omega
      have cost := subseed_cost hn up (bigDiv p h)
      simp only [mem_insert,mem_singleton] at cost
      have a := add p h
      omega
    have count := sum_le_sum each
    simp only [sum_const,smul_eq_mul] at count
    change F.card≤2
    omega

end Erdos1052SeedBudget
