import SeedBudget.SevenSearch
import SeedBudget.SquareFactor

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset ForestSix
open HalfForest (powResidue powResidue_eq possiblePrime available spent spentAt_le nextValue)

structure Admissible (S : Finset ℕ) : Prop where
  prime : ∀ p∈S, Nat.Prime p
  absent : ∀ p∈S, p∉({2,3,5,7,11,13,17,23,31}:Finset ℕ)
  closed : ∀ q, Nat.Prime q → q≠2 → q≠3 → ∀ p∈S, q∣p+1 → q∈S
  unique : ∀ q, Nat.Prime q → q≠2 → q≠3 → ∀ p∈S, ∀ r∈S, q∣p+1 → q∣r+1 → p=r
  simple : ∀ p∈S, ∀ q, q≠2 → q≠3 → (p+1).factorization q≤1
  budget : (∑ p∈S,(p+1).factorization 3)≤7

theorem component_admissible {n d : ℕ} (hn : RegisteredNumber n)
    (abs17 : 17∉seedComponent n d) (budget : (∑ p∈seedComponent n d,(p+1).factorization 3)≤7) :
    Admissible (seedComponent n d) := by
  let S := seedComponent n d
  have sub : S⊆residualSupport n := filter_subset _ _
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨closed,uniq⟩ := residual_edges pr (fun m => ex 3 m (by decide)) bal
  refine ⟨fun p h => pr p (sub h),?_,?_,?_,?_,budget⟩
  · intro p h
    have old := ex p (sub h)
    have ne : p≠17 := fun e => abs17 (e ▸ h)
    simp only [mem_insert,mem_singleton] at old ⊢
    tauto
  · intro q qp q2 q3 p pm edge
    have qm := closed q qp q2 q3 p (sub pm) edge
    have eq := componentRoot_of_edge hn qm (sub pm) edge
    exact mem_filter.mpr ⟨qm,eq.symm ▸ (mem_filter.mp pm).2⟩
  · intro q qp q2 q3 p pm r rm
    exact uniq q qp q2 q3 p (sub pm) r (sub rm)
  · intro p pm q q2 q3
    have eq := (balance_coordinates pr (fun h => ex 3 h (by decide)) bal).2 q q2 q3
    have le := single_le_sum (f:=fun r : ℕ => (r+1).factorization q) (fun _ _ => Nat.zero_le _) (sub pm)
    split at eq <;> omega

private theorem possiblePrime_of_mem {S : Finset ℕ} (hS : Admissible S)
    {L q : ℕ} (qm : q∈S) (size : q≤2^(L+1)) : possiblePrime L q=true := by
  have qp := hS.prime q qm
  have big : 3<q := by
    by_contra! b
    have a := hS.absent q qm
    have l := qp.two_le
    interval_cases q <;> exact a (by decide)
  have fermat (j : ℕ) (jp : j.Prime) (jlt : j<q) : powResidue j q (L+1) (q-1)=1 := by
    have c := (Nat.coprime_primes jp qp).mpr jlt.ne
    have mod := Nat.ModEq.pow_card_sub_one_eq_one qp c
    rw [powResidue_eq _ _ _ _ (by omega)]
    change j^(q-1)%q=1%q at mod
    simpa [Nat.mod_eq_of_lt (by omega : 1<q)] using mod
  simp [possiblePrime,hS.absent q qm,fermat 2 Nat.prime_two (by omega),fermat 3 Nat.prime_three big]

private theorem factor_odd_children {S : Finset ℕ} (hS : Admissible S) {p : ℕ} (pm : p∈S) :
    let x := p+1
    let T := (x.primeFactors.erase 2).erase 3
    x=2^(x.factorization 2)*3^(x.factorization 3)*(∏ q∈T,q) := by
  let x := p+1
  let P := x.primeFactors
  let T := (P.erase 2).erase 3
  let f := fun q : ℕ => q^x.factorization q
  have nonzero : x≠0 := Nat.succ_ne_zero _
  have prod : x=∏ q∈P,f q := Nat.prod_primeFactors_pow_factorization nonzero
  have erase (F : Finset ℕ) (q : ℕ) (inactive : q∉F → x.factorization q=0) :
      (∏ r∈F,f r) = f q*(∏ r∈F.erase q,f r) := by
    by_cases mem : q∈F
    · simpa [mul_comm] using (prod_erase_mul (s:=F) (f:=f) mem).symm
    · simp [f,mem,inactive mem]
  have get2 := erase P 2 (fun neg => Nat.factorization_eq_zero_of_not_dvd (fun d => neg (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,nonzero⟩)))
  have get3 := erase (P.erase 2) 3 (fun neg => Nat.factorization_eq_zero_of_not_dvd (fun d => neg (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,nonzero⟩⟩)))
  have changeT : (∏ q∈T,f q)=∏ q∈T,q := by
    apply prod_congr rfl
    intro q h
    obtain ⟨q3,rest⟩ := mem_erase.mp h
    obtain ⟨q2,hp⟩ := mem_erase.mp rest
    obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp hp
    have small : x.factorization q≤1 := hS.simple p pm q q2 q3
    have pos := qp.factorization_pos_of_dvd nonzero div
    simp [f,show x.factorization q=1 by omega]
  change x=2^(x.factorization 2)*3^(x.factorization 3)*(∏ q∈T,q)
  rw [get2,get3,changeT] at prod
  simpa only [f,mul_assoc] using prod

theorem eligible_next {S : Finset ℕ} (hS : Admissible S) {L p : ℕ}
    (pm : p∈S) (low : 2^L<p) (high : p≤2^(L+1)) :
    p∈candidates L (S.filter (·≤2^L)) := by
  let P := S.filter (·≤2^L)
  let x := p+1
  let T := (x.primeFactors.erase 2).erase 3
  let c := x.factorization 3
  let h := x.factorization 2
  let g := 3^c*(∏ q∈T,q)
  have p2 : p≠2 := by rintro rfl; exact hS.absent 2 pm (by decide)
  have po := (hS.prime p pm).odd_of_ne_two p2
  have hi : x≤2^(L+1) := by
    have even : Even (2^(L+1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have ne : p≠2^(L+1) := fun e => (Nat.not_even_iff_odd.mpr po) (e ▸ even)
    dsimp [x]; omega
  have eq : x=2^h*g := by
    change x=2^h*(3^c*(∏ q∈T,q))
    simpa only [mul_assoc] using factor_odd_children hS pm
  have gp : 0<g := by
    by_contra! bad
    have z : g=0 := by omega
    rw [z,mul_zero] at eq
    exact (Nat.succ_ne_zero _) eq
  have ts : T⊆available P := by
    intro q hq
    obtain ⟨q3,rest⟩ := mem_erase.mp hq
    obtain ⟨q2,hit⟩ := mem_erase.mp rest
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hit
    have qm := hS.closed q qp q2 q3 p pm qd
    have bound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le qp q2 (hS.prime p pm) p2 qd
    have qlo : q≤2^L := by rw [pow_succ] at high; omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨qm,qlo⟩,?_⟩
    intro r rm e
    have equal := hS.unique q qp q2 q3 p pm r (mem_filter.mp rm).1 qd e
    have rlo := (mem_filter.mp rm).2
    omega
  have balance : spent P+c≤7 := by
    have sub : insert p P ⊆ S := insert_subset pm (filter_subset _ _)
    have ne : p∉P := fun h => (not_le.mpr low) (mem_filter.mp h).2
    have bound := (sum_le_sum_of_subset (f:=fun r : ℕ => (r+1).factorization 3) sub).trans hS.budget
    rw [sum_insert ne] at bound
    have le := sum_le_sum (s:=P) (fun r _ => spentAt_le r)
    change spent P≤_ at le
    change _≤7 at bound
    change spent P+(p+1).factorization 3≤7
    omega
  have amp : (2^(L+1)/g).log2=h := by
    have lower : 2^h≤2^(L+1)/g := (Nat.le_div_iff_mul_le gp).mpr (eq ▸ hi)
    have nonzero : 2^(L+1)/g≠0 := by have := Nat.two_pow_pos h; omega
    apply (Nat.log2_eq_iff nonzero).mpr
    refine ⟨lower,(Nat.div_lt_iff_lt_mul gp).mpr ?_⟩
    have lg : 2^L<x := by dsimp [x]; omega
    calc
      2^(L+1)=2^L*2 := pow_succ _ _
      _ < x*2 := Nat.mul_lt_mul_of_pos_right lg (by decide)
      _ = 2^(h+1)*g := by rw [eq,pow_succ]; ring
  change p∈candidates L P
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(T,c),mem_product.mpr ⟨mem_powerset.mpr ts,mem_range.mpr (by omega)⟩,?_⟩,
    low,high,possiblePrime_of_mem hS pm high⟩
  change g*2^((2^(L+1))/g).log2-1=p
  rw [amp,mul_comm,←eq]
  exact Nat.add_sub_cancel _ _

end SevenWindow
end Erdos1052SeedBudget
