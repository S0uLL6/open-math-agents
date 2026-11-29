import SeedBudget.HalfForest

namespace Erdos1052SeedBudget

open Finset
open ForestSix

namespace HalfForest

@[expose] def powResidue (base m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, k =>
    if k=0 then 1%m else
      let v := powResidue base m f (k/2)
      (v*v*(if k%2=0 then 1 else base))%m

theorem powResidue_eq (base m f k : ℕ) (h : k<2^f) : powResidue base m f k=base^k%m := by
  induction f generalizing k with
  | zero =>
    have z : k=0 := by simpa using h
    simp [z,powResidue]
  | succ f ih =>
    by_cases z : k=0
    · simp [z,powResidue]
    · have half : k/2<2^f := by rw [pow_succ] at h; omega
      have parity : k%2≤1 := by omega
      have e : k=k/2+k/2+k%2 := by omega
      rw [powResidue,if_neg z,ih _ half]
      calc
        _ = (base^(k/2)*base^(k/2)*base^(k%2))%m := by
          have v : (if k%2=0 then 1 else base)=base^(k%2) := by
            by_cases even : k%2=0
            · simp [even]
            · simp [show k%2=1 by omega]
          rw [v]
          have t := Nat.mod_modEq (base^(k/2)) m
          exact (t.mul t).mul_right _
        _ = _ := by rw [←pow_add,←pow_add,←e]

@[expose] def possiblePrime (L q : ℕ) : Bool :=
  decide (q∉({2,3,5,7,11,13,17,23,31}:Finset ℕ)) &&
  decide (powResidue 2 q (L+1) (q-1)=1) && decide (powResidue 3 q (L+1) (q-1)=1)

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

@[expose] def spentAt (p : ℕ) : ℕ :=
  if 2187∣p+1 then 7 else if 729∣p+1 then 6 else if 243∣p+1 then 5 else
  if 81∣p+1 then 4 else if 27∣p+1 then 3 else if 9∣p+1 then 2 else if 3∣p+1 then 1 else 0

theorem spentAt_le (p : ℕ) : spentAt p≤(p+1).factorization 3 := by
  unfold spentAt
  split_ifs with h7 h6 h5 h4 h3 h2 h1
  all_goals first | exact (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (by assumption) | omega

@[expose] def spent (P : Finset ℕ) : ℕ := ∑ p∈P,spentAt p

@[expose] def available (P : Finset ℕ) := P.filter (fun q => ∀ r∈P, ¬q∣r+1)

@[expose] def nextValue (L c : ℕ) (T : Finset ℕ) : ℕ :=
  let g := 3^c*(∏ q∈T,q)
  g*2^((2^(L+1))/g).log2-1

@[expose] def candidates (L : ℕ) (P : Finset ℕ) :=
  (((available P).powerset ×ˢ range (7-spent P)).image
    (fun pair => nextValue L pair.2 pair.1)).filter
      (fun q => 2^L<q ∧ q≤2^(L+1) ∧ possiblePrime L q=true)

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
  have balance : spent P+c≤6 := by
    have sub : insert p P ⊆ S := insert_subset pm (filter_subset _ _)
    have ne : p∉P := fun h => (not_le.mpr low) (mem_filter.mp h).2
    have bound := (sum_le_sum_of_subset (f:=fun r : ℕ => (r+1).factorization 3) sub).trans hS.budget
    rw [sum_insert ne] at bound
    have le := sum_le_sum (s:=P) (fun r _ => spentAt_le r)
    change spent P≤_ at le
    change _≤6 at bound
    change spent P+(p+1).factorization 3≤6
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

end HalfForest
end Erdos1052SeedBudget
