import SeedBudget.PureComponents

namespace Erdos1052SeedBudget

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

theorem odd_subseed_saturates {n u p : ℕ} (hn : RegisteredNumber n)
    (odd : Odd u) (big : 5≤u) (op : Odd p) (pmin : 2≤p)
    (div : 2^(u*p)+1∣2^(padicValNat 2 n)+1) : componentCost n (2^(u*p)+1)=14 := by
  obtain ⟨w,eq⟩ := seed_div (b:=u) op (show u*p=u*p from rfl)
  have wd := (dvd_mul_left w (2^u+1)).trans ((dvd_of_eq eq.symm).trans div)
  rcases layer_costs hn big (by omega) eq.symm div with free|full
  · exact ((Nat.not_even_iff_odd.mpr odd) (pure_component_layer hn (by omega) pmin eq.symm wd free).1).elim
  · exact full

theorem saturated_extension {n u r : ℕ} (hn : RegisteredNumber n)
    (umin : 3≤u) (sat : componentCost n (2^u+1)=14) (odd : Odd r) (rmin : 2≤r)
    (div : 2^(u*r)+1∣2^(padicValNat 2 n)+1) :
    Even u ∧ ∃ w, (2^u+1)*w=2^(u*r)+1 ∧ 2^(u+1)-1∈seedComponent n w := by
  obtain ⟨w,eq⟩ := seed_div (b:=u) odd (show u*r=u*r from rfl)
  have both := (dvd_of_eq eq.symm).trans div
  have add := componentCost_mul hn both
  have cap := componentCost_le hn both
  have free : componentCost n w=0 := by omega
  obtain ⟨even,mem⟩ := pure_component_layer hn umin rmin eq.symm ((dvd_mul_left w _).trans both) free
  exact ⟨even,w,eq.symm,mem⟩

private theorem no_odd_triple_from_five {n u p r : ℕ} (hn : RegisteredNumber n)
    (ou : Odd u) (op : Odd p) (orr : Odd r) (big : 5≤u) (pl : 2≤p) (rl : 2≤r)
    (form : padicValNat 2 n=(u*p)*r) : False := by
  have div := seed_div orr form
  have full := odd_subseed_saturates hn ou big op pl div
  have min : 3≤u*p := (show 3≤u by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have entire : 2^((u*p)*r)+1∣2^(padicValNat 2 n)+1 := by rw [form]
  exact (Nat.not_even_iff_odd.mpr (ou.mul op)) (saturated_extension hn min full orr rl entire).1

private theorem no_odd_triple {n x y z : ℕ} (hn : RegisteredNumber n) (odd : Odd (padicValNat 2 n))
    (xl : 2≤x) (yl : 2≤y) (zl : 2≤z) (form : padicValNat 2 n=x*y*z) : False := by
  have parity : Odd (x*y*z) := form ▸ odd
  obtain ⟨oxy,oz⟩ := Nat.odd_mul.mp parity
  obtain ⟨ox,oy⟩ := Nat.odd_mul.mp oxy
  by_cases bx : 5≤x
  · exact no_odd_triple_from_five hn ox oy oz bx yl zl form
  by_cases byy : 5≤y
  · exact no_odd_triple_from_five hn oy ox oz byy xl zl (by rw [form,mul_comm x y])
  by_cases bz : 5≤z
  · exact no_odd_triple_from_five hn oz ox oy bz xl yl (by rw [form]; ring)
  obtain ⟨i,hi⟩ := ox
  obtain ⟨j,hj⟩ := oy
  obtain ⟨k,hk⟩ := oz
  have x3 : x=3 := by omega
  have y3 : y=3 := by omega
  have z3 : z=3 := by omega
  have sieve := hn.2.2.2.1 27 (by decide +kernel)
  rw [form,x3,y3,z3] at sieve
  exact sieve (by decide)

/-- Counting multiplicities, every registered odd exponent is a prime
or a product of two primes. The prime factors may be equal. -/
theorem registered_odd_prime_or_semiprime {n : ℕ} (hn : RegisteredNumber n)
    (odd : Odd (padicValNat 2 n)) :
    (padicValNat 2 n).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ padicValNat 2 n=p*q := by
  let a := padicValNat 2 n
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have age := card_two_budget pr (fun m => ex 2 m (by decide)) bal
  change 22+(residualSupport n).card≤a at age
  obtain ⟨p,pp,t,h⟩ := Nat.exists_prime_and_dvd (by omega : a≠1)
  by_cases same : t=1
  · exact Or.inl (by change a.Prime; simpa [h,same] using pp)
  obtain ⟨q,qp,r,k⟩ := Nat.exists_prime_and_dvd same
  by_cases one : r=1
  · exact Or.inr ⟨p,q,pp,qp,by change a=p*q; simp [h,k,one]⟩
  have pos : 0<r := by
    by_contra! no
    have zero : r=0 := by omega
    rw [k,zero,mul_zero,mul_zero] at h
    omega
  exact (no_odd_triple hn odd pp.two_le qp.two_le (by omega : 2≤r) (by
    change a=p*q*r
    rw [h,k,mul_assoc])).elim

theorem registered_odd_factor_count {n : ℕ} (hn : RegisteredNumber n)
    (odd : Odd (padicValNat 2 n)) : Ω (padicValNat 2 n) ≤ 2 := by
  rcases registered_odd_prime_or_semiprime hn odd with prime|⟨p,q,pp,qp,eq⟩
  · rw [cardFactors_apply_prime prime]; decide
  · rw [eq,cardFactors_mul pp.ne_zero qp.ne_zero,cardFactors_apply_prime pp,cardFactors_apply_prime qp]

end Erdos1052SeedBudget
