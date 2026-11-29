import SeedBudget.BoundaryTail

namespace Erdos1052SeedBudget
open Finset ForestSix

/-- A zero-cost proper layer forces the first doubling parent of its
distinguished Mersenne prime. -/
theorem pure_layer_parent {n u k w : ℕ} (hn : RegisteredNumber n) (umin : 6≤u) (kmin : 2≤k)
    (eqn : (2^u+1)*w=2^(u*k)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0) : 2^(u+2)-3∈seedComponent n w := by
  classical
  obtain ⟨even,sm,above,ab⟩ := pure_layer_info hn (by omega) kmin eqn div free
  let s := 2^(u+1)-1
  let S := seedComponent n w
  have su : s+1=2^(u+1) := Nat.sub_add_cancel (Nat.one_le_two_pow)
  change s∈S at sm
  obtain ⟨pr,abs,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have residue (r : ℕ) (m : r∈S) : r%3=1 := by
    have rp := pr r (mem_filter.mp m).1
    have ne : r≠3 := fun e => abs _ (e ▸ (mem_filter.mp m).1) (by decide)
    have zero : ¬3∣r := fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp h).symm
    have plus : ¬3∣r+1 := by
      intro d
      have paid := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) d
      change 0<(r+1).factorization 3 at paid
      have le := single_le_sum (f:=fun t : ℕ => (t+1).factorization 3) (fun _ _ => Nat.zero_le _) m
      change w.factorization 3+(∑ t∈S,(t+1).factorization 3)=0 at free
      omega
    omega
  by_contra miss
  have far (r : ℕ) (m : r∈S) (edge : s∣r+1) : 8*s≤r+1 := by
    obtain ⟨j,hj⟩ := edge
    by_contra! small
    have jl : j<8 := by
      by_contra! h
      exact small.not_ge (by rw [hj,mul_comm]; exact Nat.mul_le_mul_left _ h)
    have so := (pr s (mem_filter.mp sm).1).odd_of_ne_two (fun e => abs _ (e ▸ (mem_filter.mp sm).1) (by decide))
    have ro := (pr r (mem_filter.mp m).1).odd_of_ne_two (fun e => abs _ (e ▸ (mem_filter.mp m).1) (by decide))
    have rs := residue s sm
    have rr := residue r m
    have mod := congrArg (·%3) hj
    rw [Nat.mul_mod,rs] at mod
    obtain ⟨b,hb⟩ := so
    obtain ⟨c,hc⟩ := ro
    have z : 2^(u+2)=2*(s+1) := by rw [pow_succ,←su,mul_comm]
    have jj : j=2 := by interval_cases j <;> simp at hj mod <;> omega
    exact miss ((show r=2^(u+2)-3 by rw [jj] at hj; omega) ▸ m)
  have cap := truncated_pure_component hn free even su sm above far
  let x : ℚ := 2^u
  let y : ℚ := 2^(u*(k-1))
  let A : ℚ := ∏ q∈S,abundance q
  have x64 : (64:ℚ)≤x := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) umin
  have xy : x≤y := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (Nat.le_mul_of_pos_right _ (by omega))
  have se : (s:ℚ)+1=2*x := by dsimp [x]; exact_mod_cast (show s+1=2*2^u by rw [su,pow_succ,mul_comm])
  have prod : (x+1)*w=x*y+1 := by
    have e := congrArg (fun v : ℕ => (v:ℚ)) eqn
    push_cast at e
    have expo : u*k=u+u*(k-1) := by calc
      _ = u*(1+(k-1)) := by congr 1; omega
      _ = _ := by ring
    rwa [expo,pow_add] at e
  change A*w=y at ab
  have id : A*(x*y+1)=(x+1)*y := by rw [←prod]; linear_combination (x+1)*ab
  have lb : (x+1)*x/(x*x+1)≤A := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right (a:=x*y+1) _ (by positivity)
    nlinarith only [congrArg (·*(x*x+1)) id,mul_nonneg (by linarith : 0≤x+1) (sub_nonneg.mpr xy)]
  change A≤_ at cap
  have cp := lb.trans cap
  unfold abundance geometric at cp
  have eight : ((8*s-1:ℕ):ℚ)=8*(s:ℚ)-1 := by
    rw [Nat.cast_sub (by have := above s sm; omega)]; push_cast; rfl
  rw [eight, show (s:ℚ)=2*x-1 by linarith] at cp
  have xpos : 0<x := by linarith
  field_simp [show 0<2*x-1 by linarith,show 0<8*(2*x-1)-1-1 by linarith,
    show 0<3*(4*(2*x-1+1))-8 by linarith,show 0<x*x+1 by positivity] at cp
  have dp : 0<(x*2-1)*((x*2-1)*8-1-1)*((x*2-1+1)*3*4-8) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have cp := (le_div_iff₀ dp).mp cp
  nlinarith only [cp,mul_pos (show 0<x*(x-42)+5 by nlinarith [mul_nonneg xpos.le (show 0≤x-42 by linarith)])
    (mul_pos xpos (show 0<2*x-1 by linarith))]

theorem layer_positive_of_congruences {n u k w : ℕ} (hn : RegisteredNumber n) (big : 8≤u)
    (bad : u%3=2 ∨ u%5=4 ∨ u%10=6) (kmin : 2≤k)
    (eqn : (2^u+1)*w=2^(u*k)+1) (div : w∣2^(padicValNat 2 n)+1) :
    0<componentCost n w := by
  by_contra! zero
  have free := Nat.eq_zero_of_le_zero zero
  obtain ⟨_,sm⟩ := pure_component_layer hn (by omega : 3≤u) kmin eqn div free
  have rm := pure_layer_parent hn (by omega : 6≤u) kmin eqn div free
  have pr := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1
  have sp := pr _ (mem_filter.mp sm).1
  have rp := pr _ (mem_filter.mp rm).1
  have tp := (Nat.prime_of_pow_sub_one_prime (by omega : u+1≠1) sp).2
  have no3 : ¬3∣u+1 := fun d => (show u+1≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three tp).mp d).symm
  have no5 : ¬5∣u+1 := fun d => (show u+1≠5 by omega) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) tp).mp d).symm
  rcases bad with three|five|modU
  · omega
  · omega
  · have ex : u+2=10*(u/10)+8 := by omega
    have mm : (2^(u+2))%11=3 := by
      rw [ex,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^10) (u/10) 11]
      norm_num
    have sz : 1024≤2^(u+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤u+2)
    change Nat.Prime (2^(u+2)-3) at rp
    have d : 11∣2^(u+2)-3 := by omega
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) rp).mp d
    omega

theorem dyadic_obstruction {e : ℕ} (emin : 3≤e) :
    2^e%3=2 ∨ 2^e%5=4 ∨ 2^e%10=6 := by
  let u := 2^e
  change u%3=2 ∨ u%5=4 ∨ u%10=6
  let j := e/4
  let i := e%4
  have de : e=4*j+i := by dsimp [j,i]; omega
  have pu : u=16^j*2^i := by
    unfold u
    conv_lhs => rw [de,pow_add,pow_mul]
    rfl
  have i4 : i<4 := Nat.mod_lt _ (by decide)
  have m3 : u%3=(2^i)%3 := by
    rw [pu,Nat.mul_mod, Nat.pow_mod 16 j 3]; norm_num
  have m5 : u%5=(2^i)%5 := by
    rw [pu,Nat.mul_mod, Nat.pow_mod 16 j 5]; norm_num
  by_cases h3 : u%3=2
  · exact Or.inl h3
  by_cases h5 : u%5=4
  · exact Or.inr (Or.inl h5)
  right; right
  have i0 : i=0 := by interval_cases i <;> norm_num at m3 m5 ⊢ <;> omega
  have m10 (h : ℕ) : (16^(h+1))%10=6 := by
    induction h with
    | zero => decide
    | succ h ih => rw [pow_succ _ (h+1),Nat.mul_mod,ih]
  have jpos : 1≤j := by omega
  have modU : u%10=6 := by
    rw [pu,i0,pow_zero,mul_one]
    simpa only [Nat.sub_add_cancel jpos] using m10 (j-1)
  exact modU

/-- No proper zero-cost layer can start at a dyadic exponent 2^e with e≥3. -/
theorem dyadic_layer_positive {n e k w : ℕ} (hn : RegisteredNumber n) (emin : 3≤e)
    (kmin : 2≤k) (eqn : (2^(2^e)+1)*w=2^((2^e)*k)+1)
    (div : w∣2^(padicValNat 2 n)+1) : 0<componentCost n w := by
  exact layer_positive_of_congruences hn (Nat.pow_le_pow_right (by decide : 0<2) emin)
    (dyadic_obstruction emin) kmin eqn div

/-- Consequently the dyadic base consumes exactly half the ternary budget
whenever the odd cofactor is nontrivial. -/
theorem dyadic_base_seven {n e v : ℕ} (hn : RegisteredNumber n) (emin : 3≤e)
    (ov : Odd v) (vmin : 2≤v) (form : padicValNat 2 n=2^e*v) :
    componentCost n (2^(2^e)+1)=7 := by
  have big : 8≤2^e := Nat.pow_le_pow_right (by decide : 0<2) emin
  obtain ⟨w,key⟩ := seed_div ov form
  have both := dvd_of_eq key.symm
  have div := (dvd_mul_left w (2^(2^e)+1)).trans both
  have pos := dyadic_layer_positive hn emin vmin (form ▸ key.symm) div
  have cost := componentCost_mul hn both
  rw [←key,total_component_cost hn] at cost
  rcases subseed_seven_or_fourteen hn (by omega : 6≤2^e) (seed_div ov form) with h|h
  · exact h
  · omega

end Erdos1052SeedBudget
