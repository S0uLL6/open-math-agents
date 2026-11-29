import SeedBudget.ForestChains

namespace Erdos1052SeedBudget

open Finset ForestSix

/-- An elementary upper estimate for a power close to one, in a form which
also holds when the factor on the left is negative. -/
private theorem power_times_linear (T : ℚ) (pos : 0 < T) (j : ℕ) :
    (1+2/T)^j * (T-2*j) ≤ T := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    field_simp
    nlinarith [(show (0:ℚ) ≤ j by positivity)]

set_option maxHeartbeats 800000 in
/-- For each m a single cutoff works uniformly for every finite forest from
the registered family. The excess above one is at most 1/(m+1). -/
theorem polynomial_residual_tail (m : ℕ) :
    let T := 1024*(m+1)^2
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3=19 →
      (∏ q ∈ (residualSupport n).filter (fun q => T < q), abundance q) ≤ 1+1/((m:ℚ)+1) := by
  dsimp only
  let T : ℕ := 1024*(m+1)^2
  let K := 2*m+11
  have big : 1024*(m+1)^2 ≤ T := le_rfl
  have t4 : 4 ≤ T := by nlinarith [Nat.one_le_pow 2 (m+1) (by omega)]
  have nxt : T+1 < 2^K := by
    have step := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)) 2
    have bigger : T ≤ 2^(2*m+10) := by
      dsimp [T]
      rw [pow_add,Nat.mul_comm 2 m,pow_mul]
      norm_num
      nlinarith
    change T+1 < 2^(2*m+10+1)
    rw [pow_succ]
    omega
  intro n perfect repeats exp
  change (∏ q ∈ (residualSupport n).filter (fun q => T < q), abundance q) ≤ 1+1/((m:ℚ)+1)
  clear_value T
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeats exp
  have h3 : 3 ∉ residualSupport n := fun h => absent 3 h (by decide)
  obtain ⟨budget,_⟩ := balance_coordinates pr h3 bal
  obtain ⟨closed,unique⟩ := residual_edges pr h3 bal
  have bound := Cutoff.tail_cutoff_general t4 nxt pr
    (fun h => absent 2 h (by decide)) closed unique (by omega)
  apply bound.trans
  let x : ℚ := m+1
  let e : ℕ := 14+K
  have xpos : 0 < x := by dsimp [x]; positivity
  have x1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℚ) m]
  have tpos : (0:ℚ) < T := by exact_mod_cast (show 0<T by omega)
  have tb : 1024*x^2 ≤ (T:ℚ) := by dsimp [x]; exact_mod_cast big
  have ev : (e:ℚ) = 2*x+23 := by dsimp [e,K,x]; push_cast; ring
  have ctl : 8*x*e+2*e ≤ (T:ℚ) := by
    rw [ev]
    nlinarith [mul_nonneg (sub_nonneg.mpr x1) (show 0 ≤ x by positivity),sq_nonneg (x-1)]
  have den : (0:ℚ) < T-2*e := by
    have ep : 0 < (e:ℚ) := by rw [ev]; positivity
    nlinarith [mul_pos xpos ep]
  have small : (1+2/(T:ℚ))^e ≤ 1+1/(4*x) := by
    apply (le_div_iff₀ den).mpr (power_times_linear T tpos e) |>.trans
    rw [div_le_iff₀ den]
    field_simp
    nlinarith
  have tail : ((T:ℚ)+1)/(T-3:ℚ) ≤ 1+1/(4*x) := by
    have d : (0:ℚ) < T-3 := sub_pos.mpr (by exact_mod_cast (show (3:ℕ) < T by omega))
    rw [div_le_iff₀ d]
    field_simp
    nlinarith [sq_nonneg (x-1)]
  have dpos : (0:ℚ) < T-3 := sub_pos.mpr (by exact_mod_cast (show (3:ℕ) < T by omega))
  apply (mul_le_mul small tail (by positivity) (by positivity)).trans
  change (1+1/(4*x))*(1+1/(4*x)) ≤ 1+1/x
  field_simp
  nlinarith

theorem uniform_residual_tail (m : ℕ) :
    ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3=19 →
      (∏ q ∈ (residualSupport n).filter (fun q => T < q), abundance q) ≤ 1+1/((m:ℚ)+1) :=
  ⟨_,polynomial_residual_tail m⟩

/-- Arbitrarily large exponents force arbitrarily many residual primes
in a predetermined finite interval, uniformly in the factorization of a. -/
theorem residual_finite_window (M : ℕ) : ∃ T A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3=19 →
    ((residualSupport n).filter (· ≤ T)).card ≤ M → padicValNat 2 n ≤ A := by
  classical
  let B : ℚ := 3^14/2^22
  obtain ⟨d,dp,gap⟩ := bounded_product_gap B M
  obtain ⟨m,hm⟩ := exists_nat_gt (2*B/d)
  obtain ⟨T,cut⟩ := uniform_residual_tail m
  refine ⟨T,m,?_⟩
  intro n perf rep exp count
  let Q := residualSupport n
  let S := Q.filter (· ≤ T)
  let U := Q.filter (fun q => T < q)
  let a := padicValNat 2 n
  let w := ∏ q ∈ Q, abundance q
  let s := ∏ q ∈ S, abundance q
  let u := ∏ q ∈ U, abundance q
  obtain ⟨pr,_,bal⟩ := registered_support_balance perf rep exp
  have split : w=s*u := by
    dsimp [w,s,u,S,U]
    simpa only [not_le] using (prod_filter_mul_prod_filter_not Q (· ≤ T) abundance).symm
  have up : 1 ≤ u := Finset.one_le_prod fun q h => by
    have pos : (0:ℚ) < q := by exact_mod_cast (pr q (mem_filter.mp h).1).pos
    rw [abundance_eq,le_div_iff₀ pos]
    linarith
  have sp : 0 ≤ s := prod_nonneg fun q h => (abundance_pos (pr q (mem_filter.mp h).1).two_le).le
  have sw : s ≤ w := split ▸ le_mul_of_one_le_right sp up
  have ratio := abundance_formula pr bal
  change w = (3^14:ℚ)*2^a/(2^22*(2^a+1)) at ratio
  have eq : w*((2:ℚ)^a+1) = B*2^a := by rw [ratio]; dsimp [B]; field_simp
  have xp : (0:ℚ) < 2^a := by positivity
  have wp : 0 < w := prod_pos fun q h => abundance_pos (pr q h).two_le
  have below : w < B := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad xp.le]
  have low := gap S count (fun q h => (pr q (mem_filter.mp h).1).pos) (sw.trans_lt below)
  change s+d ≤ B at low
  have tail := cut n perf rep exp
  change u ≤ 1+1/((m:ℚ)+1) at tail
  have mpos : (0:ℚ) < (m:ℚ)+1 := by positivity
  have far := (div_lt_iff₀ dp).mp hm
  have tiny : s/((m:ℚ)+1) ≤ d/2 := (div_le_iff₀ mpos).mpr (by linarith)
  have wg : w + d/2 ≤ B := by
    have top := mul_le_mul_of_nonneg_left tail sp
    rw [←split,mul_add,mul_one,←div_eq_mul_one_div] at top
    calc
      w+d/2 ≤ (s+d/2)+d/2 := add_le_add (top.trans (add_le_add le_rfl tiny)) le_rfl
      _ = s+d := by ring
      _ ≤ B := low
  have diff := mul_le_mul_of_nonneg_right wg xp.le
  change a ≤ m
  by_contra! large
  have bern := one_add_mul_le_pow (a := (1:ℚ)) (by norm_num) a
  simp only [mul_one,one_add_one_eq_two] at bern
  have ma : (m:ℚ) ≤ a := by exact_mod_cast large.le
  have step : (m:ℚ)*d ≤ ((2:ℚ)^a)*d :=
    mul_le_mul_of_nonneg_right (show (m:ℚ) ≤ 2^a by linarith only [bern,ma]) dp.le
  have limit : (2:ℚ)^a*d ≤ 2*w := by linear_combination 2 * diff - 2 * eq
  exact (not_lt_of_ge ((step.trans limit).trans (mul_le_mul_of_nonneg_left below.le (by norm_num)))) far

/-- All arbitrarily large admissible exponents must be accompanied by many
clean nonseed primes within a fixed finite search interval for each M. -/
theorem successor_finite_window (M : ℕ) : ∃ T A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3=19 →
    ((nonseedWithOneModThreeFactors n).filter (· ≤ T)).card ≤ M → padicValNat 2 n ≤ A := by
  obtain ⟨T,A,h⟩ := residual_finite_window (2*M+56)
  refine ⟨T,A,?_⟩
  intro n perf rep exp cap
  have q := residual_prefix_from_uncharged T perf rep exp
  have u := uncharged_prefix_from_successors T perf rep exp
  exact h n perf rep exp (by omega)

/-- Starting from any known finite set S, the gap between its abundance and
the target gives an explicit search interval for a further residual prime. -/
theorem finite_extension_registered {n m : ℕ} {S : Finset ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19)
    (sub : S ⊆ residualSupport n)
    (precision : 2*((3^14:ℚ)/2^22) ≤ (m:ℚ)*((3^14:ℚ)/2^22-∏ q ∈ S, abundance q))
    (big : m ≤ 2^(padicValNat 2 n)) :
    ∃ q ∈ residualSupport n, q ∉ S ∧ q ≤ 1024*(m+1)^2 := by
  classical
  let a := padicValNat 2 n
  let B : ℚ := 3^14/2^22
  let T := 1024*(m+1)^2
  let Q := residualSupport n
  let w := ∏ q ∈ Q, abundance q
  let s := ∏ q ∈ S, abundance q
  let low := Q.filter (· ≤ T)
  let high := Q.filter (fun q => T < q)
  let u := ∏ q ∈ high, abundance q
  obtain ⟨pr,_,bal⟩ := registered_support_balance perf rep exp
  have one (q : ℕ) (hq : q ∈ Q) : 1 ≤ abundance q := by
    rw [abundance_eq,le_div_iff₀ (by exact_mod_cast (pr q hq).pos)]
    linarith
  have mono {X Y : Finset ℕ} (inc : X ⊆ Y) (ys : Y ⊆ Q) :
      (∏ q ∈ X, abundance q) ≤ ∏ q ∈ Y, abundance q :=
    prod_le_prod_of_subset_of_one_le inc (fun q h => zero_le_one.trans (one _ (ys (inc h))))
      (fun q h _ => one _ (ys h))
  have sw : s ≤ w := mono sub (Subset.rfl : Q ⊆ Q)
  have sp : 0 ≤ s := prod_nonneg fun q h => (abundance_pos (pr q (sub h)).two_le).le
  have wp : 0 < w := prod_pos fun q h => abundance_pos (pr q h).two_le
  have eq : w*((2:ℚ)^a+1)=B*2^a := by
    dsimp [w,Q,B,a]
    rw [abundance_formula pr bal]
    field_simp
  have below : w < B := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad (show (0:ℚ) ≤ 2^a by positivity)]
  have sb := sw.trans_lt below
  have split : w=(∏ q ∈ low,abundance q)*u := by
    simpa only [not_le] using (prod_filter_mul_prod_filter_not Q (· ≤ T) abundance).symm
  by_contra! none
  have incl : low ⊆ S := by
    intro q hq
    obtain ⟨qm,qt⟩ := mem_filter.mp hq
    by_contra no
    exact (not_lt_of_ge qt) (none q qm no)
  have top := polynomial_residual_tail m n perf rep exp
  change u ≤ 1+1/((m:ℚ)+1) at top
  have nonneg : 0 ≤ u := prod_nonneg fun q hq => (abundance_pos (pr q (mem_filter.mp hq).1).two_le).le
  have tight := mul_le_mul (mono incl sub) top nonneg sp
  rw [←split,mul_add,mul_one,←div_eq_mul_one_div] at tight
  have gap := (le_div_iff₀ (show (0:ℚ)<(m:ℚ)+1 by positivity)).mp
    (show w-s ≤ s/((m:ℚ)+1) by linarith only [tight])
  have mb : (m:ℚ) ≤ (2:ℚ)^a := by exact_mod_cast big
  have rem := mul_le_mul_of_nonneg_left mb (sub_nonneg.mpr below.le)
  change 2*B ≤ (m:ℚ)*(B-s) at precision
  nlinarith only [precision,gap,rem,eq,below,sb,sw]

end Erdos1052SeedBudget
