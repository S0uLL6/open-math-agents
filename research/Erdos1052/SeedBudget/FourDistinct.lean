import SeedBudget.FourCofactor

namespace Erdos1052SeedBudget
open Finset ForestSix

theorem component_four_forest_cap {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime)
    (absent : ∀ p ∈ S, p ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ))
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (∑ p ∈ S, cost p) ≤ 4) :
    (∏ p ∈ S, abundance p) < 11204/10000 := by
  have upper := forest_budget_product pr absent closure unique 4 budget
  have num : rate^2 * (11204/10000 : ℚ) ≥ 11398/10000 := by norm_num [rate]
  have scale := mul_le_mul_of_nonneg_left upper (show 0≤rate^2 by positivity [rate_ge_one])
  have cap : (rate^2)*((∏ q∈exceptionalLeaves,leafCap q)*(2048/2047)*rate^4) < 11398/10000 := by
    calc
      _ = rate^6*(∏ q∈exceptionalLeaves,leafCap q)*(2048/2047) := by ring
      _ < _ := exceptional_product
  exact lt_of_mul_lt_mul_left ((scale.trans_lt cap).trans_le num) (by positivity [rate_ge_one])

theorem component_four_cap {n w : ℕ} (hn : RegisteredNumber n) (low : componentCost n w≤4) :
    (∏ p∈seedComponent n w,abundance p) < 11204/10000 := by
  let S := seedComponent n w
  have sub : S⊆residualSupport n := filter_subset _ _
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨closed,uniq⟩ := residual_edges pr (fun m => ex 3 m (by decide)) bal
  apply component_four_forest_cap (fun p h => pr p (sub h)) (fun p h => ex p (sub h))
  · intro q qp q2 q3 p pm edge
    have qm := closed q qp q2 q3 p (sub pm) edge
    have eq := componentRoot_of_edge hn qm (sub pm) edge
    exact mem_filter.mpr ⟨qm,eq.symm ▸ (mem_filter.mp pm).2⟩
  · intro q qp q2 q3 p pm r rm
    exact uniq q qp q2 q3 p (sub pm) r (sub rm)
  · have disc := sum_le_sum (s:=S) (fun q _ => cost_le q)
    change w.factorization 3+(∑ q∈S,(q+1).factorization 3)≤4 at low
    omega

private noncomputable def cellA (n w : ℕ) : ℚ := ∏ r∈seedComponent n w,abundance r

private theorem cellA_mul {n x y : ℕ} (hn : RegisteredNumber n) (div : x*y∣2^(padicValNat 2 n)+1) :
    cellA n (x*y)=cellA n x*cellA n y := by
  obtain ⟨un,ds⟩ := component_split hn div
  unfold cellA
  rw [un,prod_union ds]

private theorem five_cell_cap {n w t : ℕ} (hn : RegisteredNumber n) (big : 12≤t)
    (eq : 17*w=2^t+1) (dv : w∣2^(padicValNat 2 n)+1) (cost : componentCost n w=5) :
    cellA n w≤4131/4096 := by
  let b := ∑ q∈seedComponent n w,(q+1).factorization 2
  let A := cellA n w
  have ab := component_abundance hn dv
  rw [cost] at ab
  change A*w=(2:ℚ)^b*243 at ab
  have wr : 17*(w:ℚ)=2^t+1 := by exact_mod_cast eq
  have id : A*((2:ℚ)^t+1)=2^b*4131 := by rw [←wr]; linear_combination 17*ab
  have hi := (component_interval (w:=w) hn).2
  change A<2 at hi
  have scale : b+12≤t := by
    by_contra! fail
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show t≤b+11 by omega)
    rw [pow_add] at pow
    have x : (4096:ℚ)≤2^t := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) big
    linarith only [id,pow,x,mul_lt_mul_of_pos_right hi (by positivity : 0<(2:ℚ)^t+1)]
  have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) scale
  rw [pow_add] at pow
  change A≤4131/4096
  apply le_of_mul_le_mul_right (a:=(2:ℚ)^t+1) _ (by positivity)
  linarith only [id,pow]

theorem four_cofactor_at_most_one {n v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=4*v) : v.primeFactors.card≤1 := by
  classical
  let u : ℕ := 4
  have even : Even u := by decide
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
  have baseCost := componentCost_seventeen hn (show 17∣z from baseDiv)
  have fiveOrTwelve (p : ℕ) (m : p∈F) : c p=5 ∨ c p=12 := by
    have hit : 2^(4*p)+1∣z := by simpa only [u,X,pow_mul] using cell p m
    have key : 17*w p=2^(4*p)+1 := by rw [show 17=2^4+1 by decide, pow_mul]; exact eq p m
    have pl := (Nat.prime_of_mem_primeFactors m).two_le
    have h := subseed_seven_or_fourteen hn (by omega : 6≤4*p) hit
    have add := componentCost_mul hn ((dvd_of_eq key).trans hit)
    rw [key,baseCost] at add
    change c p=5 ∨ c p=12
    dsimp only [c]; omega
  apply card_le_one.mpr
  intro p pm q qm
  by_contra ne
  have pair : ({p,q}:Finset ℕ)⊆F := by
    intro r rm
    rcases mem_insert.mp rm with h|h
    · exact h ▸ pm
    · exact (mem_singleton.mp h) ▸ qm
  have pairCost := sum_le_sum_of_subset (f:=c) pair
  simp only [mem_singleton,ne,not_false_eq_true,sum_insert,sum_singleton] at pairCost
  change componentCost n 17+(∑ r∈F,c r)≤14 at budget
  rw [baseCost] at budget
  have pc := fiveOrTwelve p pm
  have qc := fiveOrTwelve q qm
  have pc5 : c p=5 := by omega
  have qc5 : c q=5 := by omega
  have cap (r : ℕ) (m : r∈F) (five : c r=5) : cellA n (w r)≤4131/4096 := by
    have lo := (Nat.prime_of_mem_primeFactors m).two_le
    have op := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors m)
    obtain ⟨b,hb⟩ := op
    exact five_cell_cap hn (by omega : 12≤4*r) (by rw [show 17=2^4+1 by decide, pow_mul]; exact eq r m) (div r m) five
  have d := (distinct p pm q qm ne).mul_dvd_of_dvd_of_dvd (div p pm) (div q qm)
  obtain ⟨h,key⟩ := d
  have both := dvd_of_eq key.symm
  have outer := componentCost_mul hn both
  have inner := componentCost_mul hn ((dvd_mul_right (w p*w q) h).trans both)
  rw [←key,total_component_cost hn,inner] at outer
  have hc : componentCost n h≤4 := by change componentCost n (w p)=5 at pc5; change componentCost n (w q)=5 at qc5; omega
  have ub := component_four_cap hn hc
  change cellA n h<11204/10000 at ub
  have pos (t : ℕ) : 0≤cellA n t := (zero_le_one.trans (component_interval (w:=t) hn).1)
  have co := mul_le_mul (cap p pm pc5) (cap q qm qc5) (pos _) (by norm_num)
  have hi := mul_le_mul co ub.le (pos _) (by norm_num)
  have prod := cellA_mul hn both
  rw [cellA_mul hn ((dvd_mul_right (w p*w q) h).trans both),←key] at prod
  have who : seedComponent n z=residualSupport n := by
    ext r
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,Nat.dvd_of_mem_primeFactors (mem_erase.mp (componentRoot_mem hn h)).2⟩⟩
  obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have age := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have lower : (3^14:ℚ)/(2^22+1)≤cellA n z := by
    unfold cellA
    rw [who,abundance_formula pr bal,div_le_div_iff₀ (by norm_num) (by positivity)]
    have x : (2:ℚ)^22≤2^(padicValNat 2 n) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at x ⊢
    linarith
  rw [prod] at lower
  norm_num at hi lower
  linarith

end Erdos1052SeedBudget
