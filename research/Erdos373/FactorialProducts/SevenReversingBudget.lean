module

public import SevenFractionalWeight

public section

namespace Erdos373SevenReversingBudget

open Finset Erdos373FactorialWeight

/-- Only these indices can favor a side supported on seven primes at least five. -/
@[expose] def reversingIndices : Finset ℕ := {21,22,23,24,25,26,27,28,29,30,35}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_2 :
    ∀ a : Fin 12, a.val+2∉reversingIndices → certificate 7 1 1 (a.val+2) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_14 :
    ∀ a : Fin 12, a.val+14∉reversingIndices → certificate 7 1 1 (a.val+14) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_26 :
    ∀ a : Fin 12, a.val+26∉reversingIndices → certificate 7 1 1 (a.val+26) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_38 :
    ∀ a : Fin 12, a.val+38∉reversingIndices → certificate 7 1 1 (a.val+38) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_50 :
    ∀ a : Fin 12, a.val+50∉reversingIndices → certificate 7 1 1 (a.val+50) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_62 :
    ∀ a : Fin 12, a.val+62∉reversingIndices → certificate 7 1 1 (a.val+62) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_74 :
    ∀ a : Fin 12, a.val+74∉reversingIndices → certificate 7 1 1 (a.val+74) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_86 :
    ∀ a : Fin 12, a.val+86∉reversingIndices → certificate 7 1 1 (a.val+86) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_98 :
    ∀ a : Fin 12, a.val+98∉reversingIndices → certificate 7 1 1 (a.val+98) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_110 :
    ∀ a : Fin 12, a.val+110∉reversingIndices → certificate 7 1 1 (a.val+110) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_122 :
    ∀ a : Fin 12, a.val+122∉reversingIndices → certificate 7 1 1 (a.val+122) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_134 :
    ∀ a : Fin 12, a.val+134∉reversingIndices → certificate 7 1 1 (a.val+134) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_146 :
    ∀ a : Fin 12, a.val+146∉reversingIndices → certificate 7 1 1 (a.val+146) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_158 :
    ∀ a : Fin 12, a.val+158∉reversingIndices → certificate 7 1 1 (a.val+158) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_170 :
    ∀ a : Fin 10, a.val+170∉reversingIndices → certificate 7 1 1 (a.val+170) := by
  decide +kernel

private theorem outside_small (a : Fin 180) (ha : 2≤a.val) (hrev : a.val∉reversingIndices) :
    certificate 7 1 1 a := by
  by_cases h2 : a.val<14
  · simpa [show a.val-2+2=a.val by omega] using outside_2 ⟨a.val-2,by omega⟩ (by simpa [show a.val-2+2=a.val by omega] using hrev)
  by_cases h14 : a.val<26
  · simpa [show a.val-14+14=a.val by omega] using outside_14 ⟨a.val-14,by omega⟩ (by simpa [show a.val-14+14=a.val by omega] using hrev)
  by_cases h26 : a.val<38
  · simpa [show a.val-26+26=a.val by omega] using outside_26 ⟨a.val-26,by omega⟩ (by simpa [show a.val-26+26=a.val by omega] using hrev)
  by_cases h38 : a.val<50
  · simpa [show a.val-38+38=a.val by omega] using outside_38 ⟨a.val-38,by omega⟩ (by simpa [show a.val-38+38=a.val by omega] using hrev)
  by_cases h50 : a.val<62
  · simpa [show a.val-50+50=a.val by omega] using outside_50 ⟨a.val-50,by omega⟩ (by simpa [show a.val-50+50=a.val by omega] using hrev)
  by_cases h62 : a.val<74
  · simpa [show a.val-62+62=a.val by omega] using outside_62 ⟨a.val-62,by omega⟩ (by simpa [show a.val-62+62=a.val by omega] using hrev)
  by_cases h74 : a.val<86
  · simpa [show a.val-74+74=a.val by omega] using outside_74 ⟨a.val-74,by omega⟩ (by simpa [show a.val-74+74=a.val by omega] using hrev)
  by_cases h86 : a.val<98
  · simpa [show a.val-86+86=a.val by omega] using outside_86 ⟨a.val-86,by omega⟩ (by simpa [show a.val-86+86=a.val by omega] using hrev)
  by_cases h98 : a.val<110
  · simpa [show a.val-98+98=a.val by omega] using outside_98 ⟨a.val-98,by omega⟩ (by simpa [show a.val-98+98=a.val by omega] using hrev)
  by_cases h110 : a.val<122
  · simpa [show a.val-110+110=a.val by omega] using outside_110 ⟨a.val-110,by omega⟩ (by simpa [show a.val-110+110=a.val by omega] using hrev)
  by_cases h122 : a.val<134
  · simpa [show a.val-122+122=a.val by omega] using outside_122 ⟨a.val-122,by omega⟩ (by simpa [show a.val-122+122=a.val by omega] using hrev)
  by_cases h134 : a.val<146
  · simpa [show a.val-134+134=a.val by omega] using outside_134 ⟨a.val-134,by omega⟩ (by simpa [show a.val-134+134=a.val by omega] using hrev)
  by_cases h146 : a.val<158
  · simpa [show a.val-146+146=a.val by omega] using outside_146 ⟨a.val-146,by omega⟩ (by simpa [show a.val-146+146=a.val by omega] using hrev)
  by_cases h158 : a.val<170
  · simpa [show a.val-158+158=a.val by omega] using outside_158 ⟨a.val-158,by omega⟩ (by simpa [show a.val-158+158=a.val by omega] using hrev)
  simpa [show a.val-170+170=a.val by omega] using outside_170 ⟨a.val-170,by omega⟩ (by simpa [show a.val-170+170=a.val by omega] using hrev)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem inside_small :
    ∀ a∈reversingIndices, certificate 7 1 2048 a := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 4096 in
private theorem factorial_at_dyadic_index {k : ℕ} (hk : 8≤k) :
    2^((k-2)*2^k)≤(2^k).factorial := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have le : 2^k≤2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ = 2^((k-2)*2^k)*(2^k)^(2^(k+1)-2^k) := by
        rw [pow_succ 2 k,show 2^k*2-2^k=2^k by omega,←pow_mul,←pow_add,
          ←Nat.add_mul,show k-2+k=(k+1-2)*2 by omega,Nat.mul_assoc,Nat.mul_comm 2 (2^k)]
      _ ≤ (2^k).factorial*(2^k)^(2^(k+1)-2^k) := Nat.mul_le_mul_right _ ih
      _ ≤ _ := Nat.factorial_mul_pow_sub_le_factorial le

private theorem large_factorial {a k : ℕ} (hk : 8≤k) (ha : 2^k≤a) :
    2^((k-2)*a)≤a.factorial := by
  induction a,ha using Nat.le_induction with
  | base => exact factorial_at_dyadic_index hk
  | succ a ha ih =>
    rw [Nat.mul_succ,pow_add,Nat.factorial_succ,Nat.mul_comm (a+1)]
    exact Nat.mul_le_mul ih ((Nat.pow_le_pow_right (by decide) (by omega : k-2≤k)).trans (by omega))

private theorem support_square_bound (a : ℕ) (ha : 0<a) (S : Finset ℕ)
    (hs : ∀ p∈S,p.Prime ∧ 5≤p) (hc : S.card≤7) :
    (supportPart S a.factorial)^2≤2^(6*a) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  rw [←pow_mul,←pow_mul,show 6*a*4=24*a by omega]
  simpa only [←pow_mul,Nat.mul_comm a 24] using seven_support_eighth a ha S hs hc

/-- Every index at least $2^k$ spends $(k-8)a$ units of the reversing credit. -/
@[expose] def cost (k a : ℕ) : ℕ := if 2^k≤a then (k-8)*a else 0
@[expose] def credit (a : ℕ) : ℕ := if a∈reversingIndices then 11 else 0

private theorem generator {k a : ℕ} (hk : 9≤k) (ha : 2≤a) (S : Finset ℕ)
    (hs : ∀ p∈S,p.Prime ∧ 5≤p) (hcard : S.card≤7) :
    2^(cost k a)*(supportPart S a.factorial)^2≤2^(credit a)*a.factorial := by
  have minPow : 512≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  by_cases big : 2^k≤a
  · have hout : a∉reversingIndices := by simp [reversingIndices]; omega
    simp only [cost,credit,if_pos big,if_neg hout,pow_zero,one_mul]
    calc
      _ ≤ 2^((k-8)*a)*2^(6*a) := Nat.mul_le_mul_left _ (support_square_bound a (by omega) S hs hcard)
      _ = 2^((k-2)*a) := by rw [←pow_add,←Nat.add_mul,show k-8+6=k-2 by omega]
      _ ≤ _ := large_factorial (by omega) big
  simp only [cost,if_neg big,pow_zero,one_mul]
  by_cases hlow : a<180
  · by_cases hin : a∈reversingIndices
    · simpa [credit,hin] using from_certificate hlow (inside_small a hin) S hs hcard
    · simpa [credit,hin] using from_certificate hlow (outside_small ⟨a,hlow⟩ ha hin) S hs hcard
  · have hout : a∉reversingIndices := by simp [reversingIndices]; omega
    simp only [credit,if_neg hout,pow_zero,one_mul]
    have h := large_seven_support a (by omega) S hs hcard
    omega

private theorem aggregate (S : Finset ℕ) (hs : ∀ p∈S,p.Prime ∧ 5≤p) (hcard : S.card≤7)
    {k : ℕ} (hk : 9≤k) (l : List ℕ) (ha : ∀ a∈l,2≤a) :
    2^((l.map (cost k)).sum)*(supportPart S (l.map Nat.factorial).prod)^2 ≤
      2^((l.map credit).sum)*(l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [supportPart]
  | cons a l ih =>
    have one := generator hk (ha a List.mem_cons_self) S hs hcard
    have tail := ih fun b hb => ha b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
    rw [supportPart_mul (fun p hp => (hs p hp).1)
      (Nat.factorial_ne_zero _) (Erdos373PrimePowerNeighbors.factorialProduct_pos l).ne',mul_pow]
    calc
      _ = (2^(cost k a)*(supportPart S a.factorial)^2)*
          (2^((l.map (cost k)).sum)*(supportPart S (l.map Nat.factorial).prod)^2) := by ring
      _ ≤ (2^(credit a)*a.factorial)*(2^((l.map credit).sum)*(l.map Nat.factorial).prod) :=
        Nat.mul_le_mul one tail
      _ = _ := by ring

theorem cost_lt_credit {x y k : ℕ} (hx : 1<x) (copSix : x.Coprime 6)
    (upper : y+1=x) (cop : x.Coprime y) (hcard : x.primeFactors.card≤7) (hk : 9≤k)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod) :
    (l.map (cost k)).sum < (l.map credit).sum := by
  have hs (p : ℕ) (hp : p∈x.primeFactors) : p.Prime ∧ 5≤p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    refine ⟨prime,?_⟩
    have notDvd := prime.coprime_iff_not_dvd.mp (copSix.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    by_contra! low
    interval_cases p <;> first | exact absurd prime (by decide) | exact notDvd (by decide)
  have h := aggregate x.primeFactors hs hcard hk l ha
  rw [←prod,Erdos373ExceptionalDyadic.supportPart_eq (by omega) (by omega) cop] at h
  by_contra! neg
  have first := Nat.mul_le_mul_right (x^2) (Nat.pow_le_pow_right (by decide : 0<2) neg)
  have second := first.trans h
  have lt : x*y<x^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact second.not_gt (Nat.mul_lt_mul_of_pos_left lt (by positivity))

/-- A factorial list for a supported upper neighbor needs enough copies
of the reversing indices to pay for each individual large index. -/
theorem large_index_lt_reversing_budget {x y a k : ℕ} (hx : 1<x) (copSix : x.Coprime 6)
    (upper : y+1=x) (cop : x.Coprime y) (hcard : x.primeFactors.card≤7) (hk : 9≤k)
    (l : List ℕ) (ha : ∀ b∈l,2≤b) (prod : x*y=(l.map Nat.factorial).prod)
    (am : a∈l) (haLarge : 2^k≤a) :
    (k-8)*a < 11 * (l.filter fun b => decide (b∈reversingIndices)).length := by
  have creditEq (t : List ℕ) :
      (t.map credit).sum=11 * (t.filter fun b => decide (b∈reversingIndices)).length := by
    induction t with
    | nil => simp
    | cons a l ih =>
      by_cases h : a∈reversingIndices <;> simp [credit,h,ih,Nat.mul_add]; omega
  have bound := cost_lt_credit hx copSix upper cop hcard hk l ha prod
  rw [creditEq l] at bound
  have le := List.le_sum_of_mem (List.mem_map.mpr ⟨a,am,rfl⟩ : cost k a∈l.map (cost k))
  exact (by simpa [cost,haLarge] using le : (k-8)*a≤(l.map (cost k)).sum).trans_lt bound

private theorem count_le_dyadic_valuation (l : List ℕ) :
    18 * (l.filter fun b => decide (b∈reversingIndices)).length ≤
      padicValNat 2 (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,padicValNat.mul (Nat.factorial_ne_zero _)
      (Erdos373PrimePowerNeighbors.factorialProduct_pos l).ne']
    by_cases h : a∈reversingIndices
    · have h18 : 18 ≤ Erdos373SixPrime.partialTwo 6 a :=
        (by decide : ∀ b∈reversingIndices,18≤Erdos373SixPrime.partialTwo 6 b) a h
      have hh := h18.trans (Erdos373SixPrime.partialTwo_le 6 a)
      simp [h,Nat.mul_add]
      omega
    · simp [h]
      omega

/-- In the remaining exceptional branch, any index reaching the explicit
cutoff forces over six times that many reversing factorials. -/
theorem high_index_forces_reversals {x y a : ℕ} (hx : 99<x) (copSix : x.Coprime 6)
    (adjacent : x+1=y ∨ y+1=x) (cop : x.Coprime y)
    (l : List ℕ) (ha : ∀ b∈l,2≤b) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) (am : a∈l) (large : 23959250058849271936000≤a) :
    (∃ z : ℕ, x=z^2) ∧ y+1=x ∧ x.primeFactors∈Erdos373SevenFractionalWeight.residualSupports ∧
      6*a < (l.filter fun b => decide (b∈reversingIndices)).length ∧
      108*a < padicValNat 2 y := by
  rcases Erdos373SevenFractionalWeight.seven_index_dichotomy_23_supports
    hx copSix adjacent cop l ha prod seven with h|⟨square,upper,support⟩
  · exact ((h a am).not_ge large).elim
  have bound := large_index_lt_reversing_budget (k:=74) (by omega) copSix upper cop seven.le
    (by decide) l ha prod am ((by decide : 2^74≤23959250058849271936000).trans large)
  have many : 6*a<(l.filter fun b => decide (b∈reversingIndices)).length := by omega
  have odd := Nat.prime_two.coprime_iff_not_dvd.mp
    (copSix.coprime_dvd_right (by decide : 2∣6)).symm
  have val := count_le_dyadic_valuation l
  rw [←prod,padicValNat.mul (by omega : x≠0) (by omega : y≠0),
    padicValNat.eq_zero_of_not_dvd odd,Nat.zero_add] at val
  exact ⟨square,upper,support,many,by omega⟩

#print axioms high_index_forces_reversals
#print axioms cost_lt_credit
#print axioms large_index_lt_reversing_budget

end Erdos373SevenReversingBudget
