module
public import SubgroupFactors
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.IntegralDomain
public section

namespace Erdos242Egyptian

private theorem no_two_power {t : ℕ} [Fact t.Prime] (H : Subgroup (ZMod t)ˣ)
    (neg : (-1:(ZMod t)ˣ)∉H) (u : (ZMod t)ˣ) (uh : u∈H) (j : ℕ)
    (hu : u^(2^j)=1) : u=1 := by
  induction j with
  | zero => simpa using hu
  | succ k ih =>
    have sq : (u^(2^k))^2=1 := by rw [←pow_mul,←pow_succ]; exact hu
    have sqv : ((u^(2^k) : (ZMod t)ˣ) : ZMod t)^2=1 := by
      rw [←Units.val_pow_eq_pow_val,sq,Units.val_one]
    rcases sq_eq_one_iff.mp sqv with one|minus
    · exact ih (Units.ext one)
    · have bad : u^(2^k)=(-1:(ZMod t)ˣ) := Units.ext minus
      exact (neg (bad ▸ H.pow_mem uh (2^k))).elim

/-- Uniform restriction for every prime dual modulus t and every 2^j | t−1.
At most (t−3)/2 prime factors of B may lie outside the roots of X^b−1,
where b=(t−1)/2^j. The exceptional factors count with multiplicity. -/
theorem prime_dual_power_bound {a r t j b : ℕ} (pp : (5*a+1).Prime)
    (fail : ¬∃ x y z, Represents (5*a+1) x y z)
    (hr : 0<r) (rt : t=5*r-1) (pt : t.Prime) (split : t-1=2^j*b) :
    2*(t*a+r).primeFactorsList.countP (fun q => decide (q^b%t≠1))+2≤t-1 := by
  classical
  let : Fact t.Prime := ⟨pt⟩
  let B := t*a+r
  have ht : 2<t := by omega
  have card : Nat.card (ZMod t)ˣ=t-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime pt]
  have hh := exception_subgroups_at_every_index pp fail r hr
  rw [←rt] at hh
  obtain ⟨H,neg,bound⟩ := hh
  change 2*B.primeFactorsList.countP (fun q => decide (factorUnit t q∉H))+2≤H.index at bound
  have cp : t.Coprime B := by dsimp [B]; rw [rt]; exact dual_linear_coprime a r hr
  have in_class {q : ℕ} (hm : q∈B.primeFactorsList) (qh : factorUnit t q∈H) : q^b%t=1 := by
    have qc := (cp.coprime_dvd_right (Nat.dvd_of_mem_primeFactorsList hm)).symm
    let w := factorUnit t q
    have power : (w^b)^(2^j)=1 := by
      rw [←pow_mul,Nat.mul_comm b,←split,←card]
      exact pow_card_eq_one'
    have one := no_two_power H neg (w^b) (H.pow_mem qh b) j power
    have castEq : (↑(q^b):ZMod t)=(1:ZMod t) := by
      rw [Nat.cast_pow,←unit_value qc,←Units.val_pow_eq_pow_val]
      exact congrArg Units.val one
    have m := (ZMod.natCast_eq_natCast_iff (q^b) 1 t).mp (by simpa using castEq)
    change q^b%t=1%t at m
    rwa [Nat.mod_eq_of_lt (by omega : 1<t)] at m
  have comp := List.countP_mono_left (l:=B.primeFactorsList) (p:=fun q => decide (q^b%t≠1))
    (q:=fun q => decide (factorUnit t q∉H)) (by
      intro q hq no
      simp only [decide_eq_true_eq] at no ⊢
      exact fun mem => no (in_class hq mem))
  have idx : H.index≤t-1 := Nat.le_of_dvd (by omega) (card ▸ H.index_dvd_card)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 comp) 2).trans (bound.trans idx)

/-- The class allowed for all but the bounded exceptional factors has
relative size at most 1/2^j among the t−1 possible units. -/
theorem sparse_prime_power_classes {t j b : ℕ} [Fact t.Prime] (hb : 0<b) (split : t-1=2^j*b) :
    2^j*(Finset.univ.filter (fun q : (ZMod t)ˣ => q^b=1)).card≤t-1 := by
  have count := IsCyclic.card_pow_eq_one_le (α:=(ZMod t)ˣ) hb
  rw [split]
  exact Nat.mul_le_mul_left _ count

#print axioms sparse_prime_power_classes
#print axioms prime_dual_power_bound

end Erdos242Egyptian
