import SeedBudget.RayFrontier
import SeedBudget.SevenModTwentyFour
import Mathlib.FieldTheory.Finite.Basic

namespace Erdos1052SeedBudget

open Finset

private theorem seven_of_high {Q : Set ℕ} {p : ℕ → ℕ} (ray : DyadicPrimeRay Q p)
    (pr : ∀ i, (p i).Prime) {i b : ℕ} (edge : p (i+1)+1=2^b*p i) (high : 3 ≤ b) :
    SimpleSeven (p (i+1)) := by
  have d8 : 8 ∣ p (i+1)+1 := edge ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 high) _
  have three := ray.2.2.1 (i+1)
  exact ⟨by omega,Or.inr ⟨b,p i,pr i,ray.2.2.1 i,edge⟩⟩

/-- If 2^d is 1 modulo the current prime, one of the next d vertices
is a simple seven prime. This applies with the multiplicative order of 2
as well as with the Fermat exponent q−1. -/
theorem ray_seven_within_period {Q : Set ℕ} {p : ℕ → ℕ} (ray : DyadicPrimeRay Q p)
    (pr : ∀ i, (p i).Prime) (i d : ℕ) (pos : 0 < d)
    (per : (2:ZMod (p i))^d=1) :
    ∃ t : ℕ, t<d ∧ SimpleSeven (p (i+t+1)) ∧ p (i+t) ≤ 2^t*p i := by
  classical
  have forces (t : ℕ) (bad : ¬ SimpleSeven (p (i+t+1))) : p (i+t+1)+1=2*p (i+t) := by
    obtain ⟨b,⟨z,odd⟩,edge⟩ := ray.2.2.2 (i+t)
    have low : b < 3 := lt_of_not_ge (fun high => bad (seven_of_high ray pr edge high))
    simpa only [show b=1 by omega,pow_one] using edge
  have formula (t : ℕ) (none : ∀ s<t, ¬ SimpleSeven (p (i+s+1))) :
      p (i+t)+2^t = 2^t*p i+1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have prev := ih (fun s hs => none s (Nat.lt_succ_of_lt hs))
      have e := forces t (none t (Nat.lt_succ_self t))
      rw [pow_succ,show i+(t+1)=i+t+1 by omega]
      nlinarith only [prev,e]
  have witness : ∃ t, t<d ∧ SimpleSeven (p (i+t+1)) := by
    by_contra! none
    have e := formula d none
    have castEq := congrArg (fun x : ℕ => (x:ZMod (p i))) e
    push_cast at castEq
    have zero : (p i : ZMod (p i))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    rw [per,zero,mul_zero,zero_add] at castEq
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp (show (p (i+d):ZMod (p i))=0 by
      linear_combination castEq)
    have eq := (Nat.prime_dvd_prime_iff_eq (pr i) (pr (i+d))).mp dv
    exact (ray.1 (show i < i + d by omega)).ne eq
  let t := Nat.find witness
  have h := Nat.find_spec witness
  have minimal (s : ℕ) (hs : s<t) : ¬ SimpleSeven (p (i+s+1)) :=
    fun good => Nat.find_min witness hs ⟨hs.trans h.1,good⟩
  have f := formula t minimal
  have positive : 0 < 2^t := by positivity
  exact ⟨t,h.1,h.2,by omega⟩

/-- With finitely many Mersenne vertices, the simple seven primes of the
recurring support meet (T,C*(T*2^T)^h] for all sufficiently large T. -/
theorem recurring_seven_gap {Q E : Set ℕ} (inf : E.Infinite) (recurs : RecurringSupports Q E)
    (hm : (MersenneVertices Q).Finite) :
    ∃ C h T₀ : ℕ, 2 ≤ h ∧ ∀ T ≥ T₀, ∃ q ∈ Q, SimpleSeven q ∧
      T < q ∧ q ≤ C*(T*2^T)^h := by
  classical
  obtain ⟨P⟩ := finite_ray_partition inf recurs hm
  let forest := recurring_infinite_forest inf recurs
  let C := 2*P.starts.card*(3^14*(∏ q ∈ P.core,q))
  refine ⟨C,P.starts.card,P.starts.sup (fun r => P.ray r 0),P.many,?_⟩
  intro T big
  have cut (r : ℕ) (hr : r ∈ P.starts) :
      ∃ k : ℕ, SimpleSeven (P.ray r (k+1)) ∧ T < P.ray r (k+1) ∧ P.ray r k ≤ T*2^T := by
    let p := P.ray r
    have ray : DyadicPrimeRay Q p := P.valid r hr
    have pr (i : ℕ) := forest.prime (p i) (ray.2.1 i)
    have first : p 0 ≤ T := (le_sup (f := fun r => P.ray r 0) hr).trans big
    have existsBig : ∃ j, T < p j := ⟨T+1,ray.1.id_le _⟩
    let m := Nat.find existsBig
    have top : T < p m := Nat.find_spec existsBig
    have nz : m≠0 := by rintro eq; rw [eq] at top; omega
    let i := m-1
    have below : p i ≤ T := le_of_not_gt (Nat.find_min existsBig (show m-1<m by omega))
    have next : T < p (i+1) := by rwa [show i+1=m by dsimp [i]; omega]
    have : Fact (p i).Prime := ⟨pr i⟩
    have two : (2:ZMod (p i))≠0 := by
      intro z
      have div := (ZMod.natCast_eq_zero_iff 2 (p i)).mp (by simpa using z)
      have eq := (Nat.prime_dvd_prime_iff_eq (pr i) Nat.prime_two).mp div
      exact forest.excluded _ (ray.2.1 i) (by rw [eq]; decide)
    obtain ⟨t,small,good,lim⟩ := ray_seven_within_period ray pr i (p i-1)
      (by have := (pr i).one_lt; omega) (ZMod.pow_card_sub_one_eq_one two)
    have tT : t ≤ T := by omega
    refine ⟨i+t,good,next.trans_le (ray.1.monotone (by omega)),?_⟩
    exact lim.trans (by simpa only [mul_comm T] using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) tT) below)
  let k := fun r => if hr : r ∈ P.starts then (cut r hr).choose else 0
  have spec (r : ℕ) (hr : r ∈ P.starts) :
      SimpleSeven (P.ray r (k r+1)) ∧ T < P.ray r (k r+1) ∧ P.ray r (k r) ≤ T*2^T := by
    simpa only [k,dif_pos hr] using (cut r hr).choose_spec
  obtain ⟨r,hr,lim⟩ := recurring_frontier_bound forest P k
  refine ⟨_,(P.valid r hr).2.1 _,(spec r hr).1,(spec r hr).2.1,lim.trans ?_⟩
  have prodBound : (∏ s ∈ P.starts,P.ray s (k s)) ≤ (T*2^T)^P.starts.card := by
    simpa using (prod_le_prod' (fun s hs => (spec s hs).2.2) :
      (∏ s ∈ P.starts,P.ray s (k s)) ≤ ∏ _s ∈ P.starts,T*2^T)
  exact Nat.mul_le_mul_left C prodBound

end Erdos1052SeedBudget
