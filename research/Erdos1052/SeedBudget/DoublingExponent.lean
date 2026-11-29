import SeedBudget.DoublingStarts
import SeedBudget.ExplicitCard
import Mathlib.FieldTheory.Finite.Basic

namespace Erdos1052SeedBudget

open Finset

theorem actual_run {n q : ℕ} (pr : ∀ r ∈ residualSupport n, r.Prime) (qm : q ∈ residualSupport n) :
    ∃ s ∈ doublingStarts n, ∃ t : ℕ, s ≤ q ∧ q=2^t*(s-1)+1 ∧
      ∀ j≤t, 2^j*(s-1)+1 ∈ residualSupport n := by
  classical
  let Q := residualSupport n
  have path (p : ℕ) (pm : p ∈ Q) : ∃ s ∈ doublingStarts n, ∃ t : ℕ,
      s ≤ p ∧ p=2^t*(s-1)+1 ∧ ∀ j≤t, 2^j*(s-1)+1 ∈ Q := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases start : ∃ r ∈ Q, p+1=2*r
      · obtain ⟨r,rm,edge⟩ := start
        have lt : r < p := by have := (pr r rm).one_lt; omega
        obtain ⟨s,sm,t,le,form,active⟩ := ih r lt rm
        have eq : p=2^(t+1)*(s-1)+1 := by rw [pow_succ]; nlinarith only [edge,form]
        refine ⟨s,sm,t+1,le.trans lt.le,eq,?_⟩
        intro j hj
        by_cases h : j≤t
        · exact active j h
        · rwa [show j=t+1 by omega,←eq]
      · have pos := (pr p pm).pos
        refine ⟨p,mem_filter.mpr ⟨pm,start⟩,0,le_rfl,by simp; omega,?_⟩
        intro j hj
        simpa only [show j=0 by omega,pow_zero,one_mul,show p-1+1=p by omega] using pm
  exact path q qm

/-- Every prime lies on a run from a starting prime s. All intermediate
terms 2^j(s−1)+1 are prime factors, so Fermat bounds the length by s−1. -/
theorem doubling_origin {n q : ℕ} (pr : ∀ r ∈ residualSupport n, r.Prime)
    (odd : 2 ∉ residualSupport n) (qm : q ∈ residualSupport n) :
    ∃ s ∈ doublingStarts n, s ≤ q ∧ q ≤ 2^s*s := by
  classical
  let Q := residualSupport n
  obtain ⟨s,sm,t,le,form,active⟩ := actual_run pr qm
  have mem : s ∈ Q := (mem_filter.mp sm).1
  have sp := pr s mem
  have ne : s≠2 := fun eq => odd (eq ▸ mem)
  have : Fact s.Prime := ⟨sp⟩
  have two : (2:ZMod s)≠0 := fun h => ne ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 s).mp (by simpa using h)))
  have lim : t < s-1 := by
    by_contra! ht
    let x := 2^(s-1)*(s-1)+1
    have xp := pr x (active _ ht)
    have dv : s ∣ x := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have red : ((s-1:ℕ):ZMod s)+1=0 := by
        rw [Nat.cast_sub sp.pos,Nat.cast_one,sub_add_cancel]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
      dsimp [x]
      push_cast
      rw [ZMod.pow_card_sub_one_eq_one two,one_mul]
      exact red
    have same := (Nat.prime_dvd_prime_iff_eq sp xp).mp dv
    have pow2 : 2 ≤ 2^(s-1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s-1 from by have := sp.one_lt; omega)
    have bigger := Nat.mul_le_mul_right (s-1) pow2
    change s=2^(s-1)*(s-1)+1 at same
    have := sp.one_lt
    omega
  refine ⟨s,sm,le,?_⟩
  have pd : 0 < 2^t := by positivity
  have hb := Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by decide : 0<2) (show t≤s by omega))
  have pos := sp.pos
  have expand : 2^t*(s-1)+2^t=2^t*s := by rw [←Nat.mul_add_one, Nat.sub_add_cancel pos]
  omega

/-- Bound for all terms in runs whose starting primes are at most T. -/
def runLimit (T : ℕ) := 2^T*(T+1)+1

/-- A fresh starting prime is required within this cutoff whenever the
2-adic exponent reaches it. The product bound includes all integers in
the smaller interval, without any assumption on primes outside it. -/
def startStep (T : ℕ) := (2^29*((runLimit T+1)^(runLimit T+1)))^2

def startCut : ℕ → ℕ
  | 0 => 1
  | j+1 => startStep (startCut j)

private theorem step_ge (T : ℕ) : T ≤ startStep T := by
  let L := runLimit T
  have one : 1 ≤ 2^T := Nat.pow_pos (by decide) (n := T)
  have first : T ≤ L+1 := by
    have le := Nat.mul_le_mul_right (T+1) one
    dsimp [L,runLimit]
    omega
  have sec : L+1 ≤ (L+1)^(L+1) := Nat.le_self_pow (by omega) _
  have scale : (L+1)^(L+1) ≤ 2^29*((L+1)^(L+1)) := by
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2^29)
  exact first.trans (sec.trans (scale.trans (Nat.le_self_pow (by decide) _)))

private theorem next_start {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19)
    (T : ℕ) (big : startStep T ≤ padicValNat 2 n) :
    ∃ s ∈ doublingStarts n, T < s ∧ s ≤ startStep T := by
  classical
  let Q := residualSupport n
  let L := runLimit T
  let S := Q.filter (· ≤ L)
  let D := ∏ q ∈ S,q
  let B := (L+1)^(L+1)
  have count : S.card ≤ L+1 := by
    apply le_trans (card_le_card (show S ⊆ range (L+1) from fun q h => mem_range.mpr (by
      have := (mem_filter.mp h).2; omega)))
    simp
  have leD : D ≤ B := by
    have h : D ≤ (L+1)^S.card := by
      simpa using (prod_le_prod' (fun (q : ℕ) (h : q ∈ S) => Nat.le_succ_of_le (show q ≤ L from (mem_filter.mp h).2)) :
        (∏ q ∈ S,q) ≤ ∏ _q ∈ S,(L+1))
    exact h.trans (Nat.pow_le_pow_right (by omega) count)
  have scale : 2*3^14*D ≤ 2^29*B := Nat.mul_le_mul (by decide) leD
  have enough : 2*3^14*D ≤ 2^(padicValNat 2 n) :=
    scale.trans ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (2^29*B)).trans (big.trans (Nat.lt_two_pow_self.le)))
  obtain ⟨q,qm,new,lim⟩ := extend_by_denominator perfect rep exp (filter_subset (· ≤ L) Q) enough
  obtain ⟨pr,absent,_⟩ := registered_support_balance perfect rep exp
  obtain ⟨s,sm,le,sz⟩ := doubling_origin pr (fun h => absent 2 h (by decide)) qm
  have high : T < s := by
    by_contra! small
    have ub := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) small) (Nat.le_succ_of_le small)
    have qle : q ≤ L := sz.trans (ub.trans (Nat.le_succ _))
    exact new (mem_filter.mpr ⟨qm,qle⟩)
  exact ⟨s,sm,high,le.trans (lim.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ leD) _))⟩

private theorem starts_below_cut {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19)
    (k : ℕ) (big : startCut k ≤ padicValNat 2 n) :
      k ≤ ((doublingStarts n).filter (· ≤ startCut k)).card := by
  classical
  let F := doublingStarts n
  change k ≤ (F.filter _).card
  induction k with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have weak := step_ge (startCut j)
      obtain ⟨s,sm,gt,le⟩ := next_start perfect rep exp (startCut j) big
      have old := ih (weak.trans big)
      have extra : s ∉ F.filter (· ≤ startCut j) := fun mem => (not_le_of_gt gt) (mem_filter.mp mem).2
      have sub : insert s (F.filter (· ≤ startCut j)) ⊆ F.filter (· ≤ startCut (j+1)) := by
        intro q h
        rcases mem_insert.mp h with rfl|inOld
        · exact mem_filter.mpr ⟨sm,le⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp inOld).1,(mem_filter.mp inOld).2.trans weak⟩
      have b := card_le_card sub
      rw [card_insert_of_notMem extra] at b
      omega

/-- A primitive recursive upper bound for every exponent, depending only
on the number of prime divisors seven modulo 24 with simple odd successor.
The inequality uses only the three arithmetic hypotheses, before sieving. -/
theorem explicit_seven_exponent {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19) :
    padicValNat 2 n < startCut (2*(simpleSevenFactors n).card+43) := by
  classical
  let F := doublingStarts n
  by_contra! high
  have lower := (starts_below_cut perfect rep exp _ high).trans (card_le_card (filter_subset _ F))
  have upper := doubling_starts_bound perfect rep exp
  change F.card ≤ _ at upper
  omega

/-- An explicit cutoff for the earlier finite-window theorem, valid before
the registered sieves. The same integer bounds the primes and triggers the
obstruction when the exponent reaches it. -/
theorem effective_seven_window {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19)
    (M : ℕ) (big : startCut (2*M+43) ≤ padicValNat 2 n) :
    M < ((simpleSevenFactors n).filter (· ≤ startCut (2*M+43))).card := by
  have low := starts_below_cut perfect rep exp _ big
  have high := doubling_starts_prefix_bound (startCut (2*M+43)) perfect rep exp
  omega

end Erdos1052SeedBudget
