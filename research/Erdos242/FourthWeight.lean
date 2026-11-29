module
public import FourthClasses
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public section

namespace Erdos242Egyptian

/-- Weights of the six nontrivial surviving residues and their inverses. -/
@[expose] def fourthWeight (t : ℕ) : ℕ :=
  let r := t%19
  if r=2 ∨ r=10 then 1 else if r=4 ∨ r=5 then 2 else if r=8 ∨ r=12 then 3 else 0

private def CoversPowers (F B : ℕ) : Prop :=
  ∀ j ≤ B, ∃ d : ℕ, d ∣ F^2 ∧ Nat.ModEq 19 d (F*2^j)

private theorem neutral {F B t : ℕ} (cov : CoversPowers F B) : CoversPowers (F*t) B := by
  intro j hj
  obtain ⟨d,hd,he⟩ := cov j hj
  refine ⟨d*t, ?_, ?_⟩
  · rw [mul_pow]; exact Nat.mul_dvd_mul hd (dvd_pow_self _ (by decide : 2≠0))
  · simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using he.mul_right t

/-- A prime factor with residue 2^k or 2^(-k) extends the entire interval
of achievable exponents by k as soon as the previous interval reaches k-1. -/
private theorem extend {F B t k : ℕ} (cov : CoversPowers F B) (hk : k≤B+1)
    (ht : Nat.ModEq 19 t (2^k) ∨ Nat.ModEq 19 (t*2^k) 1) :
    CoversPowers (F*t) (B+k) := by
  intro j hj
  by_cases hold : j≤B
  · exact neutral cov j hold
  · have sub : j-k ≤ B := by omega
    have eq : j-k+k=j := by omega
    obtain ⟨d,hd,he⟩ := cov (j-k) sub
    rcases ht with ht|ht
    · refine ⟨d*t^2, by rw [mul_pow]; exact Nat.mul_dvd_mul hd dvd_rfl, ?_⟩
      calc
        d*t^2 ≡ (F*2^(j-k))*t^2 [MOD 19] := he.mul_right _
        _ ≡ (F*t)*(2^(j-k)*2^k) [MOD 19] := by
          calc
            (F*2^(j-k))*t^2 = ((F*t)*2^(j-k))*t := by ring
            _ ≡ ((F*t)*2^(j-k))*2^k [MOD 19] := ht.mul_left _
            _ = (F*t)*(2^(j-k)*2^k) := by ring
        _ = (F*t)*2^j := by rw [←pow_add,eq]
    · refine ⟨d, ?_, ?_⟩
      · rw [mul_pow]; exact dvd_mul_of_dvd_left hd _
      · calc
          d ≡ F*2^(j-k) [MOD 19] := he
          _ ≡ (F*2^(j-k))*(t*2^k) [MOD 19] := by simpa using ht.symm.mul_left (F*2^(j-k))
          _ = (F*t)*(2^(j-k)*2^k) := by ring
          _ = (F*t)*2^j := by rw [←pow_add,eq]

private theorem initial : CoversPowers 4 2 := by
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases h with h|h|h <;> subst j
  · exact ⟨4,by decide,by decide⟩
  · exact ⟨8,by decide,by decide⟩
  · exact ⟨16,by decide,by decide⟩

private theorem weighted_cover (L : List ℕ) :
    CoversPowers (4*L.prod) (2+(L.map fourthWeight).sum) := by
  induction L with
  | nil => simpa using initial
  | cons t L ih =>
    let B := 2+(L.map fourthWeight).sum
    have hb : 2≤B := by dsimp [B]; omega
    have ht : CoversPowers ((4*L.prod)*t) (B+fourthWeight t) := by
      unfold fourthWeight
      dsimp only
      split
      next h =>
        apply extend ih (by omega)
        rcases h with h|h
        · left; unfold Nat.ModEq; omega
        · right; unfold Nat.ModEq; omega
      next h =>
        split
        next h =>
          apply extend ih (by omega)
          rcases h with h|h
          · left; unfold Nat.ModEq; omega
          · right; unfold Nat.ModEq; omega
        next h =>
          split
          next h =>
            apply extend ih (by omega)
            rcases h with h|h
            · left; unfold Nat.ModEq; omega
            · right; unfold Nat.ModEq; omega
          next h => simpa using (neutral (t:=t) ih)
    simpa [B,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,
      Nat.add_assoc] using ht

/-- On p=1 modulo 19, failure at the fourth denominator bounds the total
weighted multiplicity of the six exceptional permitted prime classes by six. -/
theorem fourth_weight_bound {p : ℕ} (hp : 19<p) (h20 : p%20=1) (hp19 : p%19=1)
    (hn : ¬∃ y z, Represents p ((p+19)/5) y z) :
    ((((p+19)/20).primeFactorsList).map fourthWeight).sum ≤ 6 := by
  let w := (p+19)/20
  let x := (p+19)/5
  have hw : x=4*w := by dsimp [w,x]; omega
  have he : 20*w=p+19 := by dsimp[w]; omega
  have h5 : 5*x=p+19 := by dsimp[x]; omega
  have hx : 0<x := by omega
  have hw0 : w≠0 := by omega
  have hw19 : w%19=1 := by omega
  have hx19 : x%19=4 := by omega
  have hA : (p*x)%19=4 := by rw [Nat.mul_mod,hp19,hx19]
  have pr19 : Nat.Prime 19 := by decide
  have cop : Nat.Coprime 19 (p*x) := pr19.coprime_iff_not_dvd.mpr (by omega)
  by_contra! bad
  change 6 < (w.primeFactorsList.map fourthWeight).sum at bad
  have cov := weighted_cover w.primeFactorsList
  rw [Nat.prod_primeFactorsList hw0, ←hw] at cov
  obtain ⟨d,hd,hs⟩ := cov 9 (by omega)
  have h15 : d%19=15 := by
    change d%19=(x*2^9)%19 at hs
    rw [Nat.mul_mod,hx19] at hs
    exact hs
  apply hn ((coprime_factor_iff (m:=19) (by decide) hp hx h5 cop).mpr ?_)
  have hdiv : x^2 ∣ (p*x)^2 := by rw [mul_pow]; exact dvd_mul_left _ _
  exact ⟨d,dvd_trans hd hdiv, by omega⟩

/-- A bad divisor class of w on the p=1 mod 19 branch immediately gives
the fourth-denominator representation. -/
theorem fourth_allowed_divisors {p : ℕ} (hp : 19<p) (h20 : p%20=1) (hp19 : p%19=1)
    (hn : ¬∃ y z, Represents p ((p+19)/5) y z) :
    ∀ r : ℕ, r ∣ (p+19)/20 → r%19∈[1,2,4,5,7,8,10,11,12] := by
  let w := (p+19)/20
  let x := (p+19)/5
  have hw : x=4*w := by dsimp [w,x]; omega
  have he : 20*w=p+19 := by dsimp[w]; omega
  have h5 : 5*x=p+19 := by dsimp[x]; omega
  have hx : 0<x := by omega
  have hw19 : w%19=1 := by omega
  have hx19 : x%19=4 := by omega
  have hA : (p*x)%19=4 := by rw [Nat.mul_mod,hp19,hx19]
  have cop : Nat.Coprime 19 (p*x) :=
    (show Nat.Prime 19 by decide).coprime_iff_not_dvd.mpr (by omega)
  intro r hr
  change r ∣ w at hr
  have nonzero : r%19≠0 := by
    intro h
    have : 19 ∣ w := dvd_trans (Nat.dvd_of_mod_eq_zero h) hr
    omega
  have select {res k j : ℕ} (h : r%19=res) (hk : k ∣ 16) (hj : j≤2)
      (cert : (k*res^j)%19=15) : False := by
    have hrr : Nat.ModEq 19 r res := by unfold Nat.ModEq; omega
    have hd : k*r^j ∣ x^2 := by
      rw [hw,mul_pow]
      exact Nat.mul_dvd_mul hk (dvd_trans (pow_dvd_pow r hj) (pow_dvd_pow_of_dvd hr 2))
    have ads := dvd_trans hd (show x^2 ∣ (p*x)^2 by rw [mul_pow]; exact dvd_mul_left _ _)
    have same : (k*r^j)%19=(k*res^j)%19 := (hrr.pow j).mul_left k
    have val : (k*r^j)%19=15 := same.trans cert
    exact hn ((coprime_factor_iff (m:=19) (by decide) hp hx h5 cop).mpr ⟨_,ads,by omega⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  by_contra! no
  have cases : r%19=3 ∨ r%19=6 ∨ r%19=9 ∨ r%19=13 ∨ r%19=14 ∨
       r%19=15 ∨ r%19=16 ∨ r%19=17 ∨ r%19=18 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h
  · exact select (k:=8) (j:=2) h (by decide) (by decide) (by decide)
  · exact select (k:=2) (j:=2) h (by decide) (by decide) (by decide)
  · exact select (k:=8) (j:=1) h (by decide) (by decide) (by decide)
  · exact select (k:=2) (j:=2) h (by decide) (by decide) (by decide)
  · exact select (k:=16) (j:=1) h (by decide) (by decide) (by decide)
  · exact select (k:=1) (j:=1) h (by decide) (by decide) (by decide)
  · exact select (k:=8) (j:=2) h (by decide) (by decide) (by decide)
  · exact select (k:=2) (j:=1) h (by decide) (by decide) (by decide)
  · exact select (k:=4) (j:=1) h (by decide) (by decide) (by decide)

private theorem count_le_weight (L : List ℕ)
    (allq : ∀ q∈L, q%19∈[1,2,4,5,7,8,10,11,12]) :
    (L.filter (fun q => q^3%19!=1)).length ≤ (L.map fourthWeight).sum := by
  induction L with
  | nil => simp
  | cons q l ih =>
    have h := allq q (by simp)
    have rest := ih (fun t ht => allq t (List.mem_cons_of_mem q ht))
    have pc : q^3%19=(q%19)^3%19 := Nat.pow_mod _ _ _
    by_cases cube : q^3%19=1
    · simp [cube]; omega
    · have pos : 1≤fourthWeight q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h|h|h|h|h|h|h|h|h <;> rw [h] at pc <;>
          first | solve | simp [fourthWeight,h] | omega
      simp [cube]
      omega

/-- Under failure, at most six prime factors of (p+19)/20, counted with
multiplicity, lie outside the cube roots of one modulo nineteen. -/
theorem fourth_six_exceptional_factors {p : ℕ} (hp : 19<p) (h20 : p%20=1) (hp19 : p%19=1)
    (hn : ¬∃ y z, Represents p ((p+19)/5) y z) :
    ((((p+19)/20).primeFactorsList).filter (fun q => q^3%19!=1)).length ≤ 6 := by
  refine le_trans (count_le_weight _ ?_) (fourth_weight_bound hp h20 hp19 hn)
  intro q hq
  exact fourth_allowed_divisors hp h20 hp19 hn q (Nat.dvd_of_mem_primeFactorsList hq)

#print axioms fourth_allowed_divisors
#print axioms fourth_six_exceptional_factors
#print axioms fourth_weight_bound

end Erdos242Egyptian
