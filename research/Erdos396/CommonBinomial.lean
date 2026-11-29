module

public import MultiplierRemoval
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- If p divides the site and the shift is less than p/2, the entire
p-adic valuation of the central binomial coefficient is unchanged. -/
theorem centralBinom_shift_valuation {m p : ℕ} (hp : p.Prime) (hit : p∣m) (s : ℕ)
    (nearby : 2*s<p) :
    (m+s).centralBinom.factorization p=m.centralBinom.factorization p := by
  induction s with
  | zero => simp
  | succ s ih =>
    have den : ¬p∣(m+s)+1 := by
      rw [Nat.add_assoc]
      exact fun bad => (Nat.not_dvd_of_pos_of_lt (by omega : 0<s+1) (by omega))
        ((Nat.dvd_add_iff_right hit).mpr bad)
    have odd : ¬p∣2*(m+s)+1 := by
      rw [show 2*(m+s)+1=2*m+(2*s+1) by ring]
      exact fun bad => (Nat.not_dvd_of_pos_of_lt (by omega : 0<2*s+1) (by omega))
        ((Nat.dvd_add_iff_right (hit.trans (dvd_mul_left m 2))).mpr bad)
    have two : ¬p∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have num : ¬p∣2*(2*(m+s)+1) := fun bad => (hp.dvd_mul.mp bad).elim two odd
    have step := congrArg (fun z : ℕ => z.factorization p) (Nat.succ_mul_centralBinom_succ (m+s))
    simp only [Nat.factorization_mul (by omega : m+s+1≠0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (by positivity : 2*(2*(m+s)+1)≠0) (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd den,
      Nat.factorization_eq_zero_of_not_dvd num,Nat.zero_add] at step
    exact step.trans (ih (by omega))

/-- A single prescribed alignment supplies all small-prime surpluses and
makes the factors (X−s)/s rough and pairwise coprime. -/
def binomialAlignment (L : ℕ) := (2*L+2).factorial^(2*L+2)

def blockFactor (X s : ℕ) := (X-s)/s

theorem blockFactor_data {X L : ℕ} (aligned : binomialAlignment L∣X) (hX : L<X)
    {s : ℕ} (hs : 0<s) (hsL : s≤L) :
    X-s=s*blockFactor X s ∧ 0<blockFactor X s ∧
    (∀ p : ℕ, p.Prime → p∣blockFactor X s → 2*L<p) ∧
    (∀ p : ℕ, p.Prime → p≤2*L →
      (X-s).factorization p≤(X-s).centralBinom.factorization p) := by
  let F := (2*L+2).factorial
  have sF : s∣F := Nat.dvd_factorial hs (by omega)
  have fX : F∣X := (dvd_pow_self F (by omega : 2*L+2≠0)).trans aligned
  have sm : s∣X-s := Nat.dvd_sub (sF.trans fX) (dvd_refl _)
  have shape : X-s=s*blockFactor X s := (Nat.mul_div_cancel' sm).symm
  have mp : 0<X-s := by omega
  have zp : 0<blockFactor X s := by
    by_contra! no
    rw [show blockFactor X s=0 by omega,Nat.mul_zero] at shape
    omega
  refine ⟨shape,zp,?_,?_⟩
  · intro p hp hit
    by_contra! small
    have pF : p∣F := Nat.dvd_factorial hp.pos (by omega)
    have ps : s*p∣X := (Nat.mul_dvd_mul sF pF).trans
      ((by rw [←pow_two]; exact pow_dvd_pow F (by omega : 2≤2*L+2) : F*F∣binomialAlignment L).trans aligned)
    obtain ⟨k,hk⟩ := ps
    have eq : X=s*(blockFactor X s+1) := by rw [Nat.mul_add,Nat.mul_one,←shape]; omega
    have canc := Nat.eq_of_mul_eq_mul_left hs (show s*(blockFactor X s+1)=s*(p*k) by rw [←eq,←Nat.mul_assoc,←hk])
    have both : p∣blockFactor X s+1 := canc ▸ dvd_mul_right p k
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hit).mpr both)
  · intro p hp small
    have FP : p∣F := Nat.dvd_factorial hp.pos (by omega)
    have power : p^(L+(L+0)+1)∣X := (pow_dvd_pow_of_dvd FP _).trans
      ((pow_dvd_pow F (by omega : L+(L+0)+1≤2*L+2)).trans aligned)
    have eq : X-s+s=X := Nat.sub_add_cancel (by omega)
    exact surplus_before_multiple (T:=0) mp hp hs hsL (by rw [eq]; exact power)

theorem aligned_site_iff_endpoint_dvd {X L s : ℕ} (aligned : binomialAlignment L∣X)
    (hX : L<X) (hs : 0<s) (hsL : s≤L) :
    (X-s∣(X-s).centralBinom) ↔ blockFactor X s∣X.centralBinom := by
  obtain ⟨shape,zp,rough,small⟩ := blockFactor_data aligned hX hs hsL
  have mp : 0<X-s := by omega
  have eqn : X-s+s=X := Nat.sub_add_cancel (by omega)
  have vals {p : ℕ} (hp : p.Prime) (big : 2*L<p) (hit : p∣X-s) :
      (X-s).factorization p=(blockFactor X s).factorization p ∧
      X.centralBinom.factorization p=(X-s).centralBinom.factorization p := by
    constructor
    · rw [shape,Nat.factorization_mul hs.ne' zp.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hs (by omega : s<p)),Nat.zero_add]
    · simpa only [eqn] using centralBinom_shift_valuation hp hit s (by omega)
  rw [←Nat.factorization_le_iff_dvd mp.ne' (Nat.centralBinom_ne_zero _),
      ←Nat.factorization_le_iff_dvd zp.ne' (Nat.centralBinom_ne_zero _)]
  constructor
  · intro yes p
    by_cases hp : p.Prime
    · by_cases hit : p∣blockFactor X s
      · have hitm : p∣X-s := by rw [shape]; exact hit.trans (dvd_mul_left _ _)
        obtain ⟨v,b⟩ := vals hp (rough p hp hit) hitm
        rw [b,←v]
        exact yes p
      · simp [Nat.factorization_eq_zero_of_not_dvd hit]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro yes p
    by_cases hp : p.Prime
    · by_cases low : p≤2*L
      · exact small p hp low
      · by_cases hit : p∣X-s
        · obtain ⟨v,b⟩ := vals hp (by omega) hit
          rw [v,←b]
          exact yes p
        · simp [Nat.factorization_eq_zero_of_not_dvd hit]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The product of the rough pieces is a single ordinary binomial
coefficient. Its proof makes no squarefreeness assumption. -/
theorem blockFactor_product {X L : ℕ} (aligned : binomialAlignment L∣X) (hX : L<X) :
    (∏ i∈range L, blockFactor X (i+1))=(X-1).choose L := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos L)
  calc
    _ = ∏ i∈range L, (i+1)*blockFactor X (i+1) := by
      nth_rw 1 [Nat.factorial_eq_prod_range_add_one]
      exact Finset.prod_mul_distrib.symm
    _ = ∏ i∈range L, (X-1-i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have il := Finset.mem_range.mp hi
      rw [←(blockFactor_data aligned hX (Nat.succ_pos i) (by omega)).1]
      omega
    _ = _ := (Nat.descFactorial_eq_prod_range _ _).symm.trans (Nat.descFactorial_eq_factorial_mul_choose _ _)

theorem blockFactor_coprime {X L : ℕ} (aligned : binomialAlignment L∣X) (hX : L<X)
    {i j : ℕ} (hi : i<L) (hj : j<L) (ne : i≠j) :
    (blockFactor X (i+1)).Coprime (blockFactor X (j+1)) := by
  by_contra no
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  obtain ⟨si,_,rough,_⟩ := blockFactor_data aligned hX (Nat.succ_pos i) (by omega : i+1≤L)
  obtain ⟨sj,_,_,_⟩ := blockFactor_data aligned hX (Nat.succ_pos j) (by omega : j+1≤L)
  have large := rough p hp h1
  have ai : p∣X-(i+1) := by rw [si]; exact h1.trans (dvd_mul_left _ _)
  have aj : p∣X-(j+1) := by rw [sj]; exact h2.trans (dvd_mul_left _ _)
  rcases lt_or_gt_of_ne ne with ij | ji
  · have d := Nat.dvd_sub ai aj
    rw [show X-(i+1)-(X-(j+1))=j-i by omega] at d
    have := Nat.le_of_dvd (by omega : 0<j-i) d
    omega
  · have d := Nat.dvd_sub aj ai
    rw [show X-(j+1)-(X-(i+1))=i-j by omega] at d
    have := Nat.le_of_dvd (by omega : 0<i-j) d
    omega

/-- Every site in an aligned block passes if and only if a single binomial
coefficient divides the central binomial coefficient at the common endpoint. -/
theorem aligned_window_iff_single_choose {X L : ℕ} (aligned : binomialAlignment L∣X)
    (hX : L<X) :
    (∀ s : ℕ, 0<s → s≤L → X-s∣(X-s).centralBinom) ↔ (X-1).choose L∣X.centralBinom := by
  rw [←blockFactor_product aligned hX]
  constructor
  · intro h
    apply Finset.prod_dvd_of_isRelPrime
    · intro i hi j hj ne
      exact Nat.coprime_iff_isRelPrime.mp (blockFactor_coprime aligned hX
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ne)
    · intro i hi
      have le := Finset.mem_range.mp hi
      exact (aligned_site_iff_endpoint_dvd aligned hX (Nat.succ_pos i) (by omega)).mp
        (h (i+1) (by omega) (by omega))
  · intro h s hs hsL
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    exact (aligned_site_iff_endpoint_dvd aligned hX hs hsL).mpr
      ((Finset.dvd_prod_of_mem (fun j => blockFactor X (j+1)) (Finset.mem_range.mpr (by omega))).trans h)

/-- Exact registered common-multiplier assertion, restated using one
ordinary binomial divisibility for each prescribed length and alignment. -/
theorem weighted_iff_single_choose : WeightedWindows ↔ ∀ L : ℕ, ∃ X : ℕ,
    L<X ∧ binomialAlignment L∣X ∧ (X-1).choose L∣X.centralBinom := by
  constructor
  · intro w L
    have pos : 0<binomialAlignment L := pow_pos (Nat.factorial_pos _) _
    obtain ⟨a,_,aligned,sites⟩ := aligned_ordinary_of_weighted w 0 L 0 0 (binomialAlignment L) pos
    refine ⟨a+L+1,by omega,aligned,(aligned_window_iff_single_choose aligned (by omega)).mp ?_⟩
    intro s hs hsL
    have site := (sites (L-s) (by omega)).1
    rw [show a+(L-s)+1=a+L+1-s by omega] at site
    exact site
  · intro all
    apply weighted_iff_ordinary.mpr
    intro L
    obtain ⟨X,hX,aligned,one⟩ := all L
    have good := (aligned_window_iff_single_choose aligned hX).mpr one
    refine ⟨X-L-1,?_⟩
    intro j hj
    have site := good (L-j) (by omega) (by omega)
    rw [show X-(L-j)=X-L-1+j+1 by omega] at site
    exact site

end Erdos396.LocalCarries
