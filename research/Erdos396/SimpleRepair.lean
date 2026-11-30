module

public import PassingPrimes
public import OneCarrySieve
public import RepeatedDensity
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- Each prime square away from the slope excludes at most one residue of
the affine parameter for a given site. -/
private theorem affine_square_count (U V s p N : ℕ) (hp : p.Prime)
    (unit : ¬p∣V) (positive : ∀ t∈Ico N (N+N), s≤U+V*t) :
    ((Ico N (N+N)).filter (fun t => p^2∣U+V*t-s)).card≤N/p^2+1 := by
  have co := (hp.coprime_iff_not_dvd.mpr unit).pow_left 2
  convert affine_residues_card (A:=N) (N:=N) (a:=U) (d:=V)
    (z:=p^2) (pow_pos hp.pos _) co {s%p^2} using 1
  · congr 1
    ext t
    simp only [mem_filter,mem_singleton]
    exact and_congr_right (fun ht => (Nat.modEq_iff_dvd' (positive t ht)).symm.trans
      (eq_comm : s%p^2=(U+V*t)%p^2 ↔ (U+V*t)%p^2=s%p^2))
  · simp

private theorem affine_square_sieve_count_from_tail (U V L N H M : ℕ) (primeAt : ℕ→ℕ)
    (tail : (∑ i∈range H, N/(primeAt i)^2)≤M)
    (positive : ∀ t∈Ico N (N+N), L<U+V*t) :
    let squareHits := (range L).biUnion (fun j => (range H).biUnion (fun i =>
      (Ico N (N+N)).filter (fun t =>
        let p := primeAt i
        p.Prime ∧ ¬p∣V ∧ p^2∣U+V*t-(j+1))))
    squareHits.card≤L*(M+H) := by
  classical
  intro squares
  have count (j : ℕ) (hj : j∈range L) (i : ℕ) :
      ((Ico N (N+N)).filter (fun t => let p := primeAt i
        p.Prime ∧ ¬p∣V ∧ p^2∣U+V*t-(j+1))).card≤N/(primeAt i)^2+1 := by
    by_cases hp : (primeAt i).Prime
    · by_cases unit : (primeAt i)∣V
      · simp [hp,unit]
      · simpa [hp,unit] using affine_square_count U V (j+1) (primeAt i) N hp unit
          (fun t ht => (Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans (positive t ht).le)
    · simp [hp]
  have site (j : ℕ) (hj : j∈range L) :
      ((range H).biUnion (fun i =>
        (Ico N (N+N)).filter (fun t => let p := primeAt i
          p.Prime ∧ ¬p∣V ∧ p^2∣U+V*t-(j+1)))).card≤M+H := calc
    _ ≤ ∑ i∈range H, (N/(primeAt i)^2+1) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => count j hj i))
    _ ≤ M+H := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.mul_one]
      exact Nat.add_le_add_right tail _
  calc
    _ ≤ ∑ j∈range L, _ := Finset.card_biUnion_le
    _ ≤ ∑ _j∈range L, (M+H) := Finset.sum_le_sum site
    _ = _ := by simp

theorem affine_square_sieve_count (U V L N F H : ℕ) (hF : 0<F)
    (positive : ∀ t∈Ico N (N+N), L<U+V*t) :
    let squareHits := (range L).biUnion (fun j => (range H).biUnion (fun i =>
      (Ico N (N+N)).filter (fun t =>
        let p := F+i+1
        p.Prime ∧ ¬p∣V ∧ p^2∣U+V*t-(j+1))))
    squareHits.card≤L*(N/F+H) := by
  exact affine_square_sieve_count_from_tail U V L N H _ (fun i => F+i+1)
    ((Nat.le_add_right _ _).trans (quotient_square_tail N F H hF)) positive

theorem affine_odd_square_sieve_count (U V L N F H : ℕ) (hF : 0<F)
    (positive : ∀ t∈Ico N (N+N), L<U+V*t) :
    let squareHits := (range L).biUnion (fun j => (range H).biUnion (fun i =>
      (Ico N (N+N)).filter (fun t =>
        let p := F+2*i+1
        p.Prime ∧ ¬p∣V ∧ p^2∣U+V*t-(j+1))))
    squareHits.card≤L*(N/F/2+H) := by
  apply affine_square_sieve_count_from_tail U V L N H _ (fun i => F+2*i+1) _ positive
  exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by
    rw [Nat.mul_comm]
    exact (Nat.le_add_right _ _).trans (odd_quotient_tail N F H hF))

/-- Power cutoff for the linear repair, independent of the old endpoint. -/
def simpleRepairDepth (L : ℕ) : ℕ := oneCarryDepth L+2

theorem simpleRepairDepth_comparison (L : ℕ) :
    4*simpleRepairDepth L=2*logDigitDepth L 1+8 := by
  simp only [simpleRepairDepth,oneCarryDepth,logDigitDepth,
    show 32*(L+1)*(1+1)=64*(L+1) by ring]
  omega

set_option maxHeartbeats 750000 in
/-- A modulus-independent logarithmic cutoff, together with simplicity of
all still failing primes, on the same extension that repairs every old
factor. This theorem uses a linear extension of the endpoint. -/
theorem simple_factor_repair {X L : ℕ} (hX : L<X) (align : binomialAlignment L∣X)
    (A : ℕ) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u-s) ∧ (X-s∣(X*u-s).centralBinom) ∧
      (X-s).Coprime ((X*u-s)/(X-s)) ∧
      ∀ p : ℕ, p.Prime → (X*u-s).centralBinom.factorization p<(X*u-s).factorization p →
        X*u<p^(simpleRepairDepth L) ∧ (X*u-s).factorization p=1 := by
  classical
  obtain ⟨a,d,ap,dp,only,success⟩ := all_old_repair_progression (R:=1) hX (one_dvd X)
  by_cases zero : L=0
  · exact ⟨A+1,by omega,fun _ hs h => by omega⟩
  let F := 2*L
  let U := X*a
  let V := X*d
  let J := A+a+d+X+F+(U+2*V)+16*L^2*(U+2*V)+3
  let B := 2^(2^J)
  let H := oneCarryDepth L
  let E := H+1
  let N := B^E
  have j2 := J.lt_two_pow_self
  have jb := (2^J).lt_two_pow_self
  have constants : A+a+d+X+F+(U+2*V)+16*L^2*(U+2*V)+3<B := by dsimp only [B,J] at *; omega
  have posB : 0<B := by omega
  have Ep : 0<E := by dsimp [E]; omega
  have pn : 0<N := pow_pos posB _
  have boundN : B≤N := Nat.le_self_pow Ep.ne' B
  have positive (t : ℕ) (_ : t∈Ico N (N+N)) : L<U+V*t := by
    rw [show U+V*t=X*(a+d*t) by dsimp [U,V]; ring]
    exact hX.trans_le (Nat.le_mul_of_pos_right X (by omega))
  let K := Nat.sqrt (U+V*(N+N))
  let Z := (range L).biUnion (fun j => (range K).biUnion (fun i =>
      (Ico N (N+N)).filter (fun t =>
        let p := F+2*i+1
        p.Prime ∧ ¬p∣V ∧ p^2∣U+V*t-(j+1))))
  have zcap : 2*Z.card≤N := by
    have count : Z.card≤L*(N/F/2+K) := affine_odd_square_sieve_count U V L N F K
      (by dsimp [F]; omega) positive
    have first : 4*(L*(N/F/2))≤N := calc
      _ = F*(N/F/2*2) := by dsimp [F]; ring
      _ ≤ F*(N/F) := Nat.mul_le_mul_left F (Nat.div_mul_le_self _ _)
      _ ≤ N := by simpa only [Nat.mul_comm F] using Nat.div_mul_le_self N F
    have square : K^2≤(U+2*V)*N := calc
      _ ≤ U+V*(N+N) := Nat.sqrt_le' _
      _ ≤ U*N+V*(N+N) := Nat.add_le_add_right (Nat.le_mul_of_pos_right U pn) _
      _ = (U+2*V)*N := by ring
    have smallSlope : 16*L^2*(U+2*V)≤N := by
      apply Nat.le_trans _ boundN
      omega
    have second : 4*(L*K)≤N := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (calc
      (4*(L*K))^2 = (16*L^2)*K^2 := by ring
      _ ≤ (16*L^2)*((U+2*V)*N) := Nat.mul_le_mul_left _ square
      _ = (16*L^2*(U+2*V))*N := by ring
      _ ≤ N^2 := by
        simpa only [pow_two, pow_one] using Nat.mul_le_mul_right N smallSlope)
    rw [Nat.mul_add] at count
    omega
  obtain ⟨t,ht,out,small⟩ := affine_one_carry_avoiding U V L J N N Z zcap le_rfl positive
  let u := a+d*t
  have up : 0<u := by dsimp [u]; omega
  have lx := hX.trans_le (Nat.le_mul_of_pos_right X up)
  have tu : t≤u := (Nat.le_mul_of_pos_left _ dp).trans (by dsimp [u]; omega)
  have eqN : X*u=U+V*t := by dsimp [u,U,V]; ring
  have full : X*u<B^(simpleRepairDepth L) := calc
    _ = U+V*t := eqN
    _ ≤ U+V*(N+N) := Nat.add_le_add_left
      (Nat.mul_le_mul_left V (Finset.mem_Ico.mp ht).2.le) U
    _ ≤ U*N+V*(N+N) := Nat.add_le_add_right (Nat.le_mul_of_pos_right U pn) _
    _ = (U+2*V)*N := by ring
    _ < B*N := Nat.mul_lt_mul_of_pos_right (by omega) pn
    _ = B^(simpleRepairDepth L) := by
      change B*B^E=B^(E+1)
      exact (pow_succ' B E).symm
  have ext := aligned_extension_at (R:=1) hX up align (success t)
  simp only [pow_one] at ext success
  refine ⟨u,by have := (Finset.mem_Ico.mp ht).1; omega,?_⟩
  intro s hs hsL
  obtain ⟨div,passed,cop⟩ := ext s hs hsL
  refine ⟨div,passed,cop,?_⟩
  intro p hp failure
  have mn : 0<X*u-s := by omega
  have pbig : 2*L<p := by
    by_contra! pf
    exact failure.not_ge ((blockFactor_data (align.trans (dvd_mul_right X u)) lx hs hsL).2.2.2 p hp pf)
  have hit : p∣X*u-s := (hp.dvd_iff_one_le_factorization mn.ne').mpr (by omega)
  have npV : ¬p∣V := by
    intro pv
    rcases hp.dvd_mul.mp pv with px | pd
    · have hpd := Nat.dvd_sub (px.trans (dvd_mul_right X u)) hit
      rw [show X*u-(X*u-s)=s by omega] at hpd
      exact (Nat.not_dvd_of_pos_of_lt hs (by omega)) hpd
    · obtain ⟨_,s₀,sp,sl,old⟩ := only p hp pd
      obtain ⟨same,pass⟩ := success t s₀ sp sl p hp (by omega) old
      have oldpos := (hp.dvd_iff_one_le_factorization (by omega : X-s₀≠0)).mp old
      have new : p∣X*u-s₀ :=
        (hp.dvd_iff_one_le_factorization (by omega : X*u-s₀≠0)).mpr (by
          change 1≤(X*(a+d*t)-s₀).factorization p
          omega)
      rcases lt_trichotomy s s₀ with lt | eq | lt
      · have df := Nat.dvd_sub hit new
        rw [show X*u-s-(X*u-s₀)=s₀-s by omega] at df
        exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<s₀-s) (by omega)) df
      · subst s₀
        exact failure.not_ge (same ▸ pass)
      · have df := Nat.dvd_sub new hit
        rw [show X*u-s₀-(X*u-s)=s-s₀ by omega] at df
        exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<s-s₀) (by omega)) df
  have simple : (X*u-s).factorization p=1 := by
    by_contra! unequal
    have sq : p^2∣X*u-s := (hp.pow_dvd_iff_le_factorization mn.ne').mpr (by omega)
    have sqLe := Nat.le_of_dvd mn sq
    have large : p≤K := Nat.le_sqrt'.mpr (calc
      p^2 ≤ X*u-s := sqLe
      _ ≤ X*u := Nat.sub_le ..
      _ = U+V*t := eqN
      _ ≤ U+V*(N+N) := Nat.add_le_add_left
        (Nat.mul_le_mul_left V (Finset.mem_Ico.mp ht).2.le) U)
    apply out
    refine Finset.mem_biUnion.mpr ⟨s-1,Finset.mem_range.mpr (by omega),?_⟩
    have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
    refine Finset.mem_biUnion.mpr ⟨(p-(F+1))/2,Finset.mem_range.mpr (by omega),?_⟩
    refine Finset.mem_filter.mpr ⟨ht,?_⟩
    simp only [show F+2*((p-(F+1))/2)+1=p by dsimp [F]; omega,
      show s-1+1=s by omega,←eqN]
    exact ⟨hp,npV,sq⟩
  refine ⟨full.trans_le (Nat.pow_le_pow_left ?_ _),simple⟩
  by_contra! below
  have odd : p≠2 := by
    intro he
    subst p
    have hL : L=0 := by omega
    omega
  have carried := small s hs hsL p hp odd (by omega) below npV (eqN ▸ hit)
  rw [←eqN] at carried
  omega

/-- Only new primes above the cutoff require a test, and a single carry is
enough at each such prime. This is an exact criterion on the repaired
linear extension. -/
theorem simple_factor_repair_criterion {X L : ℕ} (hX : L<X)
    (align : binomialAlignment L∣X) (A : ℕ) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u-s) ∧ (X-s∣(X*u-s).centralBinom) ∧
      (X-s).Coprime ((X*u-s)/(X-s)) ∧
      ((X*u-s∣(X*u-s).centralBinom) ↔
        ∀ p∈middleFactors ((X*u-s)/(X-s)) (X*u) (simpleRepairDepth L),
          0<boundedCarries (simpleRepairDepth L) p (X*u-s)) := by
  obtain ⟨u,large,repair⟩ := simple_factor_repair hX align A
  have lx := hX.trans_le (Nat.le_mul_of_pos_right X (by omega : 0<u))
  refine ⟨u,large,?_⟩
  intro s hs hsL
  obtain ⟨div,pass,cop,residual⟩ := repair s hs hsL
  let m := X-s
  let n := X*u-s
  let C := simpleRepairDepth L
  have mp : 0<m := by dsimp only [m]; omega
  have np : 0<n := by dsimp only [n]; omega
  have nx : n≤X*u := Nat.sub_le ..
  have qp : 0<n/m := Nat.div_pos (Nat.le_of_dvd np div) mp
  have fact : m*(n/m)=n := Nat.mul_div_cancel' div
  refine ⟨div,pass,cop,?_⟩
  change (n∣n.centralBinom) ↔
    ∀ p∈middleFactors (n/m) (X*u) C, 0<boundedCarries C p n
  constructor
  · intro yes p hm
    obtain ⟨primeFactor,above⟩ := Finset.mem_filter.mp hm
    have prime := Nat.prime_of_mem_primeFactors primeFactor
    have hit := (Nat.dvd_of_mem_primeFactors primeFactor).trans (Nat.div_dvd_of_dvd div)
    have val := (prime.dvd_iff_one_le_factorization np.ne').mp hit
    rw [←boundedCarries_exact np nx prime above]
    exact val.trans ((Nat.factorization_le_iff_dvd np.ne' (Nat.centralBinom_ne_zero n)).mpr yes p)
  · intro oneCarry
    apply (Nat.factorization_le_iff_dvd np.ne' (Nat.centralBinom_ne_zero n)).mp
    intro p
    by_cases prime : p.Prime
    · by_contra! fail
      obtain ⟨above,simple⟩ := residual p prime fail
      have old : ¬p∣m := by
        intro pm
        have mem : p∈m.primeFactors := Nat.mem_primeFactors.mpr ⟨prime,pm,mp.ne'⟩
        have passed := Finset.mem_filter.mp (old_primes_pass mp np div pass cop mem)
        exact fail.not_ge passed.2
      have hit := (prime.dvd_iff_one_le_factorization np.ne').mpr (by omega)
      have new := (prime.dvd_mul.mp (fact.symm ▸ hit)).resolve_left old
      have tested : p∈middleFactors (n/m) (X*u) C := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime,new,qp.ne'⟩,above⟩
      have carried := oneCarry p tested
      rw [←boundedCarries_exact np nx prime above] at carried
      change n.factorization p = 1 at simple
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

end Erdos396.LocalCarries
