module

public import DenseLinear
public import FiniteMiddle

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

private theorem dyadic_parameter_scale {E K N : ℕ} (hE : 0<E) (hK : 0<K)
    (lower : 2^(K*E)≤N) :
    ∃ J : ℕ, K≤2^(2^J) ∧ (2^(2^J))^E≤N ∧ N<(2^(2^J))^(2*E) := by
  let k := Nat.log 2 N/E
  let J := Nat.log 2 k
  have kk : K≤k := (Nat.le_div_iff_mul_le hE).mpr (Nat.le_log_of_pow_le (by decide) lower)
  have kp := hK.trans_le kk
  have np : 0<N := (by positivity : 0<2^(K*E)).trans_le lower
  have left : 2^J≤k := Nat.pow_log_le_self 2 kp.ne'
  have right : k<2^(J+1) := Nat.lt_pow_succ_log_self (by decide) k
  have lowerB := Nat.pow_le_pow_right (n:=2) (by decide) (show J+1≤2^J from J.lt_two_pow_self)
  refine ⟨J,(kk.trans right.le).trans lowerB,?_,?_⟩
  · rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hE).mp left)).trans
      (Nat.pow_log_le_self 2 np.ne')
  · rw [←pow_mul]
    have up := (Nat.div_lt_iff_lt_mul hE).mp right
    rw [pow_succ] at up
    have same : 2^J*2*E=2^J*(2*E) := Nat.mul_assoc .. 
    rw [same] at up
    exact (Nat.lt_pow_succ_log_self (by decide) N).trans_le
      (Nat.pow_le_pow_right (by decide) up)

/-- The carry check below the displayed power of the endpoint, together
with the fact that every prime beyond the window length is simple. -/
def SimplePowerWindow (L T C X : ℕ) : Prop :=
  ∀ s : ℕ, 0<s → s≤L →
    (∀ p : ℕ, p.Prime → p≤L →
      (X-s).factorization p + T ≤ (X-s).centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → p^C≤X →
      (X-s).factorization p ≤ (X-s).centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → L<p → (X-s).factorization p≤1)

/-- More than a quarter of the parameters in *every* sufficiently large
dyadic interval of a fixed progression give a simultaneous simple-prime
window. The exponent depends only on L. -/
theorem dense_simple_power_windows (L T Q : ℕ) (hQ : 0<Q) :
    let C:=2*(2*digitDepth L 1+1)+1
    ∃ M N₀ : ℕ, 0<M ∧ Q∣M ∧ L<M ∧ ∀ N≥N₀, ∃ W : Finset ℕ,
      W⊆Ico N (N+N) ∧ N<4*W.card ∧ ∀ t∈W, SimplePowerWindow L T C (M*t) := by
  classical
  let E := 2*digitDepth L 1+1
  let C := 2*E+1
  let F := 16*L+2
  let prec := L+(L+T)+1
  let M := Q*((L+1)*F.factorial^prec)
  have facpos : 0<F.factorial^prec := pow_pos (Nat.factorial_pos _) _
  have lm : L<M := (Nat.lt_succ_self _).trans_le
    ((Nat.le_mul_of_pos_right _ facpos).trans (Nat.le_mul_of_pos_left _ hQ))
  have mp : 0<M := by omega
  have fac : F.factorial^prec∣M :=
    (dvd_mul_left (F.factorial^prec) (L+1)).trans (dvd_mul_left _ Q)
  let K := 2*M+2
  let N₀ := max (128*L^2*M) (2^(K*E))
  refine ⟨M,N₀,mp,dvd_mul_right _ _,lm,?_⟩
  intro N big
  have rangeSize : 128*L^2*M≤N := (le_max_left ..).trans big
  have cover : 2^(K*E)≤N := (le_max_right ..).trans big
  have np : 0<N := (by positivity : 0<2^(K*E)).trans_le cover
  obtain ⟨J,bigB,fit,up⟩ := dyadic_parameter_scale (by dsimp [E];omega)
    (by dsimp [K];omega) cover
  let B := 2^(2^J)
  let W := (Ico N (N+N)).filter (fun t => SimplePowerWindow L T C (M*t))
  refine ⟨W,Finset.filter_subset ..,?_,fun t ht => (Finset.mem_filter.mp ht).2⟩
  by_contra! few
  obtain ⟨t,ht,out,sites⟩ := linear_interval_avoiding M L J N F W lm
    (by dsimp [F]; omega) rangeSize fit few
  have tpos : 0<t := np.trans_le (Finset.mem_Ico.mp ht).1
  have LX := lm.trans_le (Nat.le_mul_of_pos_right M tpos)
  have mB : 2*M≤B := (by dsimp [K];omega : 2*M≤K).trans bigB
  have bx : M*t<B^C := calc
    _ < M*(N+N) := Nat.mul_lt_mul_of_pos_left (Finset.mem_Ico.mp ht).2 mp
    _ = (2*M)*N := by ring
    _ < (2*M)*B^(2*E) := Nat.mul_lt_mul_of_pos_left up (by omega)
    _ ≤ B*B^(2*E) := Nat.mul_le_mul_right _ mB
    _ = B^C := (pow_succ' B (2*E)).symm
  apply out
  refine Finset.mem_filter.mpr ⟨ht,?_⟩
  intro s hs hsL
  have ms : 0<M*t-s := by omega
  have eqn : M*t-s+s=M*t := Nat.sub_add_cancel (by omega)
  have small (p : ℕ) (hp : p.Prime) (smallp : p≤F) :
      (M*t-s).factorization p+T ≤ (M*t-s).centralBinom.factorization p := by
    apply surplus_before_multiple ms hp hs hsL
    rw [eqn]
    exact ((pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos smallp) prec).trans fac).trans
      (dvd_mul_right M t)
  have lengthF : L≤F := by dsimp [F]; omega
  refine ⟨fun p hp hl => small p hp (hl.trans lengthF),?_,?_⟩
  · intro p hp test
    by_cases low : p≤F
    · have := small p hp low; omega
    · have two : 2≤F := by dsimp [F]; omega
      have less : p<B := Nat.lt_of_not_ge (fun rev => bx.not_ge
        ((Nat.pow_le_pow_left rev C).trans test))
      exact (sites s hs hsL).1 p hp (by omega) (by omega) less
  · intro p hp above
    by_cases low : p≤F
    · have once : p∣M*t := (dvd_pow_self p (by dsimp [prec];omega : prec≠0)).trans
        (((pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos low) prec).trans fac).trans (dvd_mul_right M t))
      have absent : ¬p∣M*t-s := by
        intro hit
        have two : p∣M*t-s+s := by rw [eqn]; exact once
        exact (Nat.not_dvd_of_pos_of_lt hs (hsL.trans_lt above)) ((Nat.dvd_add_iff_right hit).mpr two)
      rw [Nat.factorization_eq_zero_of_not_dvd absent]; omega
    · exact (sites s hs hsL).2 p hp (by omega)

/-- At a site of a simple power window, one carry at one of C levels for
each candidate prime is necessary and sufficient. -/
theorem simple_site_iff_one_carry {L T C X s : ℕ} (hLX : L<X) (scale : L^C≤X)
    (window : SimplePowerWindow L T C X) (hs : 0<s) (hsL : s≤L) :
    (X-s∣(X-s).centralBinom) ↔
      ∀ p∈middleFactors (X-s) X C, ∃ i : ℕ, 1 ≤ i ∧ i ≤ C ∧
        p^i≤(X-s)%p^i+(X-s)%p^i := by
  let m := X-s
  have mp : 0<m := by dsimp only [m]; omega
  obtain ⟨_,local',simple⟩ := window s hs hsL
  rw [site_iff_finite_middle mp (Nat.sub_le _ _) local']
  have site {p : ℕ} (mem : p∈middleFactors m X C) :
      m.factorization p≤boundedCarries C p m ↔
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ C ∧ p^i≤m%p^i+m%p^i := by
    obtain ⟨divides,large⟩ := Finset.mem_filter.mp mem
    have prime := Nat.prime_of_mem_primeFactors divides
    have over : L<p := Nat.lt_of_not_ge (fun rev => large.not_ge ((Nat.pow_le_pow_left rev C).trans scale))
    have upper : m.factorization p≤1 := simple p prime over
    rw [←Nat.support_factorization] at divides
    have nonzero := Finsupp.mem_support_iff.mp divides
    have one : m.factorization p=1 := by omega
    rw [one]
    change 0<((Ico 1 (C+1)).filter _).card ↔ _
    rw [Finset.card_pos]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨ran,carry⟩ := Finset.mem_filter.mp hi
      obtain ⟨lo,up⟩ := Finset.mem_Ico.mp ran
      exact ⟨i,lo,by omega,carry⟩
    · rintro ⟨i,lo,up,carry⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,by omega⟩,carry⟩⟩
  exact ⟨fun h p hp => (site hp).mp (h p hp),fun h p hp => (site hp).mpr (h p hp)⟩

end Erdos396.LocalCarries
