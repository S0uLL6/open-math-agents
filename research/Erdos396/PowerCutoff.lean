module

public import ParameterCount
public import PrimeBands
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.GeomSum

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

private theorem level_in_band {p i : ℕ} (mem : p∈primeBand (2^i)) :
    Nat.log 2 (Nat.log 2 p)=i := by
  obtain ⟨ran,prime⟩ := Finset.mem_filter.mp mem
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ran
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact Nat.le_log_of_pow_le (by decide) lo
  · rw [pow_succ,Nat.mul_comm (2^i) 2]
    exact Nat.log_lt_of_lt_pow prime.ne_zero hi

private theorem in_band_at_level {p : ℕ} (hp : p.Prime) :
    p∈primeBand (2^(Nat.log 2 (Nat.log 2 p))) := by
  let k := Nat.log 2 p
  have hk : 0<k := Nat.le_log_of_pow_le (by decide : 1<2) (by simpa using hp.two_le : 2^1≤p)
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,hp⟩
  · exact (Nat.pow_le_pow_right (by decide) (Nat.pow_log_le_self 2 hk.ne')).trans
      (Nat.pow_log_le_self 2 hp.ne_zero)
  · have top := Nat.lt_pow_succ_log_self (by decide : 1<2) k
    rw [pow_succ,Nat.mul_comm] at top
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) p).trans_le
      (Nat.pow_le_pow_right (by decide) top)

private theorem periods_fit (b H J i p : ℕ) (hi : i<J) (mem : p∈primeBand (2^i)) :
    p^(b*(H*2^(J-1-i))+1)≤2^((b*H+1)*2^J) := by
  have hi2 : i+1≤J := by omega
  have group : 2^(i+1)*2^(J-1-i)=2^J := by
    rw [←pow_add,show i+1+(J-1-i)=J by omega]
  have pp := (Finset.mem_Ico.mp (Finset.mem_filter.mp mem).1).2
  rw [show 2*2^i=2^(i+1) by rw [pow_succ,Nat.mul_comm]] at pp
  refine (Nat.pow_le_pow_left pp.le _).trans ?_
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = (b*H)*(2^(i+1)*2^(J-1-i))+2^(i+1) := by ring
    _ ≤ (b*H)*2^J+2^J := by rw [group]; exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hi2) _
    _ = _ := by ring

private theorem level_sum {q : ℝ} (hpos : 0≤q) (hhalf : q≤1/2) (J : ℕ) :
    ∑ i∈range J, q^(2^(J-1-i)) ≤ 2*q := by
  rw [Finset.sum_range_reflect (f:=fun i => q^(2^i))]
  have geom (n : ℕ) : ∑ j∈range n, (1/2:ℝ)^j + 2*(1/2:ℝ)^n = 2 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; linarith
  calc
    _ ≤ ∑ j∈range J, q*(1/2:ℝ)^j := Finset.sum_le_sum (fun j _ => calc
      q^(2^j) ≤ q^(j+1) := pow_le_pow_of_le_one hpos (by linarith) j.lt_two_pow_self
      _ ≤ q*(1/2:ℝ)^j := by
        rw [pow_succ,mul_comm (q^j) q]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hhalf j) hpos)
    _ = q*∑ j∈range J, (1/2:ℝ)^j := (Finset.mul_sum ..).symm
    _ ≤ q*2 := by
      apply mul_le_mul_of_nonneg_left _ hpos
      have e := geom J
      have tail : (0:ℝ)≤(1/2:ℝ)^J := by positivity
      linarith
    _ = _ := mul_comm ..

/-- A uniform upper bound on the number of tested upper digits at the cutoff scale. -/
def digitDepth (L R : ℕ) := 128*(L+1)*(R+1)

/-- A logarithmic digit depth, since four digit tests reduce the
relative excluded mass by more than one half. -/
def logDigitDepth (L G : ℕ) := 4*(Nat.log 2 (32*(L+1)*(G+1))+1)

theorem logDigitDepth_decay (L G : ℕ) :
    (4/5:ℝ)^(logDigitDepth L G)<1/(32*((L:ℝ)+1)*((G:ℝ)+1)) := by
  let K := 32*(L+1)*(G+1)
  let i := Nat.log 2 K+1
  have rise : K<2^i := Nat.lt_pow_succ_log_self (by decide) K
  have realRise : (K:ℝ)<(2:ℝ)^i := by
    have h : (K:ℝ)<((2^i:ℕ):ℝ) := Nat.cast_lt.mpr rise
    rwa [Nat.cast_pow,Nat.cast_ofNat] at h
  have kp : 0<K := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have positive : (0:ℝ)<K := Nat.cast_pos.mpr kp
  have inv := one_div_lt_one_div_of_lt positive realRise
  calc
    (4/5:ℝ)^(logDigitDepth L G) = ((4/5:ℝ)^4)^i := by
      change (4/5:ℝ)^(4*i)=_
      rw [pow_mul]
    _ ≤ (1/2:ℝ)^i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ < 1/(32*((L:ℝ)+1)*((G:ℝ)+1)) := by
      have eq : (1/2:ℝ)^i = 1/(2:ℝ)^i := by simp only [one_div,inv_pow]
      have castK : (K:ℝ)=32*((L:ℝ)+1)*((G:ℝ)+1) := by
        simp only [K,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      rw [eq,←castK]
      exact inv

/-- Numerical prime budget, uniform in both coefficients of an affine
parameter and in the polynomial's leading factor. -/
theorem parameter_cutoff_budget_with_mass (R L J N H b : ℕ) (W : ℕ→ℕ) (rho : ℝ)
    (hrho : 0≤rho)
    (relative : ∀ p h : ℕ, 3≤p → p^(b*h+1)≤N →
      (((N/p^(b*h+1)+1)*R*(W p)^h:ℕ):ℝ) ≤ 2*(N:ℝ)*R*(1/(p:ℝ))*rho^h)
    (size : (2^(2^J))^(b*H+1)≤N)
    (decay : rho^H<1/(32*((L:ℝ)+1)*((R:ℝ)+1))) :
    ∃ S : Finset ℕ, ∃ depth : ℕ→ℕ,
      (∀ p∈S, p.Prime ∧ p≠2 ∧ L<p) ∧
      (∀ p : ℕ, p.Prime → p≠2 → L<p → p<2^(2^J) → p∈S) ∧
      2*(L*∑ p∈S, (N/p^(b*depth p+1)+1)*R*(W p)^(depth p))<N := by
  classical
  let K : ℝ := 32*((L:ℝ)+1)*((R:ℝ)+1)
  have Kpos : 0<K := by dsimp [K]; positivity
  have small : rho^H<1/K := decay
  let q := rho^H
  have qpos : 0≤q := pow_nonneg hrho _
  have half : q≤1/2 := by
    refine small.le.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    dsimp only [K]
    have hl : (0:ℝ)≤L := Nat.cast_nonneg _
    have hr0 : (0:ℝ)≤R := Nat.cast_nonneg _
    nlinarith [mul_nonneg hl hr0]
  let B := 2^(2^J)
  let F (i : ℕ) := (primeBand (2^i)).filter (fun p => p≠2 ∧ L<p)
  let S := (range J).biUnion F
  let depth (p : ℕ) := H*2^(J-1-Nat.log 2 (Nat.log 2 p))
  let cost (p : ℕ) := (N/p^(b*depth p+1)+1)*R*(W p)^(depth p)
  have fitN : 2^((b*H+1)*2^J)≤N := by
    rw [Nat.mul_comm, pow_mul]; exact size
  have npos : 0<N := (by positivity : 0<2^((b*H+1)*2^J)).trans_le fitN
  have primes (p : ℕ) (hp : p∈S) : p.Prime ∧ p≠2 ∧ L<p := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨inside,cond⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_filter.mp inside).2,cond⟩
  have band_cost (i : ℕ) (hi : i∈range J) :
      ∑ p∈F i, (cost p:ℝ) ≤ (8*(N:ℝ)*R)*q^(2^(J-1-i)) := by
    have member (p : ℕ) (hp : p∈F i) : p∈primeBand (2^i) := (Finset.mem_filter.mp hp).1
    have cap (p : ℕ) (hp : p∈F i) :
        (cost p:ℝ) ≤ (2*(N:ℝ)*R*q^(2^(J-1-i)))*(1/p) := by
      have bmem := member p hp
      have prim := (Finset.mem_filter.mp bmem).2
      have odd := (Finset.mem_filter.mp hp).2.1
      have hlo := prim.two_le
      have level : depth p=H*2^(J-1-i) := by dsimp only [depth]; rw [level_in_band bmem]
      have fit : p^(b*depth p+1)≤N := by
        rw [level]; exact (periods_fit b H J i p (Finset.mem_range.mp hi) bmem).trans fitN
      have value := relative p (depth p) (by omega : 3≤p) fit
      calc
        _ ≤ 2*(N:ℝ)*R*(1/(p:ℝ))*rho^(depth p) := value
        _ = _ := by dsimp only [q]; rw [level,pow_mul]; ring
    calc
      _ ≤ ∑ p∈F i, (2*(N:ℝ)*R*q^(2^(J-1-i)))*(1/p) := Finset.sum_le_sum cap
      _ = (2*(N:ℝ)*R*q^(2^(J-1-i)))*(∑ p∈F i,(1:ℝ)/p) := (Finset.mul_sum ..).symm
      _ ≤ (2*(N:ℝ)*R*q^(2^(J-1-i)))*4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)).trans
          (primeBand_reciprocals (a:=2^i) (by positivity))
      _ = _ := by ring
  have total : ∑ p∈S, (cost p:ℝ) ≤ 16*N*R*q := calc
    _ ≤ ∑ i∈range J, ∑ p∈F i, (cost p:ℝ) := cover_sum_le _ _ _ (fun _ => by positivity)
    _ ≤ ∑ i∈range J, (8*(N:ℝ)*R)*q^(2^(J-1-i)) := Finset.sum_le_sum band_cost
    _ = (8*(N:ℝ)*R)*(∑ i∈range J, q^(2^(J-1-i))) := (Finset.mul_sum ..).symm
    _ ≤ (8*(N:ℝ)*R)*(2*q) := mul_le_mul_of_nonneg_left (level_sum qpos half J) (by positivity)
    _ = _ := by ring
  have margin : 2*(L*(∑ p∈S, cost p))<N := by
    have smallK : q*K<1 := (lt_div_iff₀ Kpos).mp small
    have kn : (32:ℝ)*L*R≤K := by
      dsimp only [K]
      have hl : (0:ℝ)≤L := Nat.cast_nonneg _
      have hr0 : (0:ℝ)≤R := Nat.cast_nonneg _
      nlinarith [mul_nonneg hl hr0]
    have rate : (32:ℝ)*L*R*q<1 := (mul_le_mul_of_nonneg_right kn qpos).trans_lt (by linarith)
    have stricter := mul_lt_mul_of_pos_left rate (show (0:ℝ)<N by exact_mod_cast npos)
    have mult := mul_le_mul_of_nonneg_left total (Nat.cast_nonneg L)
    exact_mod_cast (show 2*((L:ℝ)*(∑ p∈S, (cost p:ℝ)))<N by nlinarith only [stricter,mult])
  refine ⟨S,depth,primes,?_,margin⟩
  intro p hp hodd hLp hcut
  have level := Nat.log_lt_of_lt_pow hp.ne_zero hcut
  have hlog : 0<Nat.log 2 p := Nat.le_log_of_pow_le (by decide : 1<2) (by simpa using hp.two_le : 2^1≤p)
  have idx : Nat.log 2 (Nat.log 2 p)<J := Nat.log_lt_of_lt_pow hlog.ne' level
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr idx,
    Finset.mem_filter.mpr ⟨in_band_at_level hp,hodd,hLp⟩⟩

theorem parameter_cutoff_budget_at_depth (R L J N H : ℕ)
    (size : (2^(2^J))^(2*H+1)≤N)
    (decay : (4/5:ℝ)^H<1/(32*((L:ℝ)+1)*((R:ℝ)+1))) :
    ∃ S : Finset ℕ, ∃ depth : ℕ→ℕ,
      (∀ p∈S, p.Prime ∧ p≠2 ∧ L<p) ∧
      (∀ p : ℕ, p.Prime → p≠2 → L<p → p<2^(2^J) → p∈S) ∧
      2*(L*∑ p∈S, (N/p^(2*depth p+1)+1)*R*(digitWeight p)^(depth p))<N := by
  exact parameter_cutoff_budget_with_mass R L J N H 2 digitWeight (4/5)
    (by norm_num) (fun _ _ hp hn => relative_parameter_cost hp hn) size decay

theorem digitDepth_decay (L R : ℕ) :
    (4/5:ℝ)^(digitDepth L R)<1/(32*((L:ℝ)+1)*((R:ℝ)+1)) := by
  let K : ℝ := 32*((L:ℝ)+1)*((R:ℝ)+1)
  have Kpos : 0<K := by dsimp [K]; positivity
  let H := digitDepth L R
  have bern := one_add_mul_le_pow (a:=(1/4:ℝ)) (by norm_num) H
  have hH : (H:ℝ)=4*K := by dsimp only [H,digitDepth,K]; push_cast; ring
  have bigger : K<(5/4:ℝ)^H := by
    rw [show 1+(1/4:ℝ)=5/4 by norm_num,hH] at bern
    linarith
  have reciprocal := one_div_lt_one_div_of_lt Kpos bigger
  simpa only [H,K,one_div,←inv_pow,show (5/4:ℝ)⁻¹=4/5 by norm_num] using reciprocal

/-- Numerical prime budget using the original linear digit depth. -/
theorem parameter_cutoff_budget (R L J N : ℕ)
    (size : (2^(2^J))^(2*digitDepth L R+1)≤N) :
    ∃ S : Finset ℕ, ∃ depth : ℕ→ℕ,
      (∀ p∈S, p.Prime ∧ p≠2 ∧ L<p) ∧
      (∀ p : ℕ, p.Prime → p≠2 → L<p → p<2^(2^J) → p∈S) ∧
      2*(L*∑ p∈S, (N/p^(2*depth p+1)+1)*R*(digitWeight p)^(depth p))<N := by
  exact parameter_cutoff_budget_at_depth R L J N _ size (digitDepth_decay L R)

/-- For any sufficiently long interval, fewer than half its parameter budget
is used by the small-prime carry sieve. A second exceptional set of at most
half the interval may be avoided simultaneously. -/
theorem parameter_power_cutoff_avoiding (D R L J A N : ℕ) (Z : Finset ℕ) (hr : 0<R)
    (size : (2^(2^J))^(2*digitDepth L R+1)≤N) (exception : 2*Z.card≤N)
    (positive : ∀ t∈Ico A (A+N), L<D*t^R) :
    ∃ t∈Ico A (A+N), t∉Z ∧ ∀ s : ℕ, 0<s → s≤L →
      ∀ p : ℕ, p.Prime → p≠2 → L<p → p<2^(2^J) →
        (D*t^R-s).factorization p ≤ (D*t^R-s).centralBinom.factorization p := by
  obtain ⟨S,depth,primes,contains,margin⟩ := parameter_cutoff_budget R L J N size
  obtain ⟨t,ht,out,good⟩ := finite_parameter_window_avoiding D R L A N S depth Z hr positive
    primes (by omega)
  exact ⟨t,ht,out,fun s hs hsL p hp odd big small => good s hs hsL p (contains p hp odd big small)⟩

/-- For any fixed degree and length, primes up to a fixed *power* of the
parameter range can simultaneously be made to supply the required carries.
The interval start is arbitrary subject to positivity of the sites. -/
theorem parameter_power_cutoff (D R L J A : ℕ) (hr : 0<R) :
    let B:=2^(2^J); let N:=B^(2*digitDepth L R+1)
      (∀ t∈Ico A (A+N), L<D*t^R) →
      ∃ t∈Ico A (A+N), ∀ s : ℕ, 0<s → s≤L →
        ∀ p : ℕ, p.Prime → p≠2 → L<p → p<B →
          (D*t^R-s).factorization p ≤ (D*t^R-s).centralBinom.factorization p := by
  dsimp only
  intro positive
  obtain ⟨t,ht,_,good⟩ := parameter_power_cutoff_avoiding D R L J A _ ∅ hr le_rfl
    (by simp) positive
  exact ⟨t,ht,good⟩

end Erdos396.LocalCarries
