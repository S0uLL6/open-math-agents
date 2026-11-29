module

public import PowerCutoff
public import OrderWindows
public import SimpleObstructions
public import Mathlib.NumberTheory.Primorial

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- The full cyclotomic window and the finite digit sieve can be imposed
using the very same parameter. Local carries now cover primes up to a
fixed power of the endpoint. The reduced cofactors retain their separate
logarithmic lower and u-th-power upper bounds. -/
theorem bounded_interior_windows (L u T Q : ℕ) (hQ : 0<Q) :
    ∃ C : ℕ, 0<C ∧ ∀ A : ℕ, ∃ X b : ℕ, A<X ∧ L<X ∧ L≤b ∧ X<2^(C*b) ∧ Q∣X ∧
      ∀ s : ℕ, 0<s → s≤L → ∃ z : ℕ,
        X-s=s*z ∧
        (∀ p : ℕ, p.Prime → p≤L → (X-s).factorization p + T ≤ (X-s).centralBinom.factorization p) ∧
        (∀ p : ℕ, p.Prime → p^C≤X →
          (X-s).factorization p ≤ (X-s).centralBinom.factorization p) ∧
        (∀ p : ℕ, p.Prime → p∣z → b<p ∧ (p^(z.factorization p))^u≤z) := by
  obtain ⟨D,R,hD,hR,localData,pattern⟩ := fixed_site_exponents L u (L+2) T (Q*L.factorial)
    (Nat.mul_pos hQ (Nat.factorial_pos _))
  have base : Q*L.factorial∣D := by simpa using (localData 1 (by decide)).2.2.1
  let H := digitDepth L R
  let E := 2*H+4
  let C := 2+E*R
  have cpos : 0<C := by dsimp only [C]; omega
  refine ⟨C,cpos,?_⟩
  intro A
  let J := A+L+D+2
  let b := 2^J
  let B := 2^b
  let K := primorial b
  let N := B^(2*H+1)
  have Jb : J<b := J.lt_two_pow_self
  have bB : b<B := b.lt_two_pow_self
  have hDB : D≤B := by dsimp only [J] at Jb; omega
  have hLb : L≤b := by dsimp only [J] at Jb; omega
  have hAB : A<B := by dsimp only [J] at Jb; omega
  have hB : 1<B := by dsimp only [J] at Jb; omega
  have bpos : 0<B := by omega
  have kpos : 0<K := primorial_pos _
  have npos : 0<N := pow_pos bpos _
  have form (t : ℕ) : (D*K^R)*t^R=D*(K*t)^R :=
    (Nat.mul_assoc ..).trans (congrArg (D*·) (mul_pow K t R).symm)
  have positive (t : ℕ) (ht : t∈Ico N (N+N)) : L<(D*K^R)*t^R := by
    have lo := (Finset.mem_Ico.mp ht).1
    rw [form]
    exact (localData (K*t) (Nat.mul_pos kpos (npos.trans_le lo))).1
  obtain ⟨t,ht,good⟩ := parameter_power_cutoff (D*K^R) R L J N hR positive
  obtain ⟨nt,tn⟩ := Finset.mem_Ico.mp ht
  change t<N+N at tn
  have tpos := npos.trans_le nt
  have kt := Nat.mul_pos kpos tpos
  let X := D*(K*t)^R
  have eligible := localData (K*t) kt
  change L+1≤X ∧ R∣X ∧ Q*L.factorial∣X ∧ _ at eligible
  have bx : B≤X := calc
    B ≤ N := Nat.le_self_pow (by omega : 2*H+1≠0) B
    _ ≤ t := nt
    _ ≤ K*t := Nat.le_mul_of_pos_left _ kpos
    _ ≤ (K*t)^R := Nat.le_self_pow hR.ne' _
    _ ≤ X := Nat.le_mul_of_pos_left _ hD
  have kbound : K≤B^2 := calc
    _ ≤ 4^b := primorial_le_four_pow _
    _ = _ := by dsimp only [B]; rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,Nat.mul_comm]
  have tbound : t≤B^(2*H+2) := calc
    _ ≤ B*N := by have := Nat.mul_le_mul_right N (by omega : 2≤B); omega
    _ = B^((2*H+1)+1) := (pow_succ' B _).symm
    _ = _ := rfl
  have ktBound : K*t≤B^E := calc
    _ ≤ B^2*B^(2*H+2) := Nat.mul_le_mul kbound tbound
    _ = _ := by rw [←pow_add,show 2+(2*H+2)=E by dsimp only [E]; omega]
  have high : X<B^C := calc
    _ ≤ B*(B^E)^R := Nat.mul_le_mul hDB (Nat.pow_le_pow_left ktBound _)
    _ = B^(1+E*R) := by rw [←pow_mul,pow_add,pow_one]
    _ < _ := Nat.pow_lt_pow_right hB (by dsimp only [C]; omega)
  have far := eligible.1
  refine ⟨X,b,hAB.trans_le bx,by omega,hLb,?_,(dvd_mul_right Q _).trans eligible.2.2.1,?_⟩
  · simpa only [B,←pow_mul,Nat.mul_comm b C] using high
  intro s hs hsL
  obtain ⟨r,hr,hrR,ratio,shape⟩ := pattern s hs hsL
  obtain ⟨y,hy,hshape⟩ := shape (K*t) kt
  have hpow := Nat.one_lt_pow hr.ne' (by omega : 1<y)
  have site : X-s=s*(y^r-1) := by dsimp only [X]; rw [hshape,Nat.mul_sub,Nat.mul_one]
  refine ⟨y^r-1,site,fun p hp cut => eligible.2.2.2 s hs hsL p hp (by omega),?_,?_⟩
  · intro p hp pcut
    by_cases small : p≤L+2
    · exact (Nat.le_add_right ..).trans (eligible.2.2.2 s hs hsL p hp small)
    · have below : p<B := Nat.lt_of_not_ge (fun too =>
        (pcut.trans_lt high).not_ge (Nat.pow_le_pow_left too C))
      have yes := good s hs hsL p hp (by omega) (by omega) below
      rwa [form] at yes
  · intro p hp hit
    have noY : ¬p∣y^r := by
      intro powHit
      have add1 : p∣(y^r-1)+1 := (show y^r-1+1=y^r by omega) ▸ powHit
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right hit).mpr add1)
    have beyond : b<p := by
      by_contra! small
      have hsD := ((Nat.dvd_factorial hs hsL).trans (dvd_mul_left L.factorial Q)).trans base
      obtain ⟨d,sd⟩ := hsD
      have eq : y^r=d*(K*t)^R := Nat.eq_of_mul_eq_mul_left hs
        (by rw [←hshape,sd,Nat.mul_assoc])
      rw [eq] at noY
      exact noY (((hp.dvd_primorial_iff.mpr small).trans (dvd_mul_right K t)).trans
        ((dvd_pow_self (K*t) hR.ne').trans (dvd_mul_left _ d)))
    have hrp : ¬p∣r := by
      intro pd
      have pm : p∣X-s := site ▸ hit.trans (dvd_mul_left (y^r-1) s)
      have px := (pd.trans hrR).trans eligible.2.1
      have add : p∣(X-s)+s := (Nat.sub_add_cancel (by omega : s≤X)).symm ▸ px
      exact (Nat.not_dvd_of_pos_of_lt hs (by omega : s<p)) ((Nat.dvd_add_iff_right pm).mpr add)
    have hb := OMA.PrimorialScreen.primary_bound 1 y r u p (by decide) hp.one_lt hy hr hp
      hrp ratio (by simpa using hit)
    simp only [Nat.one_mul] at hb
    refine ⟨beyond,?_⟩
    rw [←pow_mul,Nat.mul_comm]
    exact Nat.pow_le_of_le_log (by omega : y^r-1≠0) hb

/-- For any single site of the window, the remaining number of missing
prime factors, counted with multiplicity, is uniformly bounded by C−1. -/
theorem few_missing_factors {m X C : ℕ} (hm : 0<m) (mx : m≤X) (hC : 0<C)
    (solved : ∀ p : ℕ, p.Prime → p^C≤X →
      m.factorization p≤m.centralBinom.factorization p) :
    (∑ p∈(defect m).primeFactors, (defect m).factorization p)<C := by
  let d := defect m
  have hd : 0<d := defect_pos hm
  by_cases easy : d=1
  · change (∑ p∈d.primeFactors, d.factorization p)<C
    simpa [easy] using hC
  have prime := Nat.minFac_prime easy
  let q := d.minFac
  have hit : q∣d := Nat.minFac_dvd _
  have miss := (prime.dvd_iff_one_le_factorization hd.ne').mp hit
  have qx : X<q^C := by
    by_contra! under
    have good := solved q prime under
    change 1≤(defect m).factorization q at miss
    rw [defect_factorization hm] at miss
    omega
  have lower : q^(∑ p∈d.primeFactors, d.factorization p)≤d := by
    rw [←Finset.prod_pow_eq_pow_sum]
    apply LE.le.trans _ (Nat.prod_primeFactors_pow_factorization hd.ne').symm.le
    apply Finset.prod_le_prod'
    intro p hp
    exact Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.dvd_of_mem_primeFactors hp)) _
  exact Nat.lt_of_not_ge fun too => ((lower.trans ((Nat.le_of_dvd hm (defect_dvd m)).trans mx)).trans_lt
    qx).not_ge (Nat.pow_le_pow_right prime.pos too)

end Erdos396.LocalCarries
