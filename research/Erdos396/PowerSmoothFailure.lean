module

public import ShortProducts
public import Mathlib.NumberTheory.Bertrand

public section

namespace Erdos396.LocalCarries

open Finset

/-- A product of u+1 nearby shifts starting at p defeats the p carry test.
Every full prime-power divisor is small when p dominates the fixed shifts.
Choosing the difference divisible by all primes up to B also makes the
product B-rough. -/
theorem smooth_bad_progression {p B A u : ℕ} (hp : p.Prime) (hA : 0<A)
    (prim : ∀ q : ℕ, q.Prime → q≤B → q∣A) (hpB : B<p)
    (width : 1+u*A≤p) (light : 2*(1+u*A)^(u+1)<p)
    (volume : (2*(1+u*A)^(u+1))^u≤p) :
    let m := ∏ i∈Finset.range (u+1), (p+i*A)
    p^(u+1)≤m ∧ m≤(2*p)^(u+1) ∧ ¬m∣m.centralBinom ∧
      ∀ q : ℕ, q.Prime → q∣m → B<q ∧ (q^(m.factorization q))^u≤m := by
  let S := Finset.range (u+1)
  let g (i : ℕ) := p+i*A
  let m := ∏ i∈S, g i
  let W := 1+u*A
  let E := 2*W^(u+1)
  have ineq (i : ℕ) (hi : i∈S) : p≤g i ∧ g i≤p+W := by
    have bound := Nat.mul_le_mul_right A (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    dsimp only [g,W]; omega
  have lower : p^(u+1)≤m := by
    simpa [S,m] using (Finset.prod_le_prod' (s:=S) (f:=fun _ => p) (g:=g)
      (fun i hi => (ineq i hi).1))
  have upper : m≤(2*p)^(u+1) := by
    have every i (hi : i∈S) : g i≤2*p := by
      have := (ineq i hi).2
      change W≤p at width
      omega
    simpa [S,m] using (Finset.prod_le_prod' (s:=S) (f:=g) (g:=fun _ => 2*p) every)
  have zero : 0∈S := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  have inside : p∣m := by simpa only [g,Nat.zero_mul,Nat.add_zero] using
    (Finset.dvd_prod_of_mem g zero)
  have no := short_progression_no_carry hp light
  refine ⟨lower,upper,fun h => no (inside.trans h),?_⟩
  intro q hq divides
  have outside : B<q := by
    by_contra! hb
    obtain ⟨i,hi,hqi⟩ := (hq.prime.dvd_finsetProd_iff _).mp divides
    change q∣p+i*A at hqi
    have tail := (prim q hq hb).trans (dvd_mul_left A i)
    have qp : q∣p := (Nat.dvd_add_iff_left tail).mpr hqi
    have same := (Nat.prime_dvd_prime_iff_eq hq hp).mp qp
    omega
  refine ⟨outside,?_⟩
  have interval := short_product_primary (S:=S) ⟨0,zero⟩ g (N:=p) (W:=W)
    (by dsimp only [W]; omega) (fun i hi => hp.pos.trans_le (ineq i hi).1) ineq
    (fun i _ j _ eq => Nat.eq_of_mul_eq_mul_right hA (Nat.add_left_cancel eq)) q
  change q^(m.factorization q)≤(p+W)*W^S.card at interval
  have cap : q^(m.factorization q)≤E*p := calc
    _ ≤ (p+W)*W^S.card := interval
    _ ≤ (2*p)*W^S.card := Nat.mul_le_mul_right _ (by change W≤p at width; omega)
    _ = E*p := by dsimp only [S,E]; rw [Finset.card_range]; ring
  calc
    (q^(m.factorization q))^u ≤ (E*p)^u := Nat.pow_le_pow_left cap u
    _ = E^u*p^u := mul_pow ..
    _ ≤ p*p^u := Nat.mul_le_mul_right _ volume
    _ = p^(u+1) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ m := lower

/-- Arbitrarily far out, a site can have all prime divisors above a constant
multiple of its logarithm, and all full primary parts u-th-power smooth,
while still failing the central-binomial divisibility test. -/
theorem logarithmic_power_smooth_failures (u : ℕ) :
    ∃ C B₀ : ℕ, 0<C ∧ ∀ B≥B₀, ∃ m : ℕ, 2^B≤m ∧ m≤2^(C*B) ∧ ¬m∣m.centralBinom ∧
      ∀ q : ℕ, q.Prime → q∣m → B<q ∧ (q^(m.factorization q))^u≤m := by
  let k := u+1
  let C := (3+3*k^2)*k
  refine ⟨C,2*k,by dsimp [C,k]; positivity,?_⟩
  intro B hB
  have hk : 0<k := Nat.succ_pos _
  have hbpos : 0<B := by omega
  let A := primorial B
  let W := 1+u*A
  let G := 2*W
  let E := 2*W^k
  let J := 2^B*G^(k^2)
  have hA : 0<A := primorial_pos _
  have hW : 0<W := by dsimp only [W]; omega
  have hG : 0<G := by dsimp only [G]; omega
  have hJ : 0<J := Nat.mul_pos (pow_pos (by decide) _) (pow_pos hG _)
  obtain ⟨p,hp,hJp,pupper⟩ := Nat.exists_prime_lt_and_le_two_mul J hJ.ne'
  have powle : 2^B≤J := Nat.le_mul_of_pos_right _ (pow_pos hG _)
  have corele : G^(k^2)≤J := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  have hpow2 : (2:ℕ)≤2^k := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hk
  have eSmall : E≤G^k := by
    dsimp only [E,G]; rw [mul_pow]
    exact Nat.mul_le_mul_right _ hpow2
  have same : k≤k^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hk
  have wsmall : W≤p := calc
    W ≤ G := by dsimp only [G]; omega
    _ ≤ G^(k^2) := by simpa only [pow_one] using Nat.pow_le_pow_right hG (pow_pos hk 2)
    _ ≤ J := corele
    _ ≤ p := hJp.le
  have eLight : E<p := (eSmall.trans ((Nat.pow_le_pow_right hG same).trans corele)).trans_lt hJp
  have vol : E^u≤p := calc
    E^u ≤ (G^k)^u := Nat.pow_le_pow_left eSmall _
    _ = G^(k*u) := (pow_mul ..).symm
    _ ≤ G^(k^2) := Nat.pow_le_pow_right hG (by dsimp only [k]; rw [pow_two]; nlinarith)
    _ ≤ J := corele
    _ ≤ p := hJp.le
  obtain ⟨mlow,mupper,fail,band⟩ := smooth_bad_progression hp hA
    (fun q hq le => hq.dvd_primorial_iff.mpr le)
    ((B.lt_two_pow_self.trans_le powle).trans hJp) wsmall eLight vol
  let m := ∏ i∈Finset.range (u+1), (p+i*A)
  have pg : p≤p^k := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hk
  refine ⟨m,(powle.trans hJp.le).trans (pg.trans mlow),?_,fail,band⟩
  have Wbound : W≤k*A := by
    dsimp only [W,k]; rw [Nat.add_mul,Nat.one_mul]; omega
  have Gbound : G≤2^(3*B) := calc
    G ≤ 2*(k*A) := Nat.mul_le_mul_left 2 Wbound
    _ = (2*k)*A := (Nat.mul_assoc ..).symm
    _ ≤ 2^B * 4^B := Nat.mul_le_mul (hB.trans B.lt_two_pow_self.le) (primorial_le_four_pow _)
    _ = 2^(3*B) := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add]; congr 1; omega
  have jbound : J≤2^((1+3*k^2)*B) := calc
    J ≤ 2^B*(2^(3*B))^(k^2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Gbound _)
    _ = _ := by rw [←pow_mul,←pow_add]; congr 1; ring
  have four : 4≤2^(2*B) := by
    change 2^2≤_
    apply Nat.pow_le_pow_right (by decide)
    omega
  have ppbound : 2*p≤2^((3+3*k^2)*B) := calc
    2*p ≤ 2*(2*J) := Nat.mul_le_mul_left _ pupper
    _ = 4*J := by ring
    _ ≤ 2^(2*B)*2^((1+3*k^2)*B) := Nat.mul_le_mul four jbound
    _ = _ := by rw [←pow_add]; congr 1; ring
  have final : (2^((3+3*k^2)*B))^k=2^(C*B) := by
    rw [←pow_mul]; dsimp only [C]; congr 1; ring
  exact mupper.trans ((Nat.pow_le_pow_left ppbound k).trans final.le)

end Erdos396.LocalCarries
