module

public import InteriorObstruction

@[expose] public section
namespace Erdos470PrimePairs

private theorem prime_shift_even {s u : ℕ} (hs : Odd s) (hp : (s+u).Prime) (hn : 2 < s+u) :
    ∃ a, u=2*a := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨y-x,by omega⟩

/-- After extracting parity, the possible positive residuals s²−uv are exactly
4r+1 where r is the remainder of F upon division by a and 2r<a. -/
theorem pairAt_iff_half_remainder {s F : ℕ} (hs : Odd s) (hs2 : 2 ≤ s) (hF : s^2=4*F+1) :
    PairAt s ↔ ∃ a, 0 < a ∧ 2*a < s ∧ (s+2*a).Prime ∧
      (s+2*(F/a)).Prime ∧ 2*(F%a) < a := by
  constructor
  · rintro ⟨u,v,hu,huv,hp,hq,hlo,hhi⟩
    obtain ⟨a,rfl⟩ := prime_shift_even hs hp (by omega)
    obtain ⟨b,rfl⟩ := prime_shift_even hs hq (by omega)
    have hus : 2*a < s := by
      by_contra! hsu
      have h := Nat.mul_le_mul hsu (hsu.trans huv.le)
      nlinarith
    have he : F/a=b := by apply Nat.div_eq_of_lt_le <;> nlinarith
    have hrem := Nat.div_add_mod F a
    rw [he] at hrem
    exact ⟨a,by omega,hus,hp,he.symm ▸ hq,by nlinarith⟩
  · rintro ⟨a,ha,has,hp,hq,hrem⟩
    let b := F/a
    have hdiv : a*b + F%a = F := Nat.div_add_mod _ _
    have hle : a*b ≤ F := by omega
    have hlo : (2*a)*(2*b)<s^2 := by nlinarith only [hle,hF]
    have hhi : s^2<(2*a)*(2*b+1) := by nlinarith
    have huv : 2*a < 2*b := by
      by_contra! h
      have hm := Nat.mul_le_mul has.le (show 2*b+1 ≤ s by omega)
      nlinarith
    exact ⟨2*a,2*b,by omega,huv,hp,hq,hlo,hhi⟩

private theorem registered_parity_identity {t : ℕ} (ht : 0 < t) :
    Odd (2*t^2-1) ∧ (2*t^2-1)^2 = 4*(t^2*(t^2-1))+1 := by
  have hpow := pow_pos ht 2
  have h1 := Nat.sub_add_cancel (show 1 ≤ t^2 by omega)
  have h2 := Nat.sub_add_cancel (show 1 ≤ 2*t^2 by omega)
  exact ⟨Nat.odd_iff.mpr (by omega),by nlinarith⟩

/-- In the registered family the integer controlling the residual is explicit. -/
theorem registered_half_remainder {t : ℕ} (ht : 1 < t) :
    PairAt (2*t^2-1) ↔ ∃ a, 0 < a ∧ 2*a < 2*t^2-1 ∧ (2*t^2-1+2*a).Prime ∧
      (2*t^2-1+2*((t^2*(t^2-1))/a)).Prime ∧ 2*((t^2*(t^2-1))%a) < a := by
  obtain ⟨ho,hF⟩ := registered_parity_identity (by omega : 0 < t)
  apply pairAt_iff_half_remainder ho _ hF
  have h := Nat.pow_le_pow_left (show 2 ≤ t by omega) 2
  omega

/-- A factorization of the residual-one case gives exact candidates outside the
symmetric band. Their sum is 4s+2 and hence their band index is two. -/
theorem of_band_two_quadratics {t : ℕ} (ht : 1 < t)
    (hp : (4*t^2-2*t-1).Prime) (hq : (4*t^2+2*t-1).Prime) : PairAt (2*t^2-1) := by
  let s := 2*t^2-1
  let u := 2*t*(t-1)
  let v := 2*t*(t+1)
  have h1 := Nat.sub_add_cancel (show 1 ≤ t by omega)
  have hh := Nat.mul_le_mul_left t (show 2 ≤ t by omega)
  have h2 := Nat.sub_add_cancel (show 1 ≤ 2*t^2 by nlinarith)
  have h3 := Nat.sub_add_cancel (show 2*t ≤ 4*t^2 by nlinarith)
  have h4 := Nat.sub_add_cancel (show 1 ≤ 4*t^2-2*t by nlinarith)
  have h5 := Nat.sub_add_cancel (show 1 ≤ 4*t^2+2*t by nlinarith)
  have hsq1 := Nat.sub_add_cancel (show 1 ≤ t^2 by nlinarith)
  have hlin := congrArg (fun x : ℕ => x*t) h1
  have htprod : (t-1)*(t+1)=t^2-1 := by nlinarith only [h1,hsq1,hlin]
  have hprod : u*v=4*(t^2*((t-1)*(t+1))) := by dsimp [u,v]; ring
  have hunit : u*v+1=s^2 := by
    rw [hprod,htprod]; exact (registered_parity_identity (by omega : 0 < t)).2.symm
  have huf : u+2*t=2*t^2 := by dsimp [u]; nlinarith only [hlin]
  have hvf : v=2*t^2+2*t := by dsimp [v]; ring
  change s+1=2*t^2 at h2
  have hu : 1 < u := by dsimp [u]; nlinarith [Nat.mul_le_mul_left (2*t) (show 1 ≤ t-1 by omega)]
  change PairAt s
  refine ⟨u,v,by omega,by omega,?_,?_,by omega,by nlinarith only [hunit,hu]⟩
  · convert hp using 1; omega
  · convert hq using 1; omega

/-- If the lower prime has gap d from 2s then d+2 cannot be a square, irrespective
of the upper shift or band. In that case the lower candidate factors as a
difference of squares. -/
theorem square_gap_forbidden {t u v m : ℕ} (ht : 1 < t) (hw : WitnessAt (2*t^2-1) u v) :
    (2*t^2-1-u)+2 ≠ m^2 := by
  obtain ⟨hu, huv, hp, _, hlo, _⟩ := hw
  let s := 2*t^2-1
  have hs : s+1 = 2*t^2 := Nat.sub_add_cancel (by nlinarith)
  have hus : u < s := by
    by_contra! hsu
    have hm := Nat.mul_le_mul hsu (hsu.trans huv.le)
    change u*v < s^2 at hlo; nlinarith
  change (s-u)+2 ≠ m^2
  intro hsq
  have hsu := Nat.sub_add_cancel hus.le
  have hm2 : m+2 ≤ 2*t := by
    by_contra! h
    have h1 := Nat.sub_add_cancel (show 1 ≤ 2*t by omega)
    have hpow := Nat.pow_le_pow_left (show 2*t-1 ≤ m by omega) 2
    have hm := Nat.mul_le_mul_left t (show 2 ≤ t by omega)
    nlinarith
  have hdiff := Nat.sub_add_cancel (show m ≤ 2*t by omega)
  have hf : s+u=(2*t-m)*(2*t+m) := by nlinarith
  change (s+u).Prime at hp
  have hd : 2*t-m ∣ s+u := ⟨2*t+m,hf⟩
  have hlt := Nat.mul_lt_mul_of_pos_left (show 1 < 2*t+m by omega) (show 0 < 2*t-m by omega)
  rcases (Nat.dvd_prime hp).mp hd with hone | heq <;> omega

end Erdos470PrimePairs
