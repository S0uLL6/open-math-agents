module

public import TangentBlocks
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace Erdos470PrimePairs

/-- A short-interval weighted Goldbach representation gives a witness on the
interior slope k². The parity of the primes recovers the integer block index. -/
theorem of_weighted_goldbach {s F k J : ℕ} (hs : Odd s) (hs2 : 2 ≤ s)
    (hF : s^2=4*F+1) (hk : 2 ≤ k) (hsize : 2*k*(2*k^2*(J+1)^2+J+1) ≤ s)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hweighted : k^2*p+q=(k+1)^2*s)
    (hlo : s+2*(s/(2*k)-J) ≤ p) (hhi : p ≤ s+2*(s/(2*k))) : PairAt s := by
  let A := s/(2*k)
  have hA : 2*k^2*(J+1)^2+J+1 ≤ A := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by simpa only [Nat.mul_comm (2*k)] using hsize)
  change s+2*(A-J) ≤ p at hlo
  change p ≤ s+2*A at hhi
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨x,hx⟩ := hodd
  obtain ⟨y,hy⟩ := hs
  let j := (s+2*A-p)/2
  have hj : j≤J := by dsimp [j]; omega
  have he : p=s+2*(A-j) := by dsimp [j]; omega
  obtain ⟨_,_,_,_,hsum⟩ := tangent_block hF hk hsize j hj
  change k^2*(s+2*(A-j))+_=_ at hsum
  rw [← he] at hsum
  apply pairAt_of_tangent_block ⟨y,hy⟩ hs2 hF hk hsize
  exact ⟨j,hj,he ▸ hp,by convert hq using 1; omega⟩

private theorem quarter_anchor {t : ℕ} (_ht : 1 < t) (ho : Odd t) :
    4*((2*t^2-1)/4)+1=2*t^2-1 ∧ 2*((2*t^2-1)/4)+1=t^2 := by
  obtain ⟨z,hz⟩ := ho.pow (n:=2)
  have h1 := Nat.sub_add_cancel (show 1 ≤ 2*t^2 by nlinarith)
  have hmod : (2*t^2-1)%4=1 := by omega
  have hdiv := Nat.div_add_mod (2*t^2-1) 4
  omega

/-- At every sufficiently large odd registered input there is an explicit block
of consecutive admissible shifts of length at least floor(t/5). The two primality
tests on the entire block are linear in j. -/
theorem registered_slope_four {t J : ℕ} (ht : 5*(J+1) ≤ t) (ho : Odd t) :
    let s := 2*t^2-1
    let F := t^2*(t^2-1)
    let A := s/4
    ∀ j ≤ J, let a := A-j
             0<a ∧ 2*a<s ∧ F/a=2*t^2+4*j ∧ 2*(F%a)<a ∧
             s+2*a=3*t^2-2-2*j ∧ s+2*(F/a)=6*t^2-1+8*j := by
  let s := 2*t^2-1
  let F := t^2*(t^2-1)
  let A := s/4
  have ht' : 1<t := by omega
  have hsub := Nat.sub_add_cancel (show 1 ≤ 2*t^2 by nlinarith)
  change s+1=2*t^2 at hsub
  have ht1 := Nat.sub_add_cancel (show 1 ≤ t^2 by nlinarith)
  have hF : s^2=4*F+1 := by dsimp [F]; nlinarith only [hsub,ht1,congrArg (fun x : ℕ => x*t^2) ht1, congrArg (fun x : ℕ => x^2) hsub]
  have hsq := Nat.pow_le_pow_left ht 2
  have hsize : 2*2*(2*2^2*(J+1)^2+J+1) ≤ s := by nlinarith only [hsub,hsq,Nat.zero_le (J^2),Nat.zero_le J]
  obtain ⟨ha1,ha2⟩ := quarter_anchor ht' ho
  change 4*A+1=s at ha1
  change 2*A+1=t^2 at ha2
  dsimp only
  intro j hj
  obtain ⟨ha,has,hb,hr,_⟩ := tangent_block hF (by decide : 2 ≤ 2) hsize j hj
  change 0 < A-j at ha
  change F/(A-j)=2*(s-2*A)+2^2*j at hb
  have hb' : F/(A-j)=2*t^2+4*j := by omega
  change 0 < A-j ∧ 2*(A-j)<s ∧ F/(A-j)=_ ∧ 2*(F%(A-j))<A-j ∧ s+2*(A-j)=_ ∧ s+2*(F/(A-j))=_
  exact ⟨ha,has,hb',hr,by omega,by omega⟩

/-- A prime of the required residue-weighted Goldbach representation anywhere
in the explicit interval solves the registered input. -/
theorem registered_of_slope_four_primes {t j : ℕ} (ht : 5*(j+1) ≤ t) (ho : Odd t)
    (hp : (3*t^2-2-2*j).Prime) (hq : (6*t^2-1+8*j).Prime) : PairAt (2*t^2-1) := by
  obtain ⟨ha,has,hb,hr,hp',hq'⟩ := registered_slope_four ht ho j le_rfl
  apply (registered_half_remainder (by omega : 1<t)).mpr
  exact ⟨_,ha,has,hp' ▸ hp,hq' ▸ hq,hr⟩

/-- A common prime divisor of k and the center makes every upper candidate
on this tangent line composite once the candidate exceeds that prime. -/
theorem tangent_common_divisor {s k a r : ℕ} (hr : 1<r) (hrk : r∣k) (hrs : r∣s)
    (hlt : r < s+2*(k*(s-k*a))) : ¬(s+2*(k*(s-k*a))).Prime := by
  have hd := Nat.dvd_add hrs (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hrk (s-k*a)) 2)
  intro hq
  rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega

/-- A registered witness can lie outside the guaranteed slope-four window. At
nine it is the symmetric pair 313 and 331, whereas the sole upper entry in
the slope-four window is 485. -/
theorem nine_separates_fourth_window : PairAt (2*9^2-1) ∧
    ∀ j : ℕ, 5*(j+1)≤9 → ¬(6*9^2-1+8*j).Prime := by
  constructor
  · apply of_symmetric_pair (d:=9) <;> norm_num
  · intro j hj
    have hz : j=0 := by omega
    subst j; norm_num

end Erdos470PrimePairs
