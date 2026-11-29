module

public import LocalCarries

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- Base-p digit in position j, with the least significant position numbered zero. -/
def digit (p j n : ℕ) := n / p^j % p

/-- Positions at which the digit forces an outgoing carry under doubling
irrespective of the preceding digit. -/
def largePositions (p h n : ℕ) : Finset ℕ :=
  (range h).filter (fun j => p≤2*digit p j n)

private theorem digit_shift (p b j n : ℕ) :
    digit p j (n/p^b)=digit p (b+j) n := by
  simp only [digit,Nat.div_div_eq_div_mul,pow_add]

theorem forced_digit_carry {p k n : ℕ} (hp : 0<p)
    (hd : p≤2*digit p k n) : p^(k+1)≤n%p^(k+1)+n%p^(k+1) := by
  let a := p^k
  have ha : 0<a := pow_pos hp _
  have split : n%p^(k+1) = n%a + a*(n/a%p) := by
    rw [pow_succ,Nat.mod_mul]
  have bound := Nat.mul_le_mul_left a hd
  change a*p≤a*(2*(n/a%p)) at bound
  rw [Nat.mul_left_comm a 2] at bound
  rw [split,pow_succ]
  change a*p≤_
  omega

/-- All forced upper digits give distinct levels in Kummer's sum. -/
theorem block_carries {p : ℕ} (hp : p.Prime) (n b h : ℕ) :
    (largePositions p h (n/p^b)).card≤n.centralBinom.factorization p := by
  let e := max (b+h+1) (Nat.log p (n+n)+1)
  have hh : Nat.log p (n+n)<e := by dsimp [e]; omega
  rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp hh]
  apply Finset.card_le_card_of_injOn (fun j => b+j+1)
  · intro j hj
    obtain ⟨ij,dig⟩ := Finset.mem_filter.mp hj
    have lt := Finset.mem_range.mp ij
    have level : b+j+1∈Ico 1 e := Finset.mem_Ico.mpr ⟨by omega,by dsimp [e]; omega⟩
    exact Finset.mem_filter.mpr ⟨level,forced_digit_carry hp.pos ((digit_shift p b j n) ▸ dig)⟩
  · intro j _ k _ eq
    change b+j+1=b+k+1 at eq
    omega

theorem digit_eq_of_mod {p n m h j : ℕ} (hj : j<h) (same : n≡m [MOD p^h]) :
    digit p j n=digit p j m := by
  have smaller := same.of_dvd (pow_dvd_pow p (Nat.succ_le_of_lt hj))
  have eqm : n%(p^j*p)=m%(p^j*p) := by simpa only [pow_succ,Nat.ModEq] using smaller
  have eqd := congrArg (· / p^j) eqm
  simpa only [digit,Nat.mod_mul_right_div_self] using eqd

theorem positions_eq_of_mod {p n m h : ℕ} (same : n≡m [MOD p^h]) :
    largePositions p h n=largePositions p h m := by
  ext j
  simp only [largePositions,Finset.mem_filter,Finset.mem_range]
  exact and_congr_right fun hj => by rw [digit_eq_of_mod hj same]

/-- A finite p-adic certificate that includes every genuine valuation
failure. The lower h+1 digits record the valuation test, the next h digits
supply an independent count of forced carries. -/
def digitReject (p h n : ℕ) : Prop :=
  p^((largePositions p h (n/p^(h+1))).card+1)∣n

instance (p h n : ℕ) : Decidable (digitReject p h n) :=
  inferInstanceAs (Decidable (p^((largePositions p h (n/p^(h+1))).card+1)∣n))

theorem reject_of_failure {p n : ℕ} (hp : p.Prime) (hn : 0<n) (h : ℕ)
    (failure : n.centralBinom.factorization p<n.factorization p) : digitReject p h n := by
  have lows := block_carries hp n (h+1) h
  exact (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)

theorem digitReject_of_mod {p h n m : ℕ} (same : n≡m [MOD p^(2*h+1)]) :
    digitReject p h n ↔ digitReject p h m := by
  have upper : n/p^(h+1)≡m/p^(h+1) [MOD p^h] := by
    have eqm : n%(p^(h+1)*p^h)=m%(p^(h+1)*p^h) := by
      rw [←pow_add,show h+1+h=2*h+1 by omega]; exact same
    have eqd := congrArg (· / p^(h+1)) eqm
    simpa only [Nat.mod_mul_right_div_self,Nat.ModEq] using eqd
  unfold digitReject
  rw [positions_eq_of_mod upper]
  apply same.dvd_iff
  have bound : (largePositions p h (m/p^(h+1))).card≤h := by
    simpa only [largePositions,Finset.card_range] using Finset.card_le_card (Finset.filter_subset
      (fun j => p≤2*digit p j (m/p^(h+1))) (range h))
  exact pow_dvd_pow p (by omega)

end Erdos396.LocalCarries
