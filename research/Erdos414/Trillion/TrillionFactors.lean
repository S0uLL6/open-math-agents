module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Erdos414.OrbitWidth.Trillion

abbrev Factors := List (ℕ × ℕ)

def factorValue : Factors → ℕ
  | [] => 1
  | (p,e)::tail => p^e * factorValue tail

def divisorCount : Factors → ℕ
  | [] => 1
  | (_,e)::tail => (e+1)*divisorCount tail

def independent : Factors → Bool
  | [] => true
  | (p,e)::tail => (Nat.gcd (p^e) (factorValue tail) == 1) && independent tail

inductive Certified : Factors → Prop
  | nil : Certified []
  | cons {p e : ℕ} {tail : Factors} : p.Prime → Certified tail → Certified ((p,e)::tail)

private theorem count_product {f : Factors} (valid : Certified f) (cop : independent f = true) :
    (factorValue f).divisors.card = divisorCount f := by
  induction valid with
  | nil => simp [factorValue, divisorCount]
  | @cons p e tail hp ht ih =>
    obtain ⟨hcop, rest⟩ := (Bool.and_eq_true _ _).mp cop
    have h : (p^e).Coprime (factorValue tail) := eq_of_beq hcop
    simp only [factorValue, divisorCount, h.card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range, ih rest]

theorem certified_count {n c : ℕ} {f : Factors} (valid : Certified f)
    (check : (factorValue f == n && divisorCount f == c && independent f) = true) :
    n.divisors.card = c := by
  obtain ⟨both, cop⟩ := (Bool.and_eq_true _ _).mp check
  obtain ⟨eq, count⟩ := (Bool.and_eq_true _ _).mp both
  simpa only [← eq_of_beq eq, ← eq_of_beq count] using count_product valid cop

private theorem contains_factor {f : Factors} (valid : Certified f) {q : ℕ} (hq : q.Prime)
    (dvd : q ∣ factorValue f) : ∃ e : ℕ, (q,e) ∈ f := by
  induction valid with
  | nil => exact (hq.not_dvd_one dvd).elim
  | @cons p e tail hp ht ih =>
    rcases hq.dvd_mul.mp dvd with hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
      exact ⟨e, by simp [eq]⟩
    · obtain ⟨w, hw⟩ := ih hd
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

-- Binary modular exponentiation, as in the fork's earlier Erdős 1052 certificates.
def residue (base m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, k =>
    if k=0 then 1%m else
      let v := residue base m f (k/2)
      (v*v*(if k%2=0 then 1 else base))%m

private theorem residue_eq (base m f k : ℕ) (h : k<2^f) : residue base m f k=base^k%m := by
  induction f generalizing k with
  | zero =>
    have z : k=0 := by simpa using h
    simp [z,residue]
  | succ f ih =>
    by_cases z : k=0
    · simp [z,residue]
    · have half : k/2<2^f := by rw [pow_succ] at h; omega
      have parity : k%2≤1 := by omega
      have e : k=k/2+k/2+k%2 := by omega
      rw [residue,if_neg z,ih _ half]
      calc
        _ = (base^(k/2)*base^(k/2)*base^(k%2))%m := by
          have v : (if k%2=0 then 1 else base)=base^(k%2) := by
            by_cases even : k%2=0
            · simp [even]
            · simp [show k%2=1 by omega]
          rw [v]
          have t := Nat.mod_modEq (base^(k/2)) m
          exact (t.mul t).mul_right _
        _ = _ := by rw [←pow_add,←pow_add,←e]

private theorem modular {a p k : ℕ} (h : k<2^42) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ residue a p 42 k=1 := by
  rw [residue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

def primeCheck (p a : ℕ) (f : Factors) : Bool :=
  decide (1<p ∧ p<2^42) && (factorValue f == p-1) && (residue a p 42 (p-1) == 1) &&
    f.all (fun pe => residue a p 42 ((p-1)/pe.1) != 1)

theorem certified_prime {p a : ℕ} {f : Factors} (valid : Certified f)
    (check : primeCheck p a f = true) : p.Prime := by
  obtain ⟨hprev, tests⟩ := (Bool.and_eq_true _ _).mp check
  obtain ⟨hprev, unit⟩ := (Bool.and_eq_true _ _).mp hprev
  obtain ⟨bound, value⟩ := (Bool.and_eq_true _ _).mp hprev
  have range : 1<p ∧ p<2^42 := of_decide_eq_true bound
  have hv : factorValue f=p-1 := eq_of_beq value
  apply lucas_primality p (a:ZMod p)
  · exact (modular (by omega) range.1).mpr (eq_of_beq unit)
  · intro q hq hd
    obtain ⟨e, member⟩ := contains_factor valid hq (hv.symm ▸ hd)
    have res := List.all_eq_true.mp tests (q,e) member
    have hk := Nat.div_le_self (p-1) q
    have ne : residue a p 42 ((p-1)/q) ≠ 1 := by simpa using res
    exact fun hd => ne ((modular (by omega) range.1).mp hd)

end Erdos414.OrbitWidth.Trillion
