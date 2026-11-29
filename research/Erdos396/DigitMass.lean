module

public import DigitBlocks
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

theorem sum_blocks (a b : ℕ) (f : ℕ→ℕ) :
    ∑ i∈range (a*b), f i = ∑ j∈range a, ∑ k∈range b, f (j*b+k) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

private theorem count_le (p h n : ℕ) : (largePositions p h n).card≤h := by
  unfold largePositions
  simpa only [Finset.card_range] using Finset.card_le_card
    (Finset.filter_subset (fun j => p≤2*digit p j n) (range h))

private theorem count_succ {p h a : ℕ} (hp : 0<p) (ha : a<p^h) (d : ℕ) (hd : d<p) :
    (largePositions p (h+1) (d*p^h+a)).card =
      (largePositions p h a).card+(if p≤2*d then 1 else 0) := by
  let n := d*p^h+a
  have hunit : 0<p^h := pow_pos hp _
  have rem : n≡a [MOD p^h] := by dsimp only [n,Nat.ModEq]; simp
  have old := positions_eq_of_mod rem
  have top : digit p h n=d := by
    dsimp only [digit,n]
    rw [Nat.mul_comm d (p^h),Nat.mul_add_div hunit,Nat.div_eq_of_lt ha,Nat.add_zero,Nat.mod_eq_of_lt hd]
  change (largePositions p (h+1) n).card=_
  have fin : largePositions p (h+1) n =
      if p≤2*d then insert h (largePositions p h n) else largePositions p h n := by
    simp only [largePositions,Finset.range_add_one,Finset.filter_insert,top]
  have miss : h∉largePositions p h n := by simp [largePositions]
  rw [fin]
  split <;> simp_all

/-- The number of admissible lower-digit choices contributed by one upper digit. -/
def digitWeight (p : ℕ) : ℕ := ∑ d∈range p, if p≤2*d then 1 else p

theorem digitWeight_formula (p : ℕ) : digitWeight p = p/2+p*((p+1)/2) := by
  let b := (p+1)/2
  have bl : b≤p := by dsimp only [b]; omega
  have eq : p=b+(p-b) := by omega
  unfold digitWeight
  nth_rw 1 [eq]
  rw [Finset.sum_range_add]
  have low : ∑ i∈range b, (if p≤2*i then 1 else p)=b*p := by
    rw [show b*p=∑ _i∈range b, p by simp]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    dsimp only [b] at this
    rw [if_neg (by omega)]
  have high : ∑ i∈range (p-b), (if p≤2*(b+i) then 1 else p)=p-b := by
    apply (Finset.sum_congr rfl (g:=fun _ => 1) ?_).trans (by simp)
    intro i hi
    rw [if_pos (by dsimp only [b]; omega)]
  rw [low,high,show p-b=p/2 by dsimp only [b]; omega,Nat.mul_comm b p,Nat.add_comm]


/-- The exact number of residue candidates on a full period. -/
theorem digit_mass (p h : ℕ) (hp : 0<p) :
    ∑ a∈range (p^h), p^(h-(largePositions p h a).card) = (digitWeight p)^h := by
  induction h with
  | zero => simp [largePositions]
  | succ h ih =>
    rw [pow_succ p,Nat.mul_comm (p^h) p,sum_blocks]
    calc
      _ = ∑ d∈range p, (if p≤2*d then 1 else p) *
          (∑ a∈range (p^h), p^(h-(largePositions p h a).card)) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [count_succ hp (Finset.mem_range.mp ha) d (Finset.mem_range.mp hd)]
        have cap := count_le p h a
        split <;> rename_i flag
        · simp only [Nat.add_sub_add_right,Nat.one_mul]
        · simp only [Nat.add_zero]
          rw [show h+1-(largePositions p h a).card =
              (h-(largePositions p h a).card)+1 by omega,pow_succ,Nat.mul_comm]
      _ = _ := by rw [ih,←Finset.sum_mul,pow_succ]; exact Nat.mul_comm ..

private theorem divisible_residues (p h c : ℕ) (hp : 0<p) (hc : c≤h) :
    ∑ x∈range (p^(h+1)), (if p^(c+1)∣x then 1 else 0) = p^(h-c) := by
  let B := p^(c+1)
  have bp : 0<B := pow_pos hp _
  have eq : p^(h+1)=p^(h-c)*B := by rw [←pow_add,show h-c+(c+1)=h+1 by omega]
  rw [eq,sum_blocks]
  have each (a : ℕ) : ∑ i∈range B, (if B∣a*B+i then 1 else 0)=1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi ne
      have small := Finset.mem_range.mp hi
      rw [if_neg fun hd => Nat.not_dvd_of_pos_of_lt (by omega : 0<i) small
        ((Nat.dvd_add_iff_right (dvd_mul_left B a)).mpr hd)]
    · simp [bp]
  simp only [show p^(c+1)=B from rfl,each,Finset.sum_const,Finset.card_range,
    Nat.nsmul_eq_mul,Nat.mul_one]

/-- In a complete p-adic period of length p^(2h+1), the digit test rejects
exactly W(p)^h residues, including all genuine single-prime failures. -/
theorem reject_count (p h : ℕ) (hp : 0<p) :
    ((range (p^(2*h+1))).filter (digitReject p h)).card = (digitWeight p)^h := by
  rw [Finset.card_filter,show p^(2*h+1)=p^h*p^(h+1) by rw [←pow_add]; congr 1; omega,sum_blocks]
  rw [←digit_mass p h hp]
  apply Finset.sum_congr rfl
  intro a ha
  let c := (largePositions p h a).card
  have hc := count_le p h a
  rw [←divisible_residues p h c hp hc]
  apply Finset.sum_congr rfl
  intro x hx
  have xlow := Finset.mem_range.mp hx
  have pos : 0<p^(h+1) := pow_pos hp _
  have quo : (a*p^(h+1)+x)/p^(h+1)=a := by
    rw [Nat.mul_comm a (p^(h+1)),Nat.mul_add_div pos,Nat.div_eq_of_lt xlow,Nat.add_zero]
  have divp := (pow_dvd_pow p (Nat.succ_le_succ hc)).trans (dvd_mul_left (p^(h+1)) a)
  have iff : digitReject p h (a*p^(h+1)+x) ↔ p^(c+1)∣x := by
    unfold digitReject
    rw [quo]; exact (Nat.dvd_add_iff_right divp).symm
  simp only [iff]

/-- Uniform decay for odd prime bases, before counting parameter fibers. -/
theorem digitWeight_decay {p : ℕ} (hp : 3≤p) : 5*digitWeight p≤4*p^2 := by
  rw [digitWeight_formula]
  by_cases low : p=3
  · subst p; decide
  have half : 2*(p/2)≤p := Nat.mul_div_le p 2
  have ceil : 2*((p+1)/2)≤p+1 := Nat.mul_div_le _ _
  have prod := Nat.mul_le_mul_left p ceil
  nlinarith [Nat.mul_le_mul_left p (by omega : 10≤3*p)]

end Erdos396.LocalCarries
