module

public import QuadraticRun
public import ExceptionalDyadic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

public section

open Finset

namespace Erdos373SevenLargePrime

private theorem neighbor_jacobi {x y n : ℕ} (adjacent : x+1=y ∨ y+1=x)
    (divides : n∣y) (one : n%4=1) : jacobiSym x n = 1 := by
  obtain ⟨k,hk⟩ := divides
  have h : (y:ℤ)=(n:ℤ)*k := by exact_mod_cast hk
  rcases adjacent with above|below
  · have e : (x:ℤ) = -1+(n:ℤ)*k := by
      have h' : (x:ℤ)+1=y := by exact_mod_cast above
      linarith
    have res : (x:ℤ) % n = (-1:ℤ) % n := by
      rw [e,Int.add_mul_emod_self_left]
    have odd : Odd n := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.mod_left' res,jacobiSym.at_neg_one odd,ZMod.χ₄_nat_one_mod_four one]
  · have e : (x:ℤ) = 1+(n:ℤ)*k := by
      have h' : (y:ℤ)+1=x := by exact_mod_cast below
      linarith
    have res : (x:ℤ) % n = (1:ℤ) % n := by
      rw [e,Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' res,jacobiSym.one_left]

/-- If a prime r has odd multiplicity in one side x, and all other primes
divide C, then the existence of an index at least r forces an effective
bound on r. The proof transfers all short indices congruent to 1 mod 4C
to the complementary side and applies the quadratic-character run bound. -/
theorem odd_large_prime_bound {x y r C d z : ℕ}
    (rPrime : r.Prime) (rOdd : Odd r) (cPos : 0<C) (dPos : 0<d)
    (dCore : d∣C) (decomp : x=d*r*z^2) (adjacent : x+1=y ∨ y+1=x)
    (support : ∀ q : ℕ, q.Prime → q∣x → q=r ∨ q∣C)
    (indices : List ℕ) (product : x*y=(indices.map Nat.factorial).prod)
    {a : ℕ} (entry : a∈indices) (indexLarge : r≤a) :
    r≤16*(4*C)^2 := by
  classical
  let M := 4*C
  let H := r/(2*M)
  have m4 : 4≤M := Nat.mul_le_mul_left 4 cPos
  by_contra! tooLarge
  change 16*M^2<r at tooLarge
  have rBig : 2*M≤r := by nlinarith only [m4,tooLarge,Nat.mul_le_mul_left M m4]
  have hPos : 0<H := Nat.div_pos rBig (by omega)
  have hUpper : 2*M*H≤r := Nat.mul_div_le r (2*M)
  have hLower : r<2*M*(H+1) := Nat.lt_mul_div_succ r (by omega)
  have fourBound : r≤4*M*H := by
    have extra := Nat.mul_le_mul_left (2*M) hPos
    nlinarith only [hLower,extra]
  have rPos := rPrime.pos
  have mLt : M<r := by omega
  have hLt : H≤r := Nat.div_le_self _ _
  let : Fact r.Prime := ⟨rPrime⟩
  have stride_ne : (M:ZMod r)≠0 := by
    intro h
    exact mLt.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have distinct : Function.Injective fun i : Fin H => (i.val:ZMod r)*(M:ZMod r) := by
    intro i j eq
    have iLt := i.isLt.trans_le hLt
    have jLt := j.isLt.trans_le hLt
    have same := congrArg ZMod.val (mul_right_cancel₀ stride_ne eq)
    rw [ZMod.val_natCast_of_lt iLt,ZMod.val_natCast_of_lt jLt] at same
    exact Fin.ext same
  have all (j : ℕ) (small : j<2*H) : quadraticChar (ZMod r) (1+(j:ZMod r)*M)=1 := by
    let n := 1+M*j
    have nPos : 0<n := by dsimp [n]; omega
    have nLt : n<r := by
      calc
        n < M*(j+1) := by dsimp [n]; rw [Nat.mul_add,Nat.mul_one]; omega
        _ ≤ M*(2*H) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ r := by rwa [←mul_assoc,mul_comm M 2]
    have nMod : n%4=1 := by
      dsimp [n,M]
      rw [mul_assoc,Nat.add_mul_mod_self_left]
    have nOdd : Odd n := Nat.odd_iff.mpr (by omega)
    have coprime : x.Coprime n := by
      by_contra bad
      obtain ⟨q,qp,qx,qn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      rcases support q qp qx with rfl|qc
      · exact nLt.not_ge (Nat.le_of_dvd nPos qn)
      · have jm : q∣M*j := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right qc 4) j
        have one := Nat.dvd_sub qn jm
        have e : n-M*j=1 := by dsimp [n]; omega
        exact qp.not_dvd_one (e ▸ one)
    have nFact : n∣a.factorial := Nat.dvd_factorial nPos (nLt.le.trans indexLarge)
    have nProd : n∣x*y := product ▸ (nFact.trans (List.dvd_prod (List.mem_map.mpr ⟨a,entry,rfl⟩)))
    have nY := coprime.symm.dvd_of_dvd_mul_left nProd
    have xSymbol := neighbor_jacobi adjacent nY nMod
    have zx : z∣x := by rw [decomp,pow_two,←mul_assoc]; exact dvd_mul_left _ _
    have zCoprime : z.Coprime n := coprime.coprime_dvd_left zx
    have gcdOne : (z:ℤ).gcd n=1 := by rw [Int.gcd_natCast_natCast]; exact zCoprime
    have zSymbol : jacobiSym ((z:ℤ)^2) n = 1 := by
      rw [pow_two,jacobiSym.mul_left]
      rcases jacobiSym.eq_one_or_neg_one gcdOne with h|h <;> rw [h] <;> decide
    have dMod : n%(4*d)=1 := by
      have dd : 4*d∣M := Nat.mul_dvd_mul_left 4 dCore
      let ⟨b,db⟩ := dd
      have large : 1<4*d := by omega
      dsimp [n]
      rw [db,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt large]
    have dSymbol : jacobiSym (d:ℤ) n=1 := by
      rw [jacobiSym.mod_right' d nOdd,dMod,jacobiSym.one_right]
    have decomposed : (x:ℤ)=(d:ℤ)*r*(z:ℤ)^2 := by exact_mod_cast decomp
    rw [decomposed,jacobiSym.mul_left,jacobiSym.mul_left,dSymbol,zSymbol,one_mul,mul_one] at xSymbol
    have target := (jacobiSym.quadratic_reciprocity_one_mod_four' rOdd nMod).symm.trans xSymbol
    rw [←jacobiSym.legendreSym.to_jacobiSym r] at target
    change quadraticChar (ZMod r) ((n:ℤ):ZMod r)=1 at target
    push_cast at target
    simpa [n,mul_comm] using target
  have oddChar : ringChar (ZMod r) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro h
    subst r
    exact (by decide : ¬Odd (2:ℕ)) rOdd
  have chars := Erdos373QuadraticRun.constant_run_bound oddChar (1:ZMod r) (M:ZMod r) distinct all
  rw [ZMod.card] at chars
  have fourSq := Nat.mul_le_mul fourBound fourBound
  have low := Nat.mul_le_mul_left (16*M^2) chars
  have high := Nat.mul_lt_mul_of_pos_right tooLarge rPos
  nlinarith only [fourSq,low,high]

/-- For the four exceptional cores, a sufficiently large extra prime
must have even multiplicity, and the old residue certificate then forces
the whole supported side to be the upper square. -/
theorem large_extension_forces_upper_square {x y r : ℕ} {S : Finset ℕ}
    (hx : x ≠ 0) (adjacent : x+1=y ∨ y+1=x)
    (core : S∈Erdos373FactorialWeight.exceptionalSupports)
    (support : x.primeFactors = insert r S)
    (large : 16*(4*(∏ p ∈ S,p))^2<r)
    (l : List ℕ) (product : x*y=(l.map Nat.factorial).prod) :
    (∃ z : ℕ, x=z^2) ∧ y+1=x := by
  classical
  let C := ∏ p ∈ S,p
  have sub : S⊆x.primeFactors := by rw [support]; exact subset_insert _ _
  have cPos : 0<C := Finset.prod_pos fun q m => (Nat.prime_of_mem_primeFactors (sub m)).pos
  have rMem : r∈x.primeFactors := by rw [support]; exact mem_insert_self _ _
  have rp := Nat.prime_of_mem_primeFactors rMem
  have rLarge : 43<r := by
    have h : 16*(4*1)^2≤16*(4*C)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ cPos) _)
    exact (by decide : 43<16*(4*1)^2).trans_le (h.trans large.le)
  have ro := rp.odd_of_ne_two (by omega)
  have rProd : r∣(l.map Nat.factorial).prod :=
    product ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors rMem) y
  obtain ⟨a,am,ar⟩ := Erdos373ExceptionalDyadic.prime_appears rp l rProd
  obtain ⟨U,Usub,z,decomp⟩ := Erdos373SupportSquare.square_decomposition hx
  have absent : r∉U := by
    intro member
    let T := U.erase r
    let d := ∏ p ∈ T,p
    have tSub : T⊆S := by
      intro q hq
      obtain ⟨different,uq⟩ := mem_erase.mp hq
      have xs := Usub uq
      rw [support] at xs
      exact (mem_insert.mp xs).resolve_left different
    have dPos : 0<d := Finset.prod_pos fun q m => (Nat.prime_of_mem_primeFactors (sub (tSub m))).pos
    have divides : d∣C := Finset.prod_dvd_prod_of_subset T S (fun p => p) tSub
    have shape : x=d*r*z^2 := by
      have hsplit : r*d=(∏ p∈U,p) := by
        unfold d T
        exact mul_prod_erase U (fun p : ℕ => p) member
      rw [decomp, ←hsplit, mul_comm r d]
    have restricted (q : ℕ) (qp : q.Prime) (qd : q∣x) : q=r ∨ q∣C := by
      have hit := Nat.mem_primeFactors.mpr ⟨qp,qd,hx⟩
      rw [support] at hit
      exact (mem_insert.mp hit).imp_right (fun m => dvd_prod_of_mem id m)
    exact large.not_ge (odd_large_prime_bound rp ro cPos dPos divides shape adjacent
      restricted l product am ar)
  have into : U⊆S := by
    intro q h
    have mem := Usub h
    rw [support] at mem
    exact (mem_insert.mp mem).resolve_left (fun eq => absent (eq ▸ h))
  exact Erdos373SupportSquare.square_after_43_of_core hx adjacent core (by rw [support]) rLarge
    into decomp l product am (rLarge.le.trans ar)

#print axioms odd_large_prime_bound
#print axioms large_extension_forces_upper_square

end Erdos373SevenLargePrime
