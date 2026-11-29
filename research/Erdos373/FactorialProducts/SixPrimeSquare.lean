module

public import SixPrimeModular

public section

namespace Erdos373SixPrime

private def tests : List ℕ := [8,3,23,29,31,37]
private def testProduct : ℕ := 8*3*23*29*31*37
private def bitPart (a b c d e f : Fin 2) : ℕ := 5^a.val*(7^b.val*(11^c.val*(13^d.val*(17^e.val*19^f.val))))
private def target (positive : Bool) (q : ℕ) := if positive then 1 else q-1
private def possible (positive : Bool) (t : ℕ) := tests.all fun q =>
  (List.range q).any fun z => (t*z^2)%q == target positive q

set_option maxRecDepth 4096 in
private theorem residue_certificate : ∀ a b c d e f : Fin 2, ∀ s : Bool,
    possible s (bitPart a b c d e f) = true → s = true ∧ bitPart a b c d e f = 1 := by decide

private theorem square_decomposition {x : ℕ} (hx : x ≠ 0) (hs : x.primeFactors = support) :
    ∃ (a b c d e f : Fin 2) (z : ℕ), x = bitPart a b c d e f*z^2 := by
  let n := fun p => x.factorization p
  let bit := fun p => (⟨n p%2,by omega⟩ : Fin 2)
  let h := fun p => p^(n p/2)
  refine ⟨bit 5,bit 7,bit 11,bit 13,bit 17,bit 19,h 5*(h 7*(h 11*(h 13*(h 17*h 19)))),?_⟩
  have hprod := (Nat.prod_primeFactors_pow_factorization hx).symm
  rw [hs] at hprod
  have he : x=5^n 5*(7^n 7*(11^n 11*(13^n 13*(17^n 17*19^n 19)))) := by simpa [support,n] using hprod.symm
  have hp (p : ℕ) : p^n p=p^(bit p).val*(h p)^2 := by
    dsimp [bit,h]
    rw [← pow_mul,← pow_add]
    congr 1; omega
  rw [he,hp 5,hp 7,hp 11,hp 13,hp 17,hp 19]
  dsimp [bitPart]
  ring

private theorem tests_divide {x y a : ℕ} (hs : x.primeFactors = support) (l : List ℕ)
    (hm : x*y=(l.map Nat.factorial).prod) (ha : a ∈ l) (h37 : 37 ≤ a) :
    ∀ q ∈ tests, q ∣ y := by
  have hpos : 0 < x*y := hm ▸ Erdos373PrimePowerNeighbors.factorialProduct_pos l
  have hcop : testProduct.Coprime x := by
    by_contra hc
    obtain ⟨p,hp,hd,hx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hx,(Nat.pos_of_mul_pos_right hpos).ne'⟩
    rw [hs] at hmem
    have hcert : ∀ p ∈ support, ¬p ∣ testProduct := by decide
    exact hcert p hmem hd
  have hdiv : testProduct ∣ x*y := hm ▸ ((by decide : testProduct ∣ Nat.factorial 37).trans
    ((Nat.factorial_dvd_factorial h37).trans (List.dvd_prod (List.mem_map.mpr ⟨a,ha,rfl⟩))))
  have ht : ∀ q ∈ tests, q ∣ testProduct := by decide
  exact fun q hq => (ht q hq).trans (hcop.dvd_of_dvd_mul_left hdiv)

private theorem possible_of_residues {s t z : ℕ} {flag : Bool} (h : s=t*z^2)
    (hres : ∀ q ∈ tests, s%q=target flag q) : possible flag t = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have pos : ∀ p ∈ tests, 0 < p := by decide
  apply List.any_eq_true.mpr
  refine ⟨z%q,List.mem_range.mpr (Nat.mod_lt _ (pos _ hq)),?_⟩
  apply beq_iff_eq.mpr
  have hc := (Nat.ModEq.refl (n := q) t).mul ((Nat.mod_modEq z q).pow 2)
  change (t*(z%q)^2)%q = (t*z^2)%q at hc
  exact Eq.trans hc (h ▸ hres q hq)

private theorem predecessor_residue {x y q : ℕ} (h : x+1=y) (h0 : q ∣ y) (hq : 1<q) :
    x%q=q-1 := by
  have hrem := Nat.mod_lt x (by omega : 0<q)
  have hz : (x%q+1)%q = 0 := calc
    _ = (x+1)%q := Nat.mod_add_mod _ _ _
    _ = 0 := h ▸ Nat.mod_eq_zero_of_dvd h0
  by_cases small : x%q+1<q
  · rw [Nat.mod_eq_of_lt small] at hz; omega
  · omega

/-- Once 37! occurs as a divisor of a listed factorial, the six quadratic
residue tests force the supported side to be a square and the upper neighbor. -/
theorem square_of_large_index {x y a : ℕ} (hadj : x+1=y ∨ y+1=x)
    (hs : x.primeFactors=support) (l : List ℕ) (hm : x*y=(l.map Nat.factorial).prod)
    (ha : a ∈ l) (h37 : 37 ≤ a) : (∃ z : ℕ, x=z^2) ∧ y+1=x := by
  have hpos : 0 < x*y := hm ▸ Erdos373PrimePowerNeighbors.factorialProduct_pos l
  obtain ⟨i,j,k,m,n,o,z,hx⟩ := square_decomposition (Nat.pos_of_mul_pos_right hpos).ne' hs
  have hd := tests_divide hs l hm ha h37
  have hq : ∀ q ∈ tests, 1<q := by decide
  rcases hadj with h | h
  · have hr := possible_of_residues (flag := false) hx fun q hqm =>
      predecessor_residue h (hd q hqm) (hq q hqm)
    have hbad := (residue_certificate i j k m n o false hr).1
    contradiction
  · have hr := possible_of_residues (flag := true) hx fun q hqm => by
      rw [← h,Nat.add_mod,Nat.mod_eq_zero_of_dvd (hd q hqm)]
      simp [target,Nat.mod_eq_of_lt (hq q hqm)]
    have hone := (residue_certificate i j k m n o true hr).2
    exact ⟨⟨z,by simpa [hone] using hx⟩,h⟩

end Erdos373SixPrime
