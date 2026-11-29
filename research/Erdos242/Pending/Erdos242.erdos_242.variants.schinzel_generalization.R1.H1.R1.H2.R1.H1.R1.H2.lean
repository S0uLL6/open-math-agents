import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1

-- Credit: @S0uLL6
-- In class 181, the proper divisor 14 violates the given sieve.
-- In class 361, x=(p+14)/5 and y=(px+1)/14 are integers, and z=pxy.
theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1.H2
  filter_upwards [] with p
  intro _ hres sieve
  rcases hres with h|h
  · exact (sieve 14 (by decide) (by omega) (by omega) (by decide)).elim
  · let x := (p+14)/5
    let y := (p*x+1)/14
    have hp : 14 < p := by omega
    have h5 : 5*x=p+14 := by dsimp [x]; omega
    have hx : 1 < x := by omega
    have hp14 : p%14=11 := by omega
    have hx14 : x%14=5 := by omega
    have hpx : (p*x)%14=13 := by rw [Nat.mul_mod, hp14, hx14]
    have h14 : 14*y=p*x+1 := by dsimp [y]; omega
    have hxy : x<y := by
      have hlt := Nat.mul_lt_mul_of_pos_right hp (show 0<x by omega)
      omega
    have hlarge : 1 < p*x := by nlinarith [Nat.mul_le_mul_left p (show 2 ≤ x by omega)]
    have hypos : 0 < y := by omega
    have hyz : y < p*x*y := by simpa using Nat.mul_lt_mul_of_pos_right hlarge hypos
    refine ⟨x, y, p*x*y, by omega, hxy, hyz, ?_⟩
    push_cast
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (show p≠0 by omega)
    have hx' : (x:ℚ) ≠ 0 := by exact_mod_cast (show x≠0 by omega)
    have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast (show y≠0 by omega)
    have h5' : 5*(x:ℚ)=p+14 := by exact_mod_cast h5
    have h14' : 14*(y:ℚ)=(p:ℚ)*x+1 := by exact_mod_cast h14
    have first : (5:ℚ)/p=1/x+14/(p*x) := by field_simp; linear_combination h5'
    have last : (14:ℚ)/(p*x)=1/y+1/(p*x*y) := by field_simp; linear_combination h14'
    rw [first, last]
    ring
