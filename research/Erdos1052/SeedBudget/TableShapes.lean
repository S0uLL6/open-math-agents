import SeedBudget.FermatHeight
import SeedBudget.EvenCofactorShape
import SeedBudget.ThreeExponent

namespace Erdos1052SeedBudget

/-- The completed table reduces positive mixed even exponents to four
times one odd prime power of multiplicity at most four. -/
theorem even_exponent_shape_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n : ℕ} (hn : RegisteredNumber n) (ev : Even (padicValNat 2 n)) (pos : 0<padicValNat 2 n) :
    (∃ e : ℕ, padicValNat 2 n=2^e) ∨
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1≤k ∧ k≤4 ∧ padicValNat 2 n=4*p^k := by
  obtain ⟨e,v,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  by_cases one : v=1
  · exact .inl ⟨e,by simpa [one] using form⟩
  have ep : 1≤e := by
    by_contra! h
    have e0 : e=0 := by omega
    have vo : Odd (padicValNat 2 n) := by simpa [form,e0] using odd
    exact (Nat.not_even_iff_odd.mpr vo) ev
  have vmin : 2≤v := by have := odd.pos; omega
  have low := mixed_even_only_four_of_table closed hn odd vmin form ep
  subst e
  rcases even_cofactor_shape hn (by decide : 2≤2) odd form with eq|⟨p,k,pp,lo,hi,vk⟩
  · exact (one eq).elim
  have op := odd.of_dvd_nat (vk ▸ dvd_pow_self p (by omega : k≠0))
  exact .inr ⟨p,k,pp,op,lo,by simpa using hi,by simpa [vk] using form⟩

/-- Conditional on the computed search equality, only three shapes require
an exponent bound for the exact registered H3. -/
theorem exact_H3_iff_three_shapes_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ B : ℕ, ∀ n, RegisteredNumber n → 2≤(seedRoots n).card →
        ((padicValNat 2 n).Prime ∨ (∃ e : ℕ, padicValNat 2 n=2^e) ∨
          (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1≤k ∧ k≤4 ∧ padicValNat 2 n=4*p^k)) →
        padicValNat 2 n≤B := by
  constructor
  · intro solved
    obtain ⟨B,h⟩ := exact_H3_iff_two_seed_roots.mp solved
    exact ⟨B,fun n hn roots _ => h n hn roots⟩
  · rintro ⟨B,h⟩
    apply (exact_H3_iff_even_prime_of_table closed).mpr
    refine ⟨B,fun n hn roots sh => ?_⟩
    rcases sh with ev|pp
    · by_cases pos : 0<padicValNat 2 n
      · exact h n hn roots (.inr (even_exponent_shape_of_table closed hn ev pos))
      · omega
    · exact h n hn roots (.inl pp)

theorem three_divides_sharp_bound_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n : ℕ} (hn : RegisteredNumber n) (hit : 3 ∣ padicValNat 2 n) :
    padicValNat 2 n ≤ 850403524641 := by
  rcases three_divides_exponent_shape hn hit with small | ⟨e,high,form⟩
  · exact small
  have eq := mixed_even_only_four_of_table closed hn (by decide : Odd 3)
    (by decide : 2≤3) form (by omega)
  omega

/-- Once the four-times-prime subseed is above the seven-unit cutoff, it
spends all fourteen units. Its higher prime-power layers must be free. -/
theorem four_large_prime_layer_free (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n v p i : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=4*v) (pp : p.Prime) (large : 63260≤p)
    (ipos : 1 ≤ i) (hit : p^(i+1)∣v) :
    ∃ w, (2^(4*p^i)+1)*w=2^((4*p^i)*p)+1 ∧
      w∣2^(padicValNat 2 n)+1 ∧ componentCost n w=0 := by
  have pv := (dvd_pow_self p (by omega : i+1≠0)).trans hit
  have op := odd.of_dvd_nat pv
  let z := 2^(padicValNat 2 n)+1
  have divides {j : ℕ} (hj : j ≤ i+1) : 2^(4*p^j)+1∣z := by
    obtain ⟨b,hb⟩ := (pow_dvd_pow p hj).trans hit
    exact seed_div (odd.of_dvd_nat (hb ▸ dvd_mul_left b (p^j))) (by rw [form,hb,mul_assoc])
  have first : 2^(4*p)+1∣z := by simpa using divides (j:=1) (by omega)
  obtain ⟨b,hb⟩ := pv
  have bmin : 2≤b := by
    have dv := (show p*p^i∣v by simpa only [pow_succ,mul_comm] using hit)
    obtain ⟨d,hd⟩ := dv
    have grow := Nat.pow_le_pow_right pp.pos ipos
    have pfig : 2≤p^i := by rw [pow_one] at grow; exact pp.two_le.trans grow
    have dpos : 0<d := by have := odd.pos; by_contra! h; simp [show d=0 by omega] at hd; omega
    have eq : b=p^i*d := Nat.eq_of_mul_eq_mul_left pp.pos (by
      calc
        p*b = v := hb.symm
        _ = (p*p^i)*d := hd
        _ = p*(p^i*d) := by ring)
    exact eq ▸ pfig.trans (Nat.le_mul_of_pos_right _ dpos)
  have ob := odd.of_dvd_nat (hb ▸ dvd_mul_left b p)
  have full : componentCost n (2^(4*p)+1)=14 :=
    (subseed_seven_or_fourteen hn (by omega : 6≤4*p) first).resolve_left (by
      intro seven
      have lim := seven_subfactor_bound_of_table closed (p:=4*p) (k:=b) hn ob bmin (by rw [form,hb,mul_assoc]) seven
      omega)
  have key : 4*p^(i+1)=(4*p^i)*p := by rw [pow_succ,mul_assoc]
  have firstDiv : 2^(4*p)+1∣2^(4*p^i)+1 := by
    apply seed_div (b:=4*p) op.pow
    rw [mul_assoc,←pow_succ',Nat.sub_add_cancel ipos]
  have cap := componentCost_mono hn firstDiv (divides (j:=i) (by omega))
  rw [full] at cap
  obtain ⟨w,hw⟩ := seed_div (b:=4*p^i) op key
  have whole := (dvd_of_eq hw.symm).trans (divides (j:=i+1) le_rfl)
  have dw := (dvd_mul_left w (2^(4*p^i)+1)).trans whole
  have eq : (2^(4*p^i)+1)*w=2^((4*p^i)*p)+1 := by rw [←hw,key]
  have total := componentCost_mul hn whole
  have limit := componentCost_le hn whole
  exact ⟨w,eq,dw,by omega⟩

theorem four_large_prime_layers (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n v p i : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=4*v) (pp : p.Prime) (large : 63260≤p)
    (ipos : 1 ≤ i) (hit : p^(i+1)∣v) :
    ¬((4*p^i)%3=2 ∨ (4*p^i)%5=4 ∨ (4*p^i)%10=6) := by
  intro bad
  obtain ⟨w,eq,div,free⟩ := four_large_prime_layer_free closed hn odd form pp large ipos hit
  have hbig : 8≤4*p^i := by
    have h := Nat.pow_le_pow_right pp.pos ipos
    rw [pow_one] at h
    have := pp.two_le
    omega
  have paid := layer_positive_of_congruences hn hbig bad pp.two_le eq div
  omega

theorem four_large_cofactor_exponents (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n v p k : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=4*v) (pp : p.Prime) (large : 63260≤p)
    (vk : v=p^k) : k≤2 ∧ (2≤k → p%30=7 ∨ p%30=13) := by
  have mod5 : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by
    have nez : ¬5∣p := fun h =>
      (by omega : p≠5) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp h).symm
    have res := Nat.mod_lt p (by decide : 0<5)
    omega
  constructor
  · by_contra! many
    have dv : p^(2+1)∣v := vk ▸ pow_dvd_pow p (by omega)
    have obs := four_large_prime_layers closed hn odd form pp large (i:=2) (by decide) dv
    apply obs
    have r : (4*p^2)%5=4 ∨ (4*p^2)%5=1 := by
      rw [Nat.mul_mod,Nat.pow_mod p 2 5]
      rcases mod5 with h|h|h|h <;> rw [h] <;> decide
    rcases r with h|h
    · exact .inr (.inl h)
    · exact .inr (.inr (by omega))
  · intro square
    have dv : p^(1+1)∣v := vk ▸ pow_dvd_pow p square
    have obs := four_large_prime_layers closed hn odd form pp large (i:=1) (by decide) dv
    rw [pow_one] at obs
    have no3 : ¬3∣p := fun h =>
      (by omega : p≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
    have r3 : p%3=1 := by omega
    have r5 : p%5=2 ∨ p%5=3 := by omega
    have op := pp.odd_of_ne_two (by omega)
    obtain ⟨a,ha⟩ := op
    omega

/-- The finite part of the four-times-odd family can be discarded from
the uniform-bound goal. Its large squares lie in two classes modulo 30. -/
theorem exact_H3_iff_large_shapes_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ B : ℕ, ∀ n, RegisteredNumber n → 2≤(seedRoots n).card →
        ((padicValNat 2 n).Prime ∨ (∃ e : ℕ, padicValNat 2 n=2^e) ∨
          (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 63260≤p ∧
            (k=1 ∨ (k=2 ∧ (p%30=7 ∨ p%30=13))) ∧ padicValNat 2 n=4*p^k)) →
        padicValNat 2 n≤B := by
  constructor
  · intro solved
    obtain ⟨B,h⟩ := exact_H3_iff_two_seed_roots.mp solved
    exact ⟨B,fun n hn roots _ => h n hn roots⟩
  · rintro ⟨B,h⟩
    apply (exact_H3_iff_three_shapes_of_table closed).mpr
    refine ⟨max B (4*63260^4),fun n hn roots kind => ?_⟩
    rcases kind with prime|dyadic|⟨p,k,pp,op,lo,hi,form⟩
    · exact (h n hn roots (.inl prime)).trans (le_max_left _ _)
    · exact (h n hn roots (.inr (.inl dyadic))).trans (le_max_left _ _)
    · by_cases large : 63260≤p
      · obtain ⟨kmax,classes⟩ := four_large_cofactor_exponents closed (v:=p^k) hn op.pow form pp large rfl
        have shape : k=1 ∨ (k=2 ∧ (p%30=7 ∨ p%30=13)) := by
          by_cases k1 : k=1
          · exact .inl k1
          · exact .inr ⟨by omega,classes (by omega)⟩
        exact (h n hn roots (.inr (.inr ⟨p,k,pp,op,large,shape,form⟩))).trans (le_max_left _ _)
      · have kp := Nat.pow_le_pow_right pp.pos hi
        have pb := Nat.pow_le_pow_left (show p≤63260 by omega) 4
        rw [form]
        exact (Nat.mul_le_mul_left 4 (kp.trans pb)).trans (le_max_right _ _)

end Erdos1052SeedBudget
