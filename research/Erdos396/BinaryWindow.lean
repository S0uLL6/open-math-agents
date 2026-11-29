module

public import WindowBands

public section

namespace Erdos396.LocalCarries

private theorem binary_digits_bound (bits : List ℕ) (h : ∀ d ∈ bits, d < 2) :
    2 ^ bits.sum ≤ Nat.ofDigits 2 bits + 1 := by
  induction bits with
  | nil => simp
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have hcases : b=0 ∨ b=1 := by omega
    rcases hcases with rfl | rfl
    · simp [Nat.ofDigits] at *
      omega
    · simp only [List.sum_cons, pow_add, pow_one, Nat.ofDigits_cons]
      omega

/-- The binary digit sum of u forces a numerical lower bound on u. -/
theorem two_pow_binary_sum_le (u : ℕ) : 2 ^ (Nat.digits 2 u).sum ≤ u+1 := by
  have h := binary_digits_bound (Nat.digits 2 u)
    (by intro d hd; exact Nat.digits_lt_base (by decide) hd)
  simpa only [Nat.ofDigits_digits] using h

/-- The valuation of a central binomial at 2 is its argument's binary digit
sum. -/
theorem centralBinom_two_digits (m : ℕ) :
    m.centralBinom.factorization 2 = (Nat.digits 2 m).sum := by
  by_cases hm : m=0
  · simp [hm, Nat.centralBinom]
  have hpos := Nat.pos_of_ne_zero hm
  have hfact := Nat.choose_mul_factorial_mul_factorial (n:=2*m) (k:=m) (by omega)
  rw [show 2*m-m=m by omega] at hfact
  change m.centralBinom*m.factorial*m.factorial = (2*m).factorial at hfact
  have hv := congrArg (fun z : ℕ => z.factorization 2) hfact
  simp only [Nat.factorization_mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero m)
    (Nat.factorial_ne_zero m)) (Nat.factorial_ne_zero m),
    Nat.factorization_mul (Nat.centralBinom_ne_zero m) (Nat.factorial_ne_zero m),
    Finsupp.coe_add, Pi.add_apply] at hv
  have h1 := Nat.sub_one_mul_factorization_factorial (n:=m) Nat.prime_two
  have h2 := Nat.sub_one_mul_factorization_factorial (n:=2*m) Nat.prime_two
  rw [Nat.digits_base_mul (by decide : 1<2) hpos] at h2
  simp only [Nat.reduceSub, Nat.one_mul, List.sum_cons, Nat.zero_add] at h1 h2
  have hbound := two_pow_binary_sum_le m
  have hlt : (Nat.digits 2 m).sum < 2^(Nat.digits 2 m).sum := Nat.lt_two_pow_self
  omega

/-- An even successful site containing 2ᵉ must be at least 2ᵉ(2ᵉ−1).
Every trailing zero leaves the binary digit sum unchanged. -/
theorem dyadic_threshold {m e : ℕ} (hm : 0 < m) (he : 2^e ∣ m)
    (hgood : m ∣ m.centralBinom) : 2^e * (2^e-1) ≤ m := by
  obtain ⟨u, hu⟩ := he
  have hq : 0 < 2^e := Nat.two_pow_pos _
  have hup : 0 < u := by
    by_contra! hz
    have hu0 : u=0 := by omega
    simp [hu0] at hu
    omega
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp (show 2^e∣m from ⟨u,hu⟩)
  have hv := (Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)).mpr hgood 2
  have hcut := hd.trans hv
  rw [centralBinom_two_digits, hu, Nat.digits_base_pow_mul (by decide : 1<2) hup,
    List.sum_append] at hcut
  simp only [List.sum_replicate, smul_zero, Nat.zero_add] at hcut
  have hpower := (Nat.pow_le_pow_right (by decide : 0<2) hcut).trans (two_pow_binary_sum_le u)
  rw [hu]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Any power of two through the window length contributes this stronger
threshold somewhere before the right endpoint. -/
theorem unavoidable_dyadic_threshold {a L e : ℕ} (hd : 2^e ≤ L)
    (h : ∀ j<L, a+j+1 ∣ (a+j+1).centralBinom) : 2^e * (2^e-1) ≤ a+L := by
  obtain ⟨j,hj,hdj⟩ := window_meets_small_modulus a (Nat.two_pow_pos e) hd
  exact (dyadic_threshold (by omega) hdj (h j hj)).trans (by omega)

/-- Every nonempty successful window of length L, ending at n, satisfies
L²<4(n+L). At exact dyadic lengths the bound is L(L−1)≤n. -/
theorem window_length_sq_lt_four {a L : ℕ} (hL : 0 < L)
    (h : ∀ j<L, a+j+1 ∣ (a+j+1).centralBinom) : L^2 < 4*((a+L)+L) := by
  let d := 2^(Nat.log 2 L)
  have hd : d ≤ L := Nat.pow_log_le_self _ hL.ne'
  have hpos : 0 < d := Nat.two_pow_pos _
  have hmax := Nat.lt_pow_succ_log_self (by decide : 1<2) L
  rw [pow_succ] at hmax
  change L < d*2 at hmax
  have hdd := unavoidable_dyadic_threshold hd h
  change d*(d-1) ≤ a+L at hdd
  have hsq := Nat.pow_lt_pow_left hmax (by decide : 2≠0)
  have hde : d-1+1=d := by omega
  nlinarith [congrArg (fun x => d*x) hde]

end Erdos396.LocalCarries
