module
public import LargeDualDivisor
public section

namespace Erdos242Egyptian

/-- A divisor in the indicated class of a translated denominator supplies a
dual modulus. The translated denominator need not itself be prime. -/
theorem shifted_dual_divisor {a j q : ℕ} (pp : (5*a+1).Prime)
    (hq : 1<q) (cop : q.Coprime 5) (qd : q∣5*a+1+j)
    (target : 5*j∣q+j+1) :
    ∃ y z, Represents (5*a+1) (a+(a/q+1)) y z := by
  obtain ⟨r,hr⟩ := target
  have rpos : 0<r := by
    by_contra! e
    have rz : r=0 := by omega
    simp [rz] at hr
  let t := 5*r-1
  have ht : t+1=5*r := by dsimp [t]; omega
  have qt : q+1=j*t := by nlinarith only [hr,congrArg (j*·) ht]
  have eq : t*(5*a+1+j)=q+5*(t*a+r) := by nlinarith only [ht,qt]
  have divides := dvd_mul_of_dvd_right qd t
  rw [eq] at divides
  exact large_dual_divisor pp rpos hq (cop.dvd_of_dvd_mul_left ((Nat.dvd_add_right (dvd_refl q)).mp divides))
    ⟨j,qt.trans (Nat.mul_comm _ _)⟩

private theorem three_mod_ten_profiles {n : ℕ} (hn : n%10=3)
    (avoid : ∀ q, q∣n → q%10≠7) (q : ℕ) (qd : q∣n) : q%10=1 ∨ q%10=3 := by
  obtain ⟨e,eq⟩ := qd
  have ed : e∣n := ⟨q, by rw [eq,mul_comm]⟩
  have mod_eq : (q%10*(e%10))%10=3 := by rw [← Nat.mul_mod,← eq,hn]
  have hr : q%10<10 := Nat.mod_lt _ (by decide)
  have he : e%10<10 := Nat.mod_lt _ (by decide)
  have test : ∀ u v : Fin 10, (u.val*v.val)%10=3 → u.val≠7 → v.val≠7 →
      u.val=1 ∨ u.val=3 := by decide +kernel
  exact test ⟨q%10,hr⟩ ⟨e%10,he⟩ mod_eq (avoid _ ⟨_,eq⟩) (avoid _ ed)

private theorem list_prod_mod_ten_one {L : List ℕ}
    (all : ∀ q∈L, q%10=1) : L.prod%10=1 := by
  induction L with
  | nil => decide
  | cons q L ih =>
    rw [List.prod_cons,Nat.mul_mod,all q (by simp),ih (fun x hx => all x (by simp [hx]))]

/-- Avoiding the single residue 7 forces exactly one prime factor of
residue 3, counted with multiplicity. Every divisor of its cofactor is 1. -/
theorem three_mod_ten_factorization {n : ℕ} (hn : n%10=3)
    (avoid : ∀ q, q∣n → q%10≠7) :
    ∃ q m, q.Prime ∧ q%10=3 ∧ n=q*m ∧ ∀ d, d∣m → d%10=1 := by
  have hn0 : n≠0 := by omega
  have profile := three_mod_ten_profiles hn avoid
  have factor : ∃ q ∈ n.primeFactorsList, q%10=3 := by
    by_contra! none
    have all (q) (hq : q∈n.primeFactorsList) : q%10=1 :=
      (profile q (Nat.dvd_of_mem_primeFactorsList hq)).resolve_right (none q hq)
    have h := list_prod_mod_ten_one all
    rw [Nat.prod_primeFactorsList hn0,hn] at h
    omega
  obtain ⟨q,hq,qr⟩ := factor
  obtain ⟨m,hm⟩ := Nat.dvd_of_mem_primeFactorsList hq
  refine ⟨q,m,Nat.prime_of_mem_primeFactorsList hq,qr,hm,?_⟩
  intro d hd
  have qd : q*d∣n := by
    rw [hm]
    exact Nat.mul_dvd_mul_left q hd
  have dn : d∣n := (dvd_mul_left d q).trans qd
  rcases profile d dn with h|h
  · exact h
  · have bad : (q*d)%10=9 := by rw [Nat.mul_mod,qr,h]
    rcases profile (q*d) qd with e|e <;> omega

/-- Every counterexample in the surviving registered progression has this
prime factorization restriction on p+2. -/
theorem residual_plus_two_profile {k : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z) :
    ∃ q m, q.Prime ∧ q%10=3 ∧ (1260*k+1)+2=q*m ∧ ∀ d, d∣m → d%10=1 := by
  apply three_mod_ten_factorization (by omega)
  intro q qd residue
  have eq : 5*(252*k)+1=1260*k+1 := by ring
  have cop : q.Coprime 5 := by
    have h : (q%5).Coprime 5 := by rw [show q%5=2 by omega]; decide
    exact (Nat.mod_modEq q 5).gcd_eq.symm.trans h
  have target : 5*2∣q+2+1 := by omega
  obtain ⟨y,z,rep⟩ := shifted_dual_divisor (a:=252*k) (j:=2) (eq ▸ pp)
    (by omega) cop (eq ▸ qd) target
  exact fail ⟨_,y,z,eq ▸ rep⟩

private theorem residual_shifted_avoids {k j q c : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (qd : q∣1260*k+1+j) (small : 1<c) (sum : c+j+1=5*j) (cop : c.Coprime 5) :
    q%(5*j)≠c := by
  intro residue
  have hq := (Nat.mod_le q (5*j))
  rw [residue] at hq
  have cg : q.Coprime 5 := by
    apply (Nat.mod_modEq q 5).gcd_eq.symm.trans
    rw [← Nat.mod_mod_of_dvd q (dvd_mul_right 5 j), residue]
    exact (Nat.mod_modEq c 5).gcd_eq.trans cop
  have target : 5*j∣q+j+1 := by
    refine ⟨q/(5*j)+1,?_⟩
    have div := Nat.mod_add_div q (5*j)
    rw [residue] at div
    nlinarith only [sum,div]
  have eq : 5*(252*k)+1=1260*k+1 := by ring
  obtain ⟨y,z,rep⟩ := shifted_dual_divisor (a:=252*k) (j:=j) (eq ▸ pp)
    (small.trans_le hq) cg (eq ▸ qd) target
  exact fail ⟨_,y,z,eq ▸ rep⟩

private theorem coprime_to_ten_profile {k d : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (hd : d∣420*k+1) : d%10=1 := by
  have eq : 1260*k+1+2=3*(420*k+1) := by ring
  have prof := three_mod_ten_profiles (n:=1260*k+1+2) (by omega)
    (fun q qd => residual_shifted_avoids pp fail qd (c:=7) (by decide) (by decide) (by decide))
  have dn : d∣1260*k+1+2 := by rw [eq]; exact dvd_mul_of_dvd_right hd 3
  rcases prof d dn with h|h
  · exact h
  · have dd : 3*d∣1260*k+1+2 := by rw [eq]; exact Nat.mul_dvd_mul_left 3 hd
    have hm : (3*d)%10=9 := by rw [Nat.mul_mod,h]
    rcases prof (3*d) dd with c|c <;> omega

private theorem fifteen_profile {k d : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (hd : d∣315*k+1) : d%15∈({1,2,4,8}:Finset ℕ) := by
  have eq : 1260*k+1+3=4*(315*k+1) := by ring
  have avoid (v : ℕ) (hv : v∣315*k+1) :
      v%15≠11 ∧ v%15≠13 ∧ v%15≠14 := by
    have test (f : ℕ) (hf : f∣4) : (f*v)%15≠11 := by
      apply residual_shifted_avoids pp fail _ (j:=3) (c:=11) (by decide) (by decide) (by decide)
      rw [eq]
      exact Nat.mul_dvd_mul hf hv
    refine ⟨?_,?_,?_⟩
    · simpa using test 1 (by decide)
    · intro h
      exact test 2 (by decide) (by rw [Nat.mul_mod,h])
    · intro h
      exact test 4 (by decide) (by rw [Nat.mul_mod,h])
  obtain ⟨e,de⟩ := hd
  have ed : e∣315*k+1 := ⟨d,by rw [de,mul_comm]⟩
  have residue : ((d%15)*(e%15))%15=1 := by rw [←Nat.mul_mod,←de]; omega
  have table : ∀ u v : Fin 15, (u.val*v.val)%15=1 →
      u.val≠11 ∧ u.val≠13 ∧ u.val≠14 → v.val≠11 ∧ v.val≠13 ∧ v.val≠14 →
      u.val∈({1,2,4,8}:Finset ℕ) := by decide +kernel
  exact table ⟨d%15,Nat.mod_lt _ (by decide)⟩ ⟨e%15,Nat.mod_lt _ (by decide)⟩
    residue (avoid d ⟨_,de⟩) (avoid e ed)

private theorem thirty_profile {k d : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (hd : d∣180*k+1) : d%30∉({17,23,29}:Finset ℕ) := by
  have eq : 1260*k+1+6=7*(180*k+1) := by ring
  have avoid (v : ℕ) (hv : v∣180*k+1) : v%30≠23 ∧ v%30≠29 := by
    have test (f : ℕ) (hf : f∣7) : (f*v)%30≠23 := by
      apply residual_shifted_avoids pp fail _ (j:=6) (c:=23) (by decide) (by decide) (by decide)
      rw [eq]
      exact Nat.mul_dvd_mul hf hv
    refine ⟨?_,?_⟩
    · simpa using test 1 (by decide)
    · intro h
      exact test 7 (by decide) (by rw [Nat.mul_mod,h])
  obtain ⟨e,de⟩ := hd
  have ed : e∣180*k+1 := ⟨d,by rw [de,mul_comm]⟩
  have residue : ((d%30)*(e%30))%30=1 := by rw [←Nat.mul_mod,←de]; omega
  have table : ∀ u v : Fin 30, (u.val*v.val)%30=1 →
      u.val≠23 ∧ u.val≠29 → v.val≠23 ∧ v.val≠29 →
      u.val∉({17,23,29}:Finset ℕ) := by decide +kernel
  exact table ⟨d%30,Nat.mod_lt _ (by decide)⟩ ⟨e%30,Nat.mod_lt _ (by decide)⟩
    residue (avoid d ⟨_,de⟩) (avoid e ed)

/-- Three further independent affine cofactors of a residual counterexample
satisfy the stated restrictions on all divisors, prime or composite. -/
theorem residual_shifted_profiles {k : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z) :
    (∀ d, d∣420*k+1 → d%10=1) ∧
    (∀ d, d∣315*k+1 → d%15∈({1,2,4,8}:Finset ℕ)) ∧
    (∀ d, d∣180*k+1 → d%30∉({17,23,29}:Finset ℕ)) :=
  ⟨fun _ => coprime_to_ten_profile pp fail,fun _ => fifteen_profile pp fail,
    fun _ => thirty_profile pp fail⟩

#print axioms shifted_dual_divisor
#print axioms three_mod_ten_factorization
#print axioms residual_plus_two_profile
#print axioms residual_shifted_profiles

end Erdos242Egyptian
