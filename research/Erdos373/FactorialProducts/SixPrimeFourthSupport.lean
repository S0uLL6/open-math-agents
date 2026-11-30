module

public import ExceptionalDyadic

public section

namespace Erdos373FourthSupport

open Finset Erdos373PrimePowerNeighbors Erdos373FactorialWeight

@[expose] def support : Finset ℕ := {5,7,11,13,17,23}

private def candidates : List ℕ := [2,5,7,14,15,17,23,25,28]

private def modulus : ℕ := 2^18*3^9

private def part (a : ℕ) := supportPart support a.factorial

private def smallPart (a : ℕ) := ∏ p ∈ support, shortWeight a p

private theorem primes : ∀ p ∈ support, p.Prime ∧ 5 ≤ p := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem small_cert : ∀ a : Fin 180, 2 ≤ a.val → a.val ≠ 26 →
    7*(smallPart a)^2 ≤ 5*a.val.factorial ∧
      (a.val ∉ candidates → 5*(smallPart a)^2 ≤ a.val.factorial) := by decide

set_option maxRecDepth 4096 in
private theorem large_factorial (a : ℕ) (ha : 180 ≤ a) :
    5*64^a ≤ a.factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    rw [pow_succ,Nat.factorial_succ,←Nat.mul_assoc,Nat.mul_comm (a+1)]
    exact Nat.mul_le_mul ih (by omega)

private theorem part_small {a : ℕ} (ha : a<180) : part a = smallPart a :=
  small_part_eq ha support primes

private theorem all_bounds {a : ℕ} (ha : 2 ≤ a) (hne : a ≠ 26) :
    7*(part a)^2 ≤ 5*a.factorial ∧ (a ∉ candidates → 5*(part a)^2 ≤ a.factorial) := by
  by_cases hs : a<180
  · rw [part_small hs]
    exact small_cert ⟨a,hs⟩ ha hne
  · have h := Erdos373ExceptionalDyadic.eighth_bound
      (by decide : support ∈ exceptionalSupports) (by omega : 0<a)
    change (part a)^8 ≤ 2^(18*a) at h
    have large : (part a)^2 ≤ 64^a := by
      -- The eighth-power bound is even stronger than the required 64^a.
      have he : (64^a)^4 = 2^(24*a) := by
        rw [show (64:ℕ)=2^6 by decide, ←pow_mul, ←pow_mul]
        congr 1
        omega
      apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
      rw [he,←pow_mul]
      exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h5 := (Nat.mul_le_mul_left 5 large).trans (large_factorial a (by omega))
    exact ⟨by omega,fun _ => h5⟩

private theorem rev_bound : 3*(part 26)^2 ≤ 14*Nat.factorial 26 := by
  rw [part_small (by decide)]
  decide

private theorem absolute_weight {a : ℕ} (ha : 2 ≤ a) (hne : a ≠ 26) :
    (part a)^2 ≤ a.factorial := by have := (all_bounds ha hne).1; omega

private def avoids : ℕ → ℕ → Bool
  | 0,r => !(r == 1 || r == modulus-1)
  | k+1,r => !(r == 1 || r == modulus-1) &&
      candidates.all (fun a => avoids k ((r*smallPart a)%modulus))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem certificate : avoids 4 (smallPart 26 % modulus) = true := by decide

private theorem sound (t : List ℕ) {k r : ℕ} (hlen : t.length ≤ k)
    (hin : ∀ a ∈ t,a ∈ candidates) (hr : r<modulus) (h : avoids k r = true) :
    (r*(t.map smallPart).prod)%modulus ≠ 1 ∧
      (r*(t.map smallPart).prod)%modulus ≠ modulus-1 := by
  induction k generalizing r t with
  | zero =>
    have ht : t=[] := List.length_eq_zero_iff.mp (by omega)
    subst t
    simpa [avoids,Nat.mod_eq_of_lt hr] using h
  | succ k ih =>
    simp only [avoids,Bool.and_eq_true] at h
    rcases t with _ | ⟨a,t⟩
    · simpa [Nat.mod_eq_of_lt hr] using h.1
    · have ha := List.all_eq_true.mp h.2 a (hin a List.mem_cons_self)
      have ht : t.length ≤ k := by simp at hlen; omega
      have aux := ih t ht (fun b hb => hin b (List.mem_cons_of_mem _ hb))
        (Nat.mod_lt _ (by decide)) ha
      have he := (Nat.mod_modEq (r*smallPart a) modulus).mul
        (Nat.ModEq.refl ((t.map smallPart).prod) (n:=modulus))
      change _ % modulus = _ % modulus at he
      rw [he] at aux
      simpa [Nat.mul_assoc] using aux

private theorem sideValue {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : x.primeFactors = support) (hc : x.Coprime y) : supportPart support (x*y) = x := by
  rw [←hs]
  exact Erdos373ExceptionalDyadic.supportPart_eq hx hy hc

private theorem adjacent_signs {x y : ℕ} (hadj : x+1=y ∨ y+1=x) (hd : modulus ∣ y) :
    x%modulus=1 ∨ x%modulus=modulus-1 := by
  have hm := Nat.mod_eq_zero_of_dvd hd
  rcases hadj with h|h
  · right
    have hrem := Nat.mod_lt x (by decide : 0<modulus)
    have he : (x%modulus+1)%modulus=0 := by
      rw [Nat.mod_add_mod,h,hm]
    by_cases small : x%modulus+1<modulus
    · rw [Nat.mod_eq_of_lt small] at he
      omega
    · omega
  · left
    rw [←h,Nat.add_mod,hm]
    decide

private theorem modulus_coprime {x : ℕ} (hx : x ≠ 0) (hs : x.primeFactors=support) :
    modulus.Coprime x := by
  by_contra hn
  obtain ⟨p,hp,hd,xp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,xp,hx⟩
  rw [hs] at hmem
  exact (by decide : ∀ p ∈ support, ¬p ∣ modulus) p hmem hd

private theorem product_bound (C D : ℕ) (t : List ℕ)
    (h : ∀ a ∈ t, C*(part a)^2 ≤ D*a.factorial) :
    C^t.length*(supportPart support (t.map Nat.factorial).prod)^2 ≤
      D^t.length*(t.map Nat.factorial).prod := by
  induction t with
  | nil => simp [supportPart]
  | cons a t ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    rw [supportPart_mul (fun p hp => (primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos t).ne',mul_pow]
    convert Nat.mul_le_mul head tail using 1 <;> (try unfold part) <;> ring

private theorem mapped_parts (t : List ℕ) (h : ∀ a ∈ t, a<180) :
    supportPart support (t.map Nat.factorial).prod = (t.map smallPart).prod := by
  induction t with
  | nil => simp [supportPart]
  | cons a t ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [supportPart_mul (fun p hp => (primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos t).ne']
    change part a * _ = _
    rw [part_small (h a List.mem_cons_self),ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

set_option maxHeartbeats 1200000 in
/-- The fourth exceptional support needs at least two copies of 26!. -/
theorem twice_twenty_six {x y : ℕ} (hx : 99<x) (hadj : x+1=y ∨ y+1=x)
    (hs : x.primeFactors=support) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l, 2≤a) (hm : x*y=(l.map Nat.factorial).prod) :
    2 ≤ l.count 26 := by
  have hy : y ≠ 0 := by omega
  have hsx := sideValue (by omega : x ≠ 0) hy hs hc
  have hshort : 14*(x*y) < 15*x^2 := by
    have h := (Nat.mul_lt_mul_left (by omega : 0<x)).mpr (show 14*y < 15*x by omega)
    convert h using 1 <;> ring
  have hocc : 26 ∈ l := by
    by_contra! hn
    have hwt := product_bound 7 5 l fun a h =>
      (all_bounds (ha a h) (fun e => hn (e ▸ h))).1
    rw [←hm,hsx] at hwt
    cases l with
    | nil => simp at hm; omega
    | cons a t =>
      simp only [List.length_cons,pow_succ] at hwt
      have hpow := Nat.pow_le_pow_left (by decide : 5≤7) t.length
      have hb : (5^t.length)*(7*x^2) ≤ (5^t.length)*(5*(x*y)) := calc
        _ ≤ (7^t.length)*(7*x^2) := Nat.mul_le_mul_right _ hpow
        _ = 7^t.length*7*x^2 := by ring
        _ ≤ _ := by convert hwt using 1 <;> ring
      have hge := Nat.le_of_mul_le_mul_left hb (pow_pos (by decide) _)
      have hlt : 5*(x*y) < 7*x^2 := by
        have h := (Nat.mul_lt_mul_left (by omega : 0<x)).mpr (show 5*y < 7*x by omega)
        convert h using 1 <;> ring
      exact hlt.not_ge hge
  by_contra! hcount
  let t := l.erase 26
  have hperm : l.Perm (26::t) := List.perm_cons_erase hocc
  have htc : 26 ∉ t := by
    intro h
    have := List.count_pos_iff.mpr h
    rw [List.count_erase_self] at this
    omega
  have hta (a : ℕ) (hm : a∈t) : 2≤a := ha a (by
    have hh := hperm.mem_iff.mpr (List.mem_cons_of_mem 26 hm);exact hh)
  have hmt : x*y=Nat.factorial 26*(t.map Nat.factorial).prod :=
    hm.trans (hperm.map Nat.factorial).prod_eq
  have hu : x = part 26*supportPart support (t.map Nat.factorial).prod := by
    rw [←hsx,hmt,supportPart_mul (fun p hp => (primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos t).ne']
    rfl
  have hrest (a : ℕ) (ham : a∈t) : a ≠ 26 := fun e => htc (e ▸ ham)
  -- The next two bounds reduce the remainder after the single 26! to the finite certificate.
  have hl : t.length ≤ 4 := by
    by_contra! hlarge
    have hrestWeight := product_bound 7 5 t fun a h => (all_bounds (hta a h) (hrest a h)).1
    have he := Nat.mul_le_mul rev_bound hrestWeight
    have hw : (3*7^t.length)*x^2 ≤ (14*5^t.length)*(x*y) := by
      rw [hmt,hu,mul_pow]
      convert he using 1 <;> first | rfl | ring
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 5≤t.length by omega)
    have hp : 15*5^t.length ≤ 3*7^t.length := by
      rw [hk,pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    have he := (Nat.mul_le_mul_right (x^2) hp).trans hw
    have hkey : 5^t.length*(15*x^2) ≤ 5^t.length*(14*(x*y)) := by
      convert he using 1 <;> first | rfl | ring
    exact hshort.not_ge (Nat.le_of_mul_le_mul_left hkey (pow_pos (by decide) _))
  have hin : ∀ a ∈ t,a∈candidates := by
    intro a hat
    by_contra hn
    let u := t.erase a
    have hep : t.Perm (a::u) := List.perm_cons_erase hat
    have rest (b : ℕ) (hb : b∈u) : b∈t :=
      hep.mem_iff.mpr (List.mem_cons_of_mem _ hb)
    have hrem : (supportPart support (u.map Nat.factorial).prod)^2 ≤ (u.map Nat.factorial).prod := by
      simpa using product_bound 1 1 u (fun b hb => by
        simpa using absolute_weight (hta b (rest b hb)) (hrest b (rest b hb)))
    have haub := (all_bounds (hta a hat) (hrest a hat)).2 hn
    have hpm : (t.map Nat.factorial).prod = a.factorial*(u.map Nat.factorial).prod :=
      (hep.map Nat.factorial).prod_eq
    have hsu : x=part 26*(part a*supportPart support (u.map Nat.factorial).prod) := by
      rw [hu,hpm,supportPart_mul (fun p hp => (primes p hp).1)
        (Nat.factorial_ne_zero _) (factorialProduct_pos u).ne']
      rfl
    have hsum := Nat.mul_le_mul rev_bound (Nat.mul_le_mul haub hrem)
    apply hshort.not_ge
    rw [hmt,hpm,hsu]
    calc _ = 3*(part 26)^2*(5*(part a)^2*(supportPart support (u.map Nat.factorial).prod)^2) := by ring
         _ ≤ _ := hsum
         _ = _ := by ring
  have hu' : x=smallPart 26*(t.map smallPart).prod := by
    rw [hu,part_small (by decide),mapped_parts t]
    intro a hat
    have hh := hin a hat
    simp [candidates] at hh
    omega
  have hydiv := (modulus_coprime (by omega) hs).dvd_of_dvd_mul_left
    (hmt ▸ (dvd_mul_of_dvd_left (by decide : modulus∣Nat.factorial 26) _))
  have hfalse := sound t hl hin (Nat.mod_lt _ (by decide)) certificate
  have hres := (Nat.mod_modEq (smallPart 26) modulus).mul
    (Nat.ModEq.refl ((t.map smallPart).prod) (n:=modulus))
  change _ % modulus = _ % modulus at hres
  rw [hres,←hu'] at hfalse
  exact (adjacent_signs hadj hydiv).elim hfalse.1 hfalse.2

/-- The fourth exceptional support is excluded by the smooth-neighbor bound
already used for the first two supports. -/
theorem exclude_fourth_support
    (hclass : ∀ n : ℕ, 10000000 < n → (∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p < 101) →
      n ≤ 9591468737351909376)
    {x y : ℕ} (hx : 99<x) (hadj : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (hs : x.primeFactors = support)
    (l : List ℕ) (ha : ∀ a ∈ l, 2≤a) (hm : x*y=(l.map Nat.factorial).prod) : False := by
  let n := max x y
  have hbig : y ≤ n := Nat.le_max_right _ _
  have htwo := twice_twenty_six hx hadj hs hc l ha hm
  have hmem : 26 ∈ l := List.count_pos_iff.mp (by omega)
  have hmem' : 26 ∈ l.erase 26 := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
  have hperm : l.Perm (26::26::(l.erase 26).erase 26) :=
    (List.perm_cons_erase hmem).trans ((List.perm_cons_erase hmem').cons 26)
  have hsplit : x*y=Nat.factorial 26*(Nat.factorial 26*(((l.erase 26).erase 26).map Nat.factorial).prod) :=
    hm.trans ((hperm.map Nat.factorial).prod_eq)
  have hmod : modulus^2 ∣ x*y := by
    rw [hsplit,pow_two,←Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (by decide) (by decide)) _
  have hmod' : modulus^2 ∣ y :=
    ((modulus_coprime (by omega) hs).pow_left 2).dvd_of_dvd_mul_left hmod
  have hlarge := Nat.le_of_dvd (by omega : 0<y) hmod'
  have hconst : 9591468737351909376 < modulus^2 := by decide
  have he : n*(n-1)=x*y := by
    rcases hadj with h | h
    · subst y
      simp [n,Nat.mul_comm]
    · subst x
      simp [n]
  have hcert : x.primeFactors ∈ Erdos373ExceptionalDyadic.certifiedSupports := hs ▸ (by decide)
  have hcap := hclass n (by omega) fun p hp hd => by
    rw [he,hm] at hd
    obtain ⟨a,hal,hle⟩ := Erdos373ExceptionalDyadic.prime_appears hp l hd
    have := Erdos373ExceptionalDyadic.index_lt_sixty (by omega) hadj hc hcert l ha hm hal
    omega
  omega

end Erdos373FourthSupport
