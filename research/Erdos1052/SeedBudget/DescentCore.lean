import SeedBudget.RawRegistration

namespace Erdos1052SeedBudget

open Finset

/-- The two shapes admitting a one-prime descent. -/
@[expose] def singlePrimeStep (a : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ (2^a+1=q ∨ 2^a+1=3*q)

private theorem age {n : ℕ} (hn : RegisteredNumber n) : 22≤padicValNat 2 n := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have h := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  omega

private theorem large_factors_prevent_step {a d e : ℕ} (dl : 4≤d) (el : 4≤e)
    (prod : 2^a+1=d*e) : ¬singlePrimeStep a := by
  rintro ⟨q,pr,eq⟩
  have witness : ∃ h : ℕ, 0<h ∧ h≤3 ∧ d*e=h*q := by
    rcases eq with eq|eq
    · exact ⟨1,by decide,by decide,by simpa [←prod] using eq⟩
    · exact ⟨3,by decide,by decide,prod.symm.trans eq⟩
  obtain ⟨h,_,le,eq⟩ := witness
  have hit : q∣d*e := eq ▸ dvd_mul_left _ _
  rcases pr.dvd_mul.mp hit with ⟨k,hk⟩|⟨k,hk⟩
  · have small : k*e=h := Nat.eq_of_mul_eq_mul_left pr.pos (by rw [hk] at eq; simpa [mul_assoc,mul_comm h q] using eq)
    have pos : 0<k := by
      by_contra! bad
      have z : k=0 := by omega
      rw [z,mul_zero] at hk
      omega
    have := Nat.le_mul_of_pos_left e pos
    omega
  · have small : k*d=h := Nat.eq_of_mul_eq_mul_left pr.pos (by rw [hk] at eq; calc
      q*(k*d)=d*(q*k) := by ring
      _ = h*q := eq
      _ = q*h := mul_comm _ _)
    have pos : 0<k := by
      by_contra! bad
      have z : k=0 := by omega
      rw [z,mul_zero] at hk
      omega
    have := Nat.le_mul_of_pos_left d pos
    omega

theorem no_single_step_at_multiple_three {a : ℕ} (large : 9≤a) (div : 3∣a) :
    ¬singlePrimeStep a := by
  obtain ⟨u,rfl⟩ := div
  have u3 : 3≤u := by omega
  let x := 2^u
  have big : 8≤x := Nat.pow_le_pow_right (by decide : 0<2) u3
  have sub : x≤x^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  apply large_factors_prevent_step (d:=x+1) (e:=x^2-x+1) (by omega)
  · have growth : 2*x≤x^2 := by rw [pow_two,mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [mul_comm 3,pow_mul]
    change x^3+1=_
    zify [sub]
    ring

private theorem step_registered {n : ℕ} (hn : RegisteredNumber n) (step : singlePrimeStep (padicValNat 2 n)) :
    ∃ m, RegisteredNumber m ∧ Odd (padicValNat 2 m) ∧
      padicValNat 2 n=padicValNat 2 m+(if Odd (padicValNat 2 n) then 2 else 1) := by
  let a := padicValNat 2 n
  have min : 22≤a := age hn
  have zbig : 16≤2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤a)
  obtain ⟨q,qp,shape⟩ := step
  change 2^a+1=q ∨ 2^a+1=3*q at shape
  have qbig : 3<q := by rcases shape with h|h <;> omega
  by_cases odd : Odd a
  · have div : 3∣2^a+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 odd
    have eq : 2^a+1=3*q := shape.resolve_left (fun h =>
      (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (h ▸ div) |> (by omega : 3=q → False))
    let b := a-2
    have form : padicValNat 2 n=b+2 := by change a=b+2; dsimp [b]; omega
    obtain ⟨m,_,bm,perf,rep,exp⟩ := descend_fermat_or_wagstaff hn form (by dsimp [b]; omega) qp
      (by omega) (by omega) (Or.inr ⟨rfl,by simpa only [←form] using eq⟩)
    refine ⟨m,registered_of_unitary perf rep exp,?_,?_⟩
    · rw [bm]
      obtain ⟨j,h⟩ := odd
      exact ⟨j-1,by dsimp [b]; omega⟩
    · change a=padicValNat 2 m+(if Odd a then 2 else 1)
      rw [if_pos odd,bm]; exact form
  · have even := Nat.not_odd_iff_even.mp odd
    have no := (registered_even_seed hn even).2
    have eq : 2^a+1=q := shape.resolve_right (fun h => no (h ▸ dvd_mul_right 3 q))
    let b := a-1
    have form : padicValNat 2 n=b+1 := by change a=b+1; dsimp [b]; omega
    obtain ⟨m,_,bm,perf,rep,exp⟩ := descend_fermat_or_wagstaff hn form (by dsimp [b]; omega) qp
      (by omega) (by omega) (Or.inl ⟨rfl,by simpa only [←form] using eq⟩)
    refine ⟨m,registered_of_unitary perf rep exp,?_,?_⟩
    · rw [bm]
      obtain ⟨j,h⟩ := even
      exact ⟨j-1,by dsimp [b]; omega⟩
    · change a=padicValNat 2 m+(if Odd a then 2 else 1)
      rw [if_neg odd,bm]; exact form

private theorem odd_descent_core {n : ℕ} (hn : RegisteredNumber n) (odd : Odd (padicValNat 2 n)) :
    ∃ m, RegisteredNumber m ∧ ¬singlePrimeStep (padicValNat 2 m) ∧
      padicValNat 2 m≤padicValNat 2 n ∧ padicValNat 2 n≤padicValNat 2 m+4 := by
  by_cases h : singlePrimeStep (padicValNat 2 n)
  · obtain ⟨v,hv,ov,eq⟩ := step_registered hn h
    rw [if_pos odd] at eq
    by_cases k : singlePrimeStep (padicValNat 2 v)
    · obtain ⟨w,hw,_,ew⟩ := step_registered hv k
      rw [if_pos ov] at ew
      have never : ¬singlePrimeStep (padicValNat 2 w) := by
        intro last
        have a := age hn
        have b := age hv
        have c := age hw
        have three : 3∣padicValNat 2 n ∨ 3∣padicValNat 2 v ∨ 3∣padicValNat 2 w := by omega
        rcases three with t|t|t
        · exact no_single_step_at_multiple_three (by omega) t h
        · exact no_single_step_at_multiple_three (by omega) t k
        · exact no_single_step_at_multiple_three (by omega) t last
      exact ⟨w,hw,never,by omega,by omega⟩
    · exact ⟨v,hv,k,by omega,by omega⟩
  · exact ⟨n,hn,h,le_rfl,by omega⟩

/-- A prime seed or three times a prime can account for at most five
additional units in the exponent, measured from a registered number whose
seed has neither form. -/
theorem registered_descent_core {n : ℕ} (hn : RegisteredNumber n) :
    ∃ m, RegisteredNumber m ∧ ¬singlePrimeStep (padicValNat 2 m) ∧
      padicValNat 2 m≤padicValNat 2 n ∧ padicValNat 2 n≤padicValNat 2 m+5 := by
  by_cases odd : Odd (padicValNat 2 n)
  · obtain ⟨m,hm,stop,le,gap⟩ := odd_descent_core hn odd
    exact ⟨m,hm,stop,le,by omega⟩
  by_cases h : singlePrimeStep (padicValNat 2 n)
  · obtain ⟨v,hv,ov,eq⟩ := step_registered hn h
    rw [if_neg odd] at eq
    obtain ⟨m,hm,stop,le,gap⟩ := odd_descent_core hv ov
    exact ⟨m,hm,stop,by omega,by omega⟩
  · exact ⟨n,hn,h,le_rfl,by omega⟩

theorem exact_H3_iff_descent_core :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ B : ℕ, ∀ n, RegisteredNumber n → ¬singlePrimeStep (padicValNat 2 n) →
        padicValNat 2 n≤B := by
  rw [exact_H3_iff_registered_bound]
  constructor
  · rintro ⟨A,h⟩; exact ⟨A,fun n hn _ => h n hn⟩
  · rintro ⟨B,h⟩
    refine ⟨B+5,fun n hn => ?_⟩
    obtain ⟨m,hm,stop,_,gap⟩ := registered_descent_core hn
    exact gap.trans (Nat.add_le_add_right (h m hm stop) 5)

end Erdos1052SeedBudget
