import SeedBudget.Components

namespace Erdos1052SeedBudget

open Finset ForestSix

private theorem ternary_table :
    ∀ c : Fin 15, ∀ k : Fin 24,
      32*2^k.val ≤ 33*3^c.val →
      32*3^c.val*2^22 < 33*2^k.val*3^14 →
      (c.val,k.val) ∈ ({(0,0),(2,3),(7,11),(12,19),(14,22)} : Finset (ℕ×ℕ)) := by
  decide +kernel

/-- The 3-adic cost of a component union whose root product lies within
a factor 33/32 of a power of two has only five possibilities. -/
theorem component_near_power {n d m : ℕ} (hn : RegisteredNumber n)
    (div : d∣2^(padicValNat 2 n)+1) (lo : 32*2^m ≤ 33*d) (hi : 32*d ≤ 33*2^m) :
    ∃ b k : ℕ, b+k=m ∧ d≤2^b*3^(componentCost n d) ∧
      (componentCost n d,k) ∈ ({(0,0),(2,3),(7,11),(12,19),(14,22)} : Finset (ℕ×ℕ)) := by
  let c := componentCost n d
  have cap : c≤14 := componentCost_le hn div
  obtain ⟨b,low,top⟩ := component_bounds hn div
  change d≤2^b*3^c at low
  change 2^b*3^c*2^22<d*3^14 at top
  have hi' : 32*(2^b*3^c)*2^22 < 33*2^m*3^14 := by
    calc
      _ = 32*(2^b*3^c*2^22) := by ring
      _ < 32*(d*3^14) := Nat.mul_lt_mul_of_pos_left top (by decide)
      _ = (32*d)*3^14 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  have bm : b≤m := by
    by_contra! bad
    have lb := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤b by omega)
    rw [pow_succ] at lb
    have embed : 2^b ≤ 2^b*3^c := Nat.le_mul_of_pos_right _ (by positivity)
    have := Nat.two_pow_pos m
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le bm
  have l : 2^b*(32*2^k) ≤ 2^b*(33*3^c) := by
    calc
      _ = 32*2^m := by rw [hk,pow_add]; ring
      _ ≤ 33*d := lo
      _ ≤ 33*(2^b*3^c) := Nat.mul_le_mul_left _ low
      _ = _ := by ring
  have r : 2^b*(32*3^c*2^22) < 2^b*(33*2^k*3^14) := by
    calc
      _ = 32*(2^b*3^c)*2^22 := by ring
      _ < 33*2^m*3^14 := hi'
      _ = _ := by rw [hk,pow_add]; ring
  have l' := Nat.le_of_mul_le_mul_left l (Nat.two_pow_pos b)
  have r' := Nat.lt_of_mul_lt_mul_left r
  have kc : k<24 := by
    by_contra! bad
    have p := Nat.pow_le_pow_right (by decide : 0<2) bad
    have t := Nat.pow_le_pow_right (by decide : 0<3) cap
    omega
  exact ⟨b,k,hk.symm,low,ternary_table ⟨c,by omega⟩ ⟨k,kc⟩ l' r'⟩

theorem subseed_cost {n u : ℕ} (hn : RegisteredNumber n) (u5 : 5≤u)
    (div : 2^u+1∣2^(padicValNat 2 n)+1) :
    componentCost n (2^u+1) ∈ ({2,7,12,14}:Finset ℕ) := by
  have big := Nat.pow_le_pow_right (by decide : 0<2) u5
  obtain ⟨b,k,sum,low,table⟩ := component_near_power hn div
    (by omega : 32*2^u≤33*(2^u+1)) (by omega)
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at table ⊢
  rcases table with ⟨z,rfl⟩|h|h|h|h
  · rw [z,pow_zero,mul_one] at low
    simp only [Nat.add_zero] at sum
    rw [sum] at low
    omega
  all_goals tauto

private theorem quotient_window {u p w : ℕ} (u5 : 5≤u) (p1 : 1≤p)
    (eq : (2^u+1)*w=2^(u*p)+1) :
    32*2^(u*(p-1)) ≤ 33*w ∧ w≤2^(u*(p-1)) := by
  let x := 2^u
  let y := 2^(u*(p-1))
  have xx : 32≤x := Nat.pow_le_pow_right (by decide : 0<2) u5
  have yy : 1≤y := Nat.one_le_two_pow
  have ex : u*p=u+u*(p-1) := by
    calc
      _ = u*(1+(p-1)) := by congr 1; omega
      _ = _ := by ring
  rw [ex,pow_add] at eq
  change (x+1)*w=x*y+1 at eq
  change 32*y≤33*w ∧ w≤y
  have wh : w≤y := by nlinarith [Nat.mul_le_mul_left x (show y≤y+1 by omega)]
  refine ⟨?_,wh⟩
  have diff := Nat.mul_le_mul_right (y-w) xx
  have back : x*(y-w)=x*y-x*w := Nat.mul_sub _ _ _
  have back2 : 32*(y-w)=32*y-32*w := Nat.mul_sub _ _ _
  rw [back,back2] at diff
  rw [Nat.add_mul,one_mul] at eq
  have := Nat.mul_le_mul_left x wh
  omega

theorem layer_costs {n u p w : ℕ} (hn : RegisteredNumber n) (u5 : 5≤u) (p1 : 1≤p)
    (eq : (2^u+1)*w=2^(u*p)+1) (div : 2^(u*p)+1∣2^(padicValNat 2 n)+1) :
    componentCost n w=0 ∨ componentCost n (2^(u*p)+1)=14 := by
  have both : (2^u+1)*w∣2^(padicValNat 2 n)+1 := eq ▸ div
  have sd := (dvd_mul_right (2^u+1) w).trans both
  have wd := (dvd_mul_left w (2^u+1)).trans both
  obtain ⟨lo,hi⟩ := quotient_window u5 p1 eq
  have h := component_near_power hn wd lo (by omega)
  obtain ⟨_,_,_,_,table⟩ := h
  have small := subseed_cost hn u5 sd
  have large := subseed_cost hn (u5.trans (Nat.le_mul_of_pos_right u p1)) div
  have add := componentCost_mul hn both
  rw [eq] at add
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at table small large
  omega

end Erdos1052SeedBudget
