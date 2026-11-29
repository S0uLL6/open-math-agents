import SeedBudget.HalfForest

namespace Erdos1052SeedBudget

open Finset ForestSix
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le two_pow_of_no_odd_prime)

/-- Vertices whose successors have no prime divisor in the remaining support. -/
@[expose] def bottomVertices (V : Finset ℕ) := V.filter (fun p => ∀ q∈V, ¬q∣p+1)

theorem abundance_le_bottom {V : Finset ℕ} (pr : ∀ p∈V,p.Prime) (odd : 2∉V)
    (unique : ∀ q∈V, ∀ p∈V, ∀ r∈V, q∣p+1 → q∣r+1 → p=r) :
    (∏ p∈V,abundance p) ≤ ∏ r∈bottomVertices V,geometric r := by
  classical
  let P := V \ bottomVertices V
  have ps : P⊆V := sdiff_subset
  have child (p : ℕ) (h : p∈P) : ∃ q∈V,q∣p+1 := by
    by_contra! no
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ps h,no⟩)
  choose! g gm gd using child
  have inj : Set.InjOn g (↑P) := by
    intro p pm r rm eq
    exact unique _ (gm p pm) p (ps pm) r (ps rm) (gd p pm) (eq ▸ gd r rm)
  have geom {q : ℕ} (m : q∈V) := (abundance_pos (pr q m).two_le).trans_le (abundance_le_geometric (pr q m).two_le)
  have cancel := cancel_potential ps g gm inj abundance geometric
    (fun q m => (abundance_pos (pr q m).two_le).le) (fun _ h => geom h)
    (fun q h => abundance_le_geometric (pr q h).two_le) (fun p h =>
      geometric_step (pr _ (gm p h)).two_le (two_mul_le (pr _ (gm p h)) (fun e => odd (e ▸ gm p h))
        (pr p (ps h)) (fun e => odd (e ▸ ps h)) (gd p h)))
  have eq : V \ P=bottomVertices V := by
    ext p
    simp only [P,bottomVertices,mem_sdiff,mem_filter]
    tauto
  rwa [eq] at cancel

/-- In a pure component with its distinguished Mersenne vertex removed, at
most one new bottom vertex can use that vertex. All other bottom vertices
are Mersenne primes at least four times as large after adding one. -/
theorem truncated_pure_component {n w s u : ℕ} (hn : RegisteredNumber n)
    (free : componentCost n w=0) (even : Even u) (su : s+1=2^(u+1))
    (sm : s∈seedComponent n w) (above : ∀ q∈seedComponent n w,2^u<q)
    (far : ∀ r∈seedComponent n w, s∣r+1 → 8*s≤r+1) :
    (∏ q∈seedComponent n w,abundance q) ≤ abundance s * geometric (8*s-1) *
      (3*(4*((s:ℚ)+1))/(3*(4*((s:ℚ)+1))-8)) := by
  classical
  let S := seedComponent n w
  let V := S.erase s
  let B := bottomVertices V
  let P := B.filter (fun r => s∣r+1)
  let M := B.filter (fun r => ¬s∣r+1)
  have vs : V⊆S := erase_subset _ _
  have bv : B⊆V := filter_subset _ _
  have ss : S⊆residualSupport n := filter_subset _ _
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨closed,uniq⟩ := residual_edges pr (fun m => abs 3 m (by decide)) bal
  have no2 {p : ℕ} (h : p∈S) : p≠2 := fun e => abs 2 (e ▸ ss h) (by decide)
  have no3 {p : ℕ} (h : p∈S) : p≠3 := fun e => abs 3 (e ▸ ss h) (by decide)
  have tern {q : ℕ} (h : q∈S) : ¬3∣q+1 := by
    intro d
    have pos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) d
    change 0<(q+1).factorization 3 at pos
    have le := single_le_sum (f:=fun r : ℕ => (r+1).factorization 3) (fun _ _ => Nat.zero_le _) h
    change w.factorization 3+(∑ r∈S,(r+1).factorization 3)=0 at free
    omega
  have support : (∏ q∈V,abundance q) ≤ ∏ q∈B,geometric q := abundance_le_bottom
    (fun p m => pr p (ss (vs m))) (fun m => no2 (vs m) rfl)
    (fun q qm p pm r rm => uniq q (pr q (ss (vs qm))) (no2 (vs qm)) (no3 (vs qm)) p (ss (vs pm)) r (ss (vs rm)))
  have has (q : ℕ) (h : q∈M) : ∃ t,q+1=2^t := by
    obtain ⟨bm,ns⟩ := mem_filter.mp h
    obtain ⟨vm,off⟩ := mem_filter.mp bm
    apply two_pow_of_no_odd_prime
    intro r hp n2 rd
    have n3 : r≠3 := by rintro rfl; exact tern (vs vm) rd
    have m := closed r hp n2 n3 q (ss (vs vm)) rd
    have edge := componentRoot_of_edge hn m (ss (vs vm)) rd
    have rs : r∈S := mem_filter.mpr ⟨m,edge.symm ▸ (mem_filter.mp (vs vm)).2⟩
    have diff : r≠s := fun e => ns (e ▸ rd)
    exact off r (mem_erase.mpr ⟨diff,rs⟩) rd
  have oddPow (q : ℕ) (h : q∈M) (t : ℕ) (eq : q+1=2^t) : Odd t :=
    leaf_odd hn (ss (vs (bv (mem_filter.mp h).1))) eq
  have powjump {i j : ℕ} (h : i+2≤j) : 4*2^i≤2^j := by
    have t := Nat.pow_le_pow_right (by decide : 0<2) h
    rw [pow_add] at t
    omega
  have mcap := sparse_four M (4*(s+1)) (by omega) (by
    intro r h
    obtain ⟨t,eq⟩ := has r h
    have vm := bv (mem_filter.mp h).1
    have big := above r (vs vm)
    have lt : u<t := by by_contra! neg; have := Nat.pow_le_pow_right (by decide : 0<2) neg; omega
    have ne : t≠u+1 := by intro e; rw [e,←su] at eq; exact (mem_erase.mp vm).1 (by omega)
    obtain ⟨a,eu⟩ := even
    obtain ⟨b,et⟩ := oddPow r h t eq
    rw [eq,su]
    exact powjump (by omega)) (by
    intro r hr q hq lt
    obtain ⟨t,rt⟩ := has r hr
    obtain ⟨k,qk⟩ := has q hq
    have tk : t<k := by by_contra! le; have := Nat.pow_le_pow_right (by decide : 0<2) le; omega
    obtain ⟨a,ea⟩ := oddPow r hr t rt
    obtain ⟨b,eb⟩ := oddPow q hq k qk
    rw [rt,qk]
    exact powjump (by omega))
  have spr := (pr s (ss sm)).two_le
  have pcard : P.card≤1 := card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨aa,da⟩ := mem_filter.mp ha
    obtain ⟨bb,db⟩ := mem_filter.mp hb
    exact uniq s (pr s (ss sm)) (no2 sm) (no3 sm) a (ss (vs (bv aa))) b (ss (vs (bv bb))) da db)
  have pos {q : ℕ} (qs : 2≤q) : 0<geometric q := (abundance_pos qs).trans_le (abundance_le_geometric qs)
  have pcap : (∏ r∈P,geometric r)≤geometric (8*s-1) := by
    rcases P.eq_empty_or_nonempty with e|ne
    · rw [e,prod_empty]
      unfold geometric
      have gt : (1:ℚ)<(8*s-1:ℕ) := by exact_mod_cast (by omega : 1<8*s-1)
      rw [le_div_iff₀ (by linarith)]
      linarith
    · obtain ⟨r,eq⟩ := card_eq_one.mp (show P.card=1 by have := card_pos.mpr ne; omega)
      have rm : r∈P := eq ▸ mem_singleton_self _
      obtain ⟨rb,rd⟩ := mem_filter.mp rm
      have le := far r (vs (bv rb)) rd
      rw [eq,prod_singleton]
      exact geometric_anti (by omega) (by omega)
  have part : (∏ q∈P,geometric q)*(∏ q∈M,geometric q)=∏ q∈B,geometric q :=
    prod_filter_mul_prod_filter_not B (fun r => s∣r+1) geometric
  have nneg : 0≤∏ q∈M,geometric q := prod_nonneg fun q h => (pos (pr q (ss (vs (bv (mem_filter.mp h).1)))).two_le).le
  have combined := mul_le_mul pcap mcap nneg (pos (by omega : 2≤8*s-1)).le
  rw [part] at combined
  push_cast at combined
  rw [←mul_prod_erase S abundance sm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (support.trans combined) (abundance_pos spr).le

end Erdos1052SeedBudget
