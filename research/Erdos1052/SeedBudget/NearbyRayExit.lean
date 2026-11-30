import SeedBudget.NearbyMersenne
import SeedBudget.PureParent

namespace Erdos1052SeedBudget

open Finset

/-- At the first broken doubling step on a nearby height-two Mersenne
ray, a parent in the free cell supplies a multiplier of at least eight. -/
theorem four_square_nearby_ray_exit {n p w d m : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (op : Odd p) (large : 1023<p) (offset : d≤6)
    (form : padicValNat 2 n=4*p^2)
    (eqn : (2^(4*p)+1)*w=2^((4*p)*p)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0)
    (first : runVertex (4*p+d) 0∈seedComponent n w)
    (missing : runVertex (4*p+d) m∉seedComponent n w) :
    ∃ j<m, runVertex (4*p+d) j∈seedComponent n w ∧
      ∃ r∈seedComponent n w, runVertex (4*p+d) j∣r+1 ∧ 8*runVertex (4*p+d) j≤r+1 := by
  classical
  let S := seedComponent n w
  let V := runVertex (4*p+d)
  obtain ⟨pr,ex,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sub : S⊆residualSupport n := filter_subset _ _
  have odd (q : ℕ) (hq : q∈S) : Odd q :=
    (pr q (sub hq)).odd_of_ne_two (fun e => ex 2 (e ▸ sub hq) (by decide))
  have residue (q : ℕ) (hq : q∈S) : q%3=1 := by
    have no3 : q≠3 := fun e => ex 3 (e ▸ sub hq) (by decide)
    have nd : ¬3∣q := fun h => no3
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q (sub hq))).mp h).symm
    have nd' : ¬3∣q+1 := by
      intro h
      have pos : 0<(q+1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) h
      have bound := single_le_sum (f:=fun t : ℕ => (t+1).factorization 3) (fun _ _ => Nat.zero_le _) hq
      change w.factorization 3+(∑ t∈S,(t+1).factorization 3)=0 at free
      omega
    omega
  have ev : Even (padicValNat 2 n) := ⟨2*p^2, by rw [form]; ring⟩
  have sq := (registered_even_seed hn ev).1
  have expo : padicValNat 2 n=(4*p)*p := by rw [form]; ring
  rw [expo, pow_mul] at sq
  have eq : (2^(4*p)+1)*w=(2^(4*p))^p+1 := by simpa only [pow_mul] using eqn
  have noRoot (j : ℕ) (mem : V j∈S) : ¬V j∣w := by
    intro hit
    have same : V j=runTerm (2^(4*p+d+1)-1) j := by
      have one : 1≤2^(4*p+d) := Nat.one_le_two_pow
      have subEq : 2^(4*p+d)*2-1-1=2*(2^(4*p+d)-1) := by omega
      dsimp [V,runVertex,runTerm]
      rw [pow_succ (n:=4*p+d), subEq, pow_succ (n:=j)]
      ring
    have dv := mixed_square_shifted_run_divides (h:=4) (d:=d) pp op (by decide)
      (pr _ (sub mem)) hit eq sq same
    have cap : 2^(4+d)≤1024 := Nat.pow_le_pow_right (by decide) (by omega : 4+d≤10)
    have low : 2≤2^(4+d) := Nat.le_self_pow (by omega) 2
    have := Nat.le_of_dvd (by omega : 0<2^(4+d)-1) dv
    omega
  let stop : ∃ j, V j∉S := ⟨m,missing⟩
  have next := Nat.find_spec stop
  have upper := Nat.find_min' stop missing
  have positive : 0<Nat.find stop := by
    by_contra! h
    exact next ((show Nat.find stop=0 by omega).symm ▸ first)
  let j := Nat.find stop-1
  have succ : j+1=Nat.find stop := Nat.sub_add_cancel (by omega)
  have current : V j∈S := by
    by_contra absent
    exact (show j<Nat.find stop by omega).not_ge (Nat.find_min' stop absent)
  have out : V (j+1)∉S := by rwa [succ]
  have qd : V j∣∏ t∈S,t := dvd_prod_of_mem id current
  have bal := seed_component_balance hn div
  have hit : V j∣w*(∏ t∈S,(t+1)) := by
    rw [bal]
    exact qd.trans (dvd_mul_left _ _)
  have pd := (pr _ (sub current)).dvd_mul.mp hit
  obtain ⟨r,hr,ed⟩ := ((pr _ (sub current)).prime.dvd_finsetProd_iff (fun t : ℕ => t+1)).mp
    (pd.resolve_left (noRoot j current))
  refine ⟨j,by omega,current,r,hr,ed,?_⟩
  obtain ⟨k,hk⟩ := ed
  by_contra! small
  have k8 : k<8 := by
    by_contra! h
    exact small.not_ge (by rw [hk,mul_comm]; exact Nat.mul_le_mul_left _ h)
  have mr := congrArg (·%3) hk
  rw [Nat.mul_mod,residue _ current] at mr
  obtain ⟨a,ha⟩ := odd r hr
  obtain ⟨b,hb⟩ := odd _ current
  have rr := residue r hr
  have k2 : k=2 := by interval_cases k <;> simp at hk mr <;> omega
  have step : V (j+1)+1=2*V j := by
    dsimp [V,runVertex]
    rw [pow_succ]
    ring
  rw [k2,mul_comm,←step] at hk
  exact out ((show r=V (j+1) by omega) ▸ hr)

private theorem runVertex_square (u : ℕ) :
    runVertex u (u+1)=(2^(u+1)-1)^2 := by
  unfold runVertex
  rw [pow_succ (n:=u+1),pow_succ (n:=u)]
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^u≠0 by positivity)
  rw [ha]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel,
    show (a+1)*2-1=2*a+1 by omega]
  ring

/-- Every sufficiently close Mersenne leaf of the free square cell
must take a non-doubling step before reaching its root. -/
theorem four_square_nearby_leaf_supplier {n p w d : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (op : Odd p) (large : 1023<p) (offset : d≤6)
    (form : padicValNat 2 n=4*p^2)
    (eqn : (2^(4*p)+1)*w=2^((4*p)*p)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0) (leaf : 2^(4*p+d+1)-1∈seedComponent n w) :
    ∃ j<4*p+d+1, runVertex (4*p+d) j∈seedComponent n w ∧
      ∃ r∈seedComponent n w, runVertex (4*p+d) j∣r+1 ∧ 8*runVertex (4*p+d) j≤r+1 := by
  have first : runVertex (4*p+d) 0=2^(4*p+d+1)-1 := by
    have one : 1≤2^(4*p+d) := Nat.one_le_two_pow
    unfold runVertex
    rw [pow_succ (n:=4*p+d)]
    norm_num
    omega
  apply four_square_nearby_ray_exit hn pp op large offset form eqn div free (first.symm ▸ leaf)
  rw [runVertex_square]
  intro h
  have pr := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1
  let q := 2^(4*p+d+1)-1
  have qtwo : 2≤q := (pr q (mem_filter.mp leaf).1).two_le
  have qp : (q^2).Prime := pr _ (mem_filter.mp h).1
  rcases (Nat.dvd_prime qp).mp (dvd_pow_self q (by decide : 2≠0)) with one|square
  · omega
  · nlinarith

/-- In the large height-two square branch the first Mersenne ray
already needs a non-doubling supplier among its first six vertices. -/
theorem four_square_first_ray_supplier_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n p : ℕ} (hn : RegisteredNumber n) (pp : p.Prime) (op : Odd p)
    (large : 63260≤p) (form : padicValNat 2 n=4*p^2) :
    ∃ w, (2^(4*p)+1)*w=2^((4*p)*p)+1 ∧
      ∃ j<6, 0<j ∧ runVertex (4*p) j∈seedComponent n w ∧
        ∃ r∈seedComponent n w, runVertex (4*p) j∣r+1 ∧ 8*runVertex (4*p) j≤r+1 := by
  obtain ⟨w,eq,div,free⟩ := four_large_prime_layer_free closed hn (show Odd (p^2) from op.pow)
    form pp large (i:=1) (by decide) (by simp)
  rw [pow_one] at eq
  have info := pure_layer_info hn (by omega : 3≤4*p) pp.two_le eq div free
  have first : runVertex (4*p) 0=2^(4*p+1)-1 := by
    have one : 1≤2^(4*p) := Nat.one_le_two_pow
    unfold runVertex
    rw [pow_succ (n:=4*p)]
    norm_num
    omega
  have miss : runVertex (4*p) 6∉seedComponent n w := by
    intro mem
    have phase : (4*p)%8=4 := by obtain ⟨k,hk⟩ := op; omega
    have pr := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 _ (mem_filter.mp mem).1
    have hit := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) pr).mp
      (seventh_vertex_factor phase)
    have big := info.2.2.1 _ mem
    have lo : 32≤2^(4*p) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤4*p)
    omega
  have ray :=
    (four_square_nearby_ray_exit (d:=0) hn pp op (by omega) (by decide) form eq div free
      (by simpa only [add_zero,first] using info.2.1) (by simpa only [add_zero] using miss))
  simp only [add_zero] at ray
  obtain ⟨j,jmax,mem,r,hr,edge,far⟩ := ray
  refine ⟨w,eq,j,jmax,?_,mem,r,hr,edge,far⟩
  by_contra! jzero
  have j0 : j=0 := by omega
  subst j
  let s := runVertex (4*p) 0
  let t := runVertex (4*p) 1
  have st : t+1=2*s := by
    dsimp [s,t,runVertex]
    ring
  have next : t=2^(4*p+2)-3 := by
    have pw : 1≤2^(4*p) := Nat.one_le_two_pow
    dsimp [t,runVertex]
    rw [pow_succ (n:=4*p+1),pow_succ (n:=4*p)]
    omega
  have tm : t∈seedComponent n w := next.symm ▸
    pure_layer_parent hn (by omega : 6≤4*p) pp.two_le eq div free
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sm := (mem_filter.mp mem).1
  have sp := pr s sm
  have unique := (residual_edges pr (fun q => ex 3 q (by decide)) bal).2
  have same := unique s sp (fun e => ex 2 (e ▸ sm) (by decide))
    (fun e => ex 3 (e ▸ sm) (by decide)) r (mem_filter.mp hr).1 t (mem_filter.mp tm).1
    edge (st ▸ dvd_mul_left s 2)
  change 8*s≤r+1 at far
  rw [same,st] at far
  have := sp.two_le
  omega

end Erdos1052SeedBudget
