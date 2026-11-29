import SeedBudget.RayDecomposition

namespace Erdos1052SeedBudget

open Finset ForestSix

private def pref (p : ℕ → ℕ) (i : ℕ) : ℚ :=
  ∏ j ∈ range (i+1), abundance (p j)

private theorem ray_bounds {Q : Set ℕ} {p : ℕ → ℕ} (ray : DyadicPrimeRay Q p)
    (pr : ∀ i, (p i).Prime) :
    Monotone (pref p) ∧
    (∀ i, ∃ N : ℕ, pref p i * p i = N) ∧
    ∀ i j, pref p j * (1-2/((p (i+1):ℚ)+1)) ≤ pref p i := by
  have pp (i : ℕ) : (1:ℚ) < p i := by exact_mod_cast (pr i).one_lt
  have pos (i : ℕ) : (0:ℚ) < p i := (by decide : (0:ℚ)<1).trans (pp i)
  have fp (i : ℕ) : 0 < pref p i := prod_pos fun j _ => abundance_pos (pr j).two_le
  have step (i : ℕ) : pref p (i+1) = pref p i * (((p (i+1):ℚ)+1)/(p (i+1):ℚ)) := by
    rw [←abundance_eq]
    exact prod_range_succ _ _
  have asc : Monotone (pref p) := monotone_nat_of_le_succ (by
    intro i
    rw [step]
    apply le_mul_of_one_le_right (fp i).le
    rw [le_div_iff₀ (pos _)]
    linarith)
  refine ⟨asc,?_,?_⟩
  · intro i
    induction i with
    | zero =>
      refine ⟨p 0+1,?_⟩
      simp [pref,abundance_eq,(pos 0).ne']
    | succ i ih =>
      obtain ⟨N,h⟩ := ih
      obtain ⟨b,_,edge⟩ := ray.2.2.2 i
      refine ⟨2^b*N,?_⟩
      rw [step,mul_assoc,div_mul_cancel₀ _ (pos _).ne']
      have eq : (p (i+1):ℚ)+1=2^b*(p i:ℚ) := by exact_mod_cast edge
      push_cast
      rw [eq,←h]
      ring
  · let upper := fun j => pref p j * ((p j:ℚ)/((p j:ℚ)-1))
    have estimate (i : ℕ) : upper (i+1) = pref p i * (((p (i+1):ℚ)+1)/((p (i+1):ℚ)-1)) := by
      dsimp [upper]
      rw [step,mul_assoc]
      field_simp [(pos (i+1)).ne',(sub_pos.mpr (pp (i+1))).ne']
    have dec : Antitone upper := antitone_nat_of_succ_le (by
      intro j
      rw [estimate]
      apply mul_le_mul_of_nonneg_left _ (fp j).le
      rw [div_le_div_iff₀ (sub_pos.mpr (pp _)) (sub_pos.mpr (pp _))]
      obtain ⟨b,bo,edge⟩ := ray.2.2.2 j
      have bpos : 1 ≤ b := bo.pos
      have power : 2 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0<2) bpos
      have size : 2*p j ≤ p (j+1)+1 := edge ▸ Nat.mul_le_mul_right _ power
      have hs : 2*(p j:ℚ) ≤ p (j+1)+1 := by exact_mod_cast size
      nlinarith)
    have base (j : ℕ) : pref p j ≤ upper j := by
      apply le_mul_of_one_le_right (fp j).le
      rw [le_div_iff₀ (sub_pos.mpr (pp _))]
      linarith
    intro i j
    have den : (0:ℚ) < p (i+1)+1 := by linarith [pp (i+1)]
    have frac : 1-2/((p (i+1):ℚ)+1) = ((p (i+1):ℚ)-1)/((p (i+1):ℚ)+1) := by
      field_simp
      ring
    rw [frac]
    by_cases small : j ≤ i
    · apply le_trans _ (asc small)
      apply mul_le_of_le_one_right (fp j).le
      rw [div_le_one den]
      linarith
    · have lim := (base j).trans (dec (show i+1 ≤ j by omega))
      rw [estimate,mul_div_assoc',le_div_iff₀ (sub_pos.mpr (pp _))] at lim
      rw [←mul_div_assoc,div_le_iff₀ den]
      linarith only [lim]

/-- Choose a possibly different stopping index on each ray. If the joint
supremum is U/V, at least one next prime is at most 2 h U times the product
of the current terminal primes, where h is the number of rays. -/
theorem joint_ray_next_prime {Q : Set ℕ} (forest : InfiniteResidualForest Q)
    (P : FiniteRayPartition Q) {U V : ℕ} (up : 0 < U) (vp : 0 < V)
    (below : ∀ j, jointRayProduct P j < (U:ℚ)/V)
    (near : ∀ c : ℚ, c < (U:ℚ)/V → ∃ j, c < jointRayProduct P j)
    (k : ℕ → ℕ) : ∃ r ∈ P.starts, P.ray r (k r+1) ≤
      2*P.starts.card*U*(∏ s ∈ P.starts, P.ray s (k s)) := by
  classical
  let D := ∏ r ∈ P.starts, P.ray r (k r)
  let F := ∏ r ∈ P.starts, pref (P.ray r) (k r)
  let h := P.starts.card
  let m := 2*h*U*D+1
  have pr (r : ℕ) (hr : r ∈ P.starts) (i : ℕ) := forest.prime _ ((P.valid r hr).2.1 i)
  have fp (r : ℕ) (hr : r ∈ P.starts) (i : ℕ) : 0 < pref (P.ray r) i :=
    prod_pos fun j _ => abundance_pos (pr r hr j).two_le
  have dp : 0 < D := prod_pos fun r hr => (pr r hr _).pos
  have Fp : 0 < F := prod_pos fun r hr => fp r hr _
  have hp : 2 ≤ h := P.many
  have mp : 2 ≤ m := by
    have z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < h)) up) dp
    dsimp [m]
    omega
  have mQ : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have dQ : (0:ℚ) < D := by exact_mod_cast dp
  have vQ : (0:ℚ) < V := by exact_mod_cast vp
  have bounds (r : ℕ) (hr : r ∈ P.starts) := ray_bounds (P.valid r hr) (pr r hr)
  have less : F < (U:ℚ)/V := by
    apply lt_of_le_of_lt _ (below (P.starts.sup k))
    apply prod_le_prod (fun r hr => (fp r hr _).le)
    exact fun r hr => (bounds r hr).1 (le_sup hr)
  have integral : ∃ N : ℕ, F * D = N := by
    choose num spec using fun r => fun hr : r ∈ P.starts => (bounds r hr).2.1 (k r)
    let g := fun r => if hr : r ∈ P.starts then num r hr else 1
    refine ⟨∏ r ∈ P.starts,g r,?_⟩
    dsimp [F,D]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro r hr
    simpa only [g,dif_pos hr] using spec r hr
  obtain ⟨N,integer⟩ := integral
  have eqF : F=(N:ℚ)/D := (eq_div_iff dQ.ne').mpr integer
  rw [eqF,div_lt_div_iff₀ dQ vQ] at less
  have lt : N*V < U*D := by exact_mod_cast less
  by_contra! bad
  let c : ℚ := 1-2/(m:ℚ)
  have cp : 0 ≤ c := sub_nonneg.mpr ((div_le_one mQ).mpr (by exact_mod_cast mp))
  have bound (j : ℕ) : jointRayProduct P j * c^h ≤ F := by
    change (∏ r ∈ P.starts, pref (P.ray r) j)*_ ≤ _
    rw [show c^h=∏ _r ∈ P.starts,c by simp [h],←prod_mul_distrib]
    apply prod_le_prod (fun r hr => mul_nonneg (fp r hr _).le cp)
    intro r hr
    apply le_trans _ ((bounds r hr).2.2 (k r) j)
    apply mul_le_mul_of_nonneg_left _ (fp r hr _).le
    have grow : m ≤ P.ray r (k r+1) := bad r hr
    have div := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 2) mQ
      (show (m:ℚ) ≤ P.ray r (k r+1)+1 by exact_mod_cast (Nat.le_succ_of_le grow))
    dsimp [c]
    linarith
  have upper : (U:ℚ)/V*c^h ≤ F := by
    by_contra! no
    have cpos : 0 < c^h := lt_of_le_of_ne (pow_nonneg cp _) (by
      intro eq
      rw [←eq,mul_zero] at no
      linarith only [Fp,no])
    obtain ⟨j,hj⟩ := near (F/c^h) ((div_lt_iff₀ cpos).mpr no)
    exact (not_lt_of_ge (bound j)) ((div_lt_iff₀ cpos).mp hj)
  have bern : 1-(h:ℚ)*2/m ≤ c^h := by
    have hb := one_add_mul_le_pow (a := -(2/(m:ℚ))) (by linarith [(sub_nonneg.mp cp)]) h
    simpa only [c,sub_eq_add_neg,mul_neg,mul_div_assoc] using hb
  have uQ : (0:ℚ) ≤ (U:ℚ)/V := by positivity
  have close := (mul_le_mul_of_nonneg_left bern uQ).trans upper
  rw [eqF] at close
  field_simp at close
  have gap : (N:ℚ)*V+1 ≤ (U:ℚ)*D := by exact_mod_cast (show N*V+1 ≤ U*D from lt)
  have gapM := mul_le_mul_of_nonneg_right gap mQ.le
  have mval : (m:ℚ)=2*h*U*D+1 := by dsimp [m]; push_cast; ring
  nlinarith only [gapM,close,mval]

/-- The ray partition furnished by failure of H3 with finitely many
Mersenne vertices satisfies this bound with one fixed integer C for every
asynchronous stopping choice. The only support-dependent factors in C
come from the finite core and the number of rays. -/
theorem recurring_frontier_bound {Q : Set ℕ} (forest : InfiniteResidualForest Q)
    (P : FiniteRayPartition Q) (k : ℕ → ℕ) :
    ∃ r ∈ P.starts, P.ray r (k r+1) ≤
      (2*P.starts.card*(3^14*(∏ q ∈ P.core,q))) * ∏ s ∈ P.starts, P.ray s (k s) := by
  let U := 3^14*(∏ q ∈ P.core,q)
  let V := 2^22*(∏ q ∈ P.core,(q+1))
  have pr (q : ℕ) (hq : q ∈ P.core) := forest.prime q ((P.cover q).mpr (Or.inl hq))
  have dp : 0 < ∏ q ∈ P.core,q := prod_pos fun q hq => (pr q hq).pos
  have np : 0 < ∏ q ∈ P.core,(q+1) := prod_pos fun q _ => Nat.succ_pos q
  have up : 0 < U := Nat.mul_pos (by decide) dp
  have vp : 0 < V := Nat.mul_pos (by decide) np
  have dw : (0:ℚ) < ∏ q ∈ P.core,(q:ℚ) := prod_pos fun q hq => by exact_mod_cast (pr q hq).pos
  have nw : (0:ℚ) < ∏ q ∈ P.core,((q:ℚ)+1) := prod_pos fun q _ => by positivity
  have form : (3^14:ℚ)/2^22/(∏ q ∈ P.core,abundance q)=(U:ℚ)/V := by
    dsimp [U,V]
    push_cast
    simp only [abundance_eq,prod_div_distrib]
    field_simp
    ring
  obtain ⟨_,h,j⟩ := joint_ray_rational_sup forest P
  rw [form] at h j
  exact joint_ray_next_prime forest P up vp h j k

/-- In a recurring support with finitely many Mersenne primes there are
constants C,h,T₀ such that every [T+1,C*T^h] with T≥T₀ meets the support. -/
theorem finite_mersenne_polynomial_gaps {Q E : Set ℕ} (inf : E.Infinite)
    (recur : RecurringSupports Q E) (finite : (MersenneVertices Q).Finite) :
    ∃ C h T₀ : ℕ, 2 ≤ h ∧ ∀ T ≥ T₀, ∃ q ∈ Q, T < q ∧ q ≤ C*T^h := by
  classical
  obtain ⟨P⟩ := finite_ray_partition inf recur finite
  let C := 2*P.starts.card*(3^14*(∏ q ∈ P.core,q))
  refine ⟨C,P.starts.card,P.starts.sup (fun r => P.ray r 0),P.many,?_⟩
  intro T big
  have chooseIndex (r : ℕ) (hr : r ∈ P.starts) :
      ∃ j : ℕ, P.ray r j ≤ T ∧ T < P.ray r (j+1) := by
    have asc := (P.valid r hr).1
    have first : P.ray r 0 ≤ T := (le_sup (f := fun r => P.ray r 0) hr).trans big
    have existsBig : ∃ j, T < P.ray r j := ⟨T+1,asc.id_le _⟩
    let m := Nat.find existsBig
    have top : T < P.ray r m := Nat.find_spec existsBig
    have nz : m ≠ 0 := by rintro eq; rw [eq] at top; omega
    refine ⟨m-1,?_,?_⟩
    · exact le_of_not_gt (Nat.find_min existsBig (show m-1 < m by omega))
    · rwa [show m-1+1=m by omega]
  let k := fun r => if hr : r ∈ P.starts then (chooseIndex r hr).choose else 0
  have atK (r : ℕ) (hr : r ∈ P.starts) : P.ray r (k r) ≤ T ∧ T < P.ray r (k r+1) := by
    simpa only [k,dif_pos hr] using (chooseIndex r hr).choose_spec
  obtain ⟨r,hr,lim⟩ := recurring_frontier_bound (recurring_infinite_forest inf recur) P k
  refine ⟨P.ray r (k r+1),(P.valid r hr).2.1 _,(atK r hr).2,lim.trans ?_⟩
  have prodBound : (∏ s ∈ P.starts,P.ray s (k s)) ≤ T^P.starts.card := by
    simpa using (prod_le_prod' (fun s hs => (atK s hs).1) :
      (∏ s ∈ P.starts,P.ray s (k s)) ≤ ∏ _s ∈ P.starts,T)
  exact Nat.mul_le_mul_left C prodBound

end Erdos1052SeedBudget
