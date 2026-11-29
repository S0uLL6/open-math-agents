import SeedBudget.LimitForest
import Mathlib.Data.Fintype.Pigeonhole

namespace Erdos1052SeedBudget

open Finset ForestSix

/-- Each interval (D,2D] contains at most one dyadic multiple of a fixed
positive integer. This determines the next shift from the integer remainder. -/
private theorem unique_shift {x D b c : ℕ} (bl : D < 2^b*x) (bu : 2^b*x ≤ 2*D)
    (cl : D < 2^c*x) (cu : 2^c*x ≤ 2*D) : b=c := by
  have order (i j : ℕ) (h : i < j) : 2*(2^i*x) ≤ 2^j*x := by
    have v := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega))
    simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using v
  rcases lt_trichotomy b c with lt|eq|gt
  · have := order b c lt
    omega
  · exact eq
  · have := order c b gt
    omega

/-- An infinite strictly increasing chain of odd primes cannot follow
q(i+1)+1=2^b(i) q(i) with an eventually periodic sequence of shifts. -/
theorem no_periodic_prime_ray {p b : ℕ → ℕ} (prime : ∀ i, (p i).Prime) (odd : ∀ i, p i ≠ 2)
    (grows : StrictMono p) (edge : ∀ i, p (i+1)+1=2^(b i)*p i)
    {i t : ℕ} (period : 0<t) (repeats : ∀ k, b (i+k)=b (i+(k+t))) : False := by
  let r := p i
  have : Fact r.Prime := ⟨prime i⟩
  have two : (2:ZMod r) ≠ 0 := by
    intro zero
    have div := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using zero)
    exact odd i ((Nat.prime_dvd_prime_iff_eq (prime i) Nat.prime_two).mp div)
  have multi (n k : ℕ) : b (i+k)=b (i+(k+n*t)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul]
      simpa only [Nat.add_assoc] using ih.trans (repeats (k+n*t))
  let f := fun k : ℕ => (p (i+k*t) : ZMod r)
  obtain ⟨m,n,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have coll : ∃ m n, m < n ∧ f m=f n := by
    rcases lt_or_gt_of_ne ne with mn|nm
    · exact ⟨m,n,mn,eq⟩
    · exact ⟨n,m,nm,eq.symm⟩
  obtain ⟨u,v,lt,same⟩ := coll
  let gap := (v-u)*t
  have positive : 0 < gap := Nat.mul_pos (by omega) period
  have shift (k : ℕ) : b (i+k)=b (i+gap+k) := by
    simpa only [gap,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using multi (v-u) k
  have step (j : ℕ) : (p (j+1):ZMod r)+1=(2:ZMod r)^(b j)*(p j:ZMod r) := by
    exact_mod_cast congrArg (fun z : ℕ => (z:ZMod r)) (edge j)
  have back (k : ℕ) (samek : (p (i+k):ZMod r)=p (i+gap+k)) :
      (p i : ZMod r) = p (i+gap) := by
    induction k with
    | zero => simpa using samek
    | succ k ih =>
      apply ih
      apply mul_left_cancel₀ (pow_ne_zero (b (i+k)) two)
      rw [←step (i+k),shift k,←step (i+gap+k)]
      simpa only [Nat.add_assoc] using congrArg (fun x : ZMod r => x+1) samek
  have index : i+gap+u*t=i+v*t := by
    dsimp [gap]
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right t lt.le
    omega
  have base := back (u*t) (by rw [index]; exact same)
  have zero : (p i : ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl r)
  have div := (ZMod.natCast_eq_zero_iff _ _).mp (base.symm.trans zero)
  have equal := (Nat.prime_dvd_prime_iff_eq (prime i) (prime (i+gap))).mp div
  exact (grows (show i < i + gap by omega)).ne equal

/-- Positive bounded remainders imply a repeated state, hence a periodic
tail of shifts. -/
theorem no_bounded_ray_remainders {p b d : ℕ → ℕ} {D : ℕ}
    (prime : ∀ i, (p i).Prime) (odd : ∀ i, p i ≠ 2) (grows : StrictMono p)
    (edge : ∀ i, p (i+1)+1=2^(b i)*p i) (positive : ∀ i, 0 < d i) (bounded : ∀ i, d i ≤ D)
    (next : ∀ i, d (i+1)+D=2^(b i)*d i) : False := by
  let f := fun k : ℕ => (⟨d k,by have := bounded k; omega⟩ : Fin (D+1))
  obtain ⟨m,n,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have collide : ∃ i j, i < j ∧ d i = d j := by
    have same := congrArg Fin.val eq
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨m,n,lt,same⟩
    · exact ⟨n,m,gt,same.symm⟩
  obtain ⟨i,j,lt,same⟩ := collide
  have state {a c : ℕ} (h : d a=d c) : b a=b c ∧ d (a+1)=d (c+1) := by
    have a0 := positive (a+1)
    have c0 := positive (c+1)
    have aD := bounded (a+1)
    have cD := bounded (c+1)
    have ar := next a
    have cr := next c
    rw [←h] at cr
    have eqb : b a=b c := unique_shift (x := d a) (D := D) (by omega) (by omega) (by omega) (by omega)
    rw [eqb] at ar
    exact ⟨eqb,by omega⟩
  have tail (k : ℕ) : d (i+k) = d (j+k) := by
    induction k with
    | zero => simpa using same
    | succ k ih => exact (state ih).2
  apply no_periodic_prime_ray prime odd grows edge (i := i) (t := j-i) (by omega)
  intro k
  have sameShift := (state (tail k)).1
  rwa [show i+(k+(j-i))=j+k by omega]

/-- A rational slope cannot remain in all the normalized intervals
[(p(i)-1)/2^s(i), p(i)/2^s(i)) of an infinite prime ray. -/
theorem no_rational_ray_slope {p b s : ℕ → ℕ} (prime : ∀ i, (p i).Prime)
    (odd : ∀ i, p i ≠ 2) (grows : StrictMono p) (edge : ∀ i, p (i+1)+1=2^(b i)*p i)
    (add : ∀ i, s (i+1)=s i+b i) {x : ℚ} (xp : 0 < x)
    (higher : ∀ i, x*2^(s i) < p i) (lower : ∀ i, (p i:ℚ) ≤ x*2^(s i)+1) : False := by
  let A := x.num.toNat
  let D := x.den
  have den : (0:ℚ) < D := by exact_mod_cast x.den_pos
  have num : (A:ℚ) = (x.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr xp.le)
  have repr : (A:ℚ) = x*D := num.trans ((div_eq_iff den.ne').mp x.num_div_den)
  have bounds (i : ℕ) : A*2^(s i) < D*p i ∧ D*p i ≤ A*2^(s i)+D := by
    have h := mul_lt_mul_of_pos_right (higher i) den
    have l := mul_le_mul_of_nonneg_right (lower i) den.le
    constructor
    · exact_mod_cast (show (A:ℚ)*2^(s i) < D*p i by rw [repr]; linarith only [h])
    · exact_mod_cast (show (D:ℚ)*p i ≤ A*2^(s i)+D by rw [repr]; linarith only [l])
  let d := fun i => D*p i-A*2^(s i)
  have idn (i : ℕ) : d i+A*2^(s i)=D*p i := Nat.sub_add_cancel (bounds i).1.le
  apply no_bounded_ray_remainders prime odd grows edge (D := D) (d := d)
  · intro i
    exact Nat.sub_pos_of_lt (bounds i).1
  · intro i
    have h := (bounds i).2
    dsimp [d]
    omega
  · intro i
    have h := idn (i+1)
    rw [add,pow_add] at h
    have step := congrArg (fun z : ℕ => D*z) (edge i)
    have scale := congrArg (fun z : ℕ => 2^(b i)*z) (idn i)
    nlinarith only [h,step,scale]

private def rayProduct (p : ℕ → ℕ) (i : ℕ) : ℚ := ∏ j ∈ range (i+1), abundance (p j)

/-- The abundance of a single infinite chain of odd primes with dyadic
successors cannot have a rational supremum. -/
theorem ray_product_no_rational_sup {p b : ℕ → ℕ} (prime : ∀ i, (p i).Prime) (odd : ∀ i, p i ≠ 2)
    (grows : StrictMono p) (edge : ∀ i, p (i+1)+1=2^(b i)*p i) (B : ℚ)
    (below : ∀ i, (∏ j ∈ range (i+1), abundance (p j)) < B)
    (near : ∀ c : ℚ, c < B → ∃ i, c < ∏ j ∈ range (i+1), abundance (p j)) : False := by
  let s := fun i => ∑ j ∈ range i, b j
  let C := (p 0:ℚ)+1
  have add (i : ℕ) : s (i+1)=s i+b i := sum_range_succ _ _
  have pp (i : ℕ) : (0:ℚ) < p i := by exact_mod_cast (prime i).pos
  have Cp : 0 < C := by dsimp [C]; positivity
  have bp : 0 < B := (prod_pos fun j _ => abundance_pos (prime j).two_le).trans (below 0)
  have edgeQ (i : ℕ) : (p (i+1):ℚ)+1=(2:ℚ)^(b i)*p i := by exact_mod_cast edge i
  have tel (i : ℕ) : rayProduct p i * p i=C*2^(s i) := by
    induction i with
    | zero => simp [rayProduct,s,C,abundance_eq,(pp 0).ne']
    | succ i ih =>
      have prodstep : rayProduct p (i+1) = rayProduct p i * abundance (p (i+1)) := prod_range_succ _ _
      rw [prodstep,abundance_eq,mul_assoc,div_mul_cancel₀ _ (pp (i+1)).ne',edgeQ,add,pow_add]
      linear_combination (2:ℚ)^(b i) * ih
  have asc : Monotone (rayProduct p) := monotone_nat_of_le_succ (by
    intro i
    have prodstep : rayProduct p (i+1) = rayProduct p i * abundance (p (i+1)) := prod_range_succ _ _
    rw [prodstep]
    apply le_mul_of_one_le_right (prod_nonneg fun j _ => (abundance_pos (prime j).two_le).le)
    rw [abundance_eq,le_div_iff₀ (pp _)]
    linarith)
  let g := fun i => ((p i:ℚ)-1)/(2:ℚ)^(s i)
  have bound : Monotone g := monotone_nat_of_le_succ (by
    intro i
    dsimp [g]
    rw [add,pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
    have shift : 1 ≤ b i := by
      by_contra! zero
      have h := edge i
      rw [show b i=0 by omega,pow_zero,one_mul] at h
      exact (Nat.ne_of_gt (Nat.lt_succ_of_le (grows.monotone (Nat.le_succ i)))) h
    have two : (2:ℚ) ≤ 2^(b i) := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) shift
    have diff : ((p i:ℚ)-1)*2^(b i) ≤ p (i+1)-1 := by nlinarith only [edgeQ i,two]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right diff
      (show (0:ℚ) ≤ 2^(s i) by positivity))
  apply no_rational_ray_slope prime odd grows edge add (x := C/B) (div_pos Cp bp)
  · intro i
    have h := mul_lt_mul_of_pos_right (below i) (pp i)
    change rayProduct p i * p i < B*p i at h
    rw [tel] at h
    rw [div_mul_eq_mul_div,div_lt_iff₀ bp]
    linarith only [h]
  · intro i
    have gp : 0 < g i := div_pos (sub_pos.mpr (by exact_mod_cast (prime i).one_lt)) (by positivity)
    have gb : B ≤ C / g i := by
      by_contra! smaller
      obtain ⟨j,hj⟩ := near _ smaller
      let k := max i j
      have wbig : C/g i < rayProduct p k := hj.trans_le (asc (le_max_right _ _))
      have lo := bound (show i ≤ k from le_max_left _ _)
      have gk : g k < (p k:ℚ)/2^(s k) := div_lt_div_of_pos_right (by linarith) (by positivity)
      have gl := (lt_div_iff₀ (show (0:ℚ)<2^(s k) by positivity)).mp (lo.trans_lt gk)
      have eq := tel k
      have star := (div_lt_iff₀ gp).mp wbig
      have wpos : 0 < rayProduct p k := prod_pos fun t _ => abundance_pos (prime t).two_le
      have bad := mul_lt_mul_of_pos_left gl wpos
      have worse := mul_lt_mul_of_pos_right star (show (0:ℚ)<2^(s k) by positivity)
      nlinarith only [eq,bad,worse]
    have upper := (le_div_iff₀ gp).mp gb
    change B*(((p i:ℚ)-1)/2^(s i)) ≤ C at upper
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at upper
    rw [div_mul_eq_mul_div]
    have final := (le_div_iff₀ bp).mpr (show ((p i:ℚ)-1)*B ≤ C*2^(s i) by linarith only [upper])
    linarith only [final]

/-- A finite core below a single rising chain is incompatible with the
limiting residual abundance. The dyadic shift may vary at every vertex. -/
theorem infinite_forest_not_one_ray {Q : Set ℕ} (forest : InfiniteResidualForest Q)
    (F : Finset ℕ) (p b : ℕ → ℕ) (grows : StrictMono p)
    (cover : Q = (F : Set ℕ) ∪ Set.range p) (low : ∀ q ∈ F, q < p 0)
    (edge : ∀ i, p (i+1)+1=2^(b i)*p i) : False := by
  classical
  let W := ∏ q ∈ F, abundance q
  let B : ℚ := 3^14/2^22
  have inF {q} (h : q ∈ F) : q ∈ Q := cover ▸ Or.inl h
  have inp (i : ℕ) : p i ∈ Q := cover ▸ Or.inr ⟨i,rfl⟩
  have wp : 0 < W := prod_pos fun q hq => abundance_pos (forest.prime q (inF hq)).two_le
  have split (i : ℕ) : (∏ q ∈ supportWindow Q (p i), abundance q) = W*rayProduct p i := by
    let P := (range (i+1)).image p
    have part : supportWindow Q (p i)= F ∪ P := by
      ext q
      rw [mem_supportWindow,mem_union]
      constructor
      · rintro ⟨size,hq⟩
        rw [cover] at hq
        rcases hq with ha|⟨j,rfl⟩
        · exact Or.inl ha
        · exact Or.inr (mem_image.mpr ⟨j,mem_range.mpr (by have := grows.le_iff_le.mp size; omega),rfl⟩)
      · rintro (h|h)
        · exact ⟨(low _ h).le.trans (grows.monotone (Nat.zero_le i)),inF h⟩
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
          exact ⟨grows.monotone (by have := mem_range.mp hj; omega),inp j⟩
    have disj : Disjoint F P := disjoint_left.mpr (by
      intro q hq hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact (not_lt_of_ge (grows.monotone (Nat.zero_le j))) (low _ hq))
    rw [part,prod_union disj]
    change W*(∏ q ∈ (range (i+1)).image p, abundance q) = _
    rw [prod_image (fun j _ k _ eq => grows.injective eq)]
    rfl
  apply ray_product_no_rational_sup (fun i => forest.prime _ (inp i))
    (fun i eq => forest.excluded _ (inp i) (by rw [eq]; decide)) grows edge (B/W)
  · intro i
    apply (lt_div_iff₀ wp).mpr
    change rayProduct p i * W < B
    rw [mul_comm,←split]
    exact forest.below (p i)
  · intro c hc
    obtain ⟨T,ht⟩ := forest.approach (c*W) ((lt_div_iff₀ wp).mp hc)
    have le (k : ℕ) : k ≤ p k := by
      induction k with
      | zero => omega
      | succ k ih => exact (Nat.succ_le_succ ih).trans (grows (Nat.lt_succ_self k))
    have sub : supportWindow Q T ⊆ supportWindow Q (p T) := fun q h =>
      mem_supportWindow.mpr ⟨(mem_supportWindow.mp h).1.trans (le T),(mem_supportWindow.mp h).2⟩
    have one (q : ℕ) (hq : q ∈ Q) : 1 ≤ abundance q := by
      rw [abundance_eq,le_div_iff₀ (by exact_mod_cast (forest.prime _ hq).pos)]
      linarith
    have bound := prod_le_prod_of_subset_of_one_le sub
      (fun q h => zero_le_one.trans (one q (mem_supportWindow.mp h).2))
      (fun q h _ => one q (mem_supportWindow.mp h).2)
    have strict := ht.trans_le bound
    rw [split,mul_comm W] at strict
    exact ⟨T,lt_of_mul_lt_mul_right strict wp.le⟩

end Erdos1052SeedBudget
