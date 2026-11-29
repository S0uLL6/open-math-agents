module

public import PrefixRecoding

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- A computable two-colouring. The value at zero agrees with the orbit of 1.
No orbit meeting above Y is used to define a colour. -/
def finiteColour (Y x : ℕ) : Bool := decide (x=0 ∨ reachesOneBy Y x)

/-- The four maps from two colours to two colours are examined on the finite block. -/
def finitePrefixRule (c : ℕ → Bool) (p e : ℕ) : Prop :=
  ∃ z o : Bool, ∀ x∈range (p^e), c (p^e+x) = if c x then o else z

instance (c : ℕ → Bool) (p e : ℕ) : Decidable (finitePrefixRule c p e) := by
  unfold finitePrefixRule
  infer_instance

def failedFiniteBlocks (p B X Y : ℕ) : Finset ℕ :=
  (Icc B X).filter fun e => ¬finitePrefixRule (finiteColour Y) p e

private theorem finite_rule_iff (c : ℕ → Bool) (p e : ℕ) :
    finitePrefixRule c p e ↔ ∃ g : Bool → Bool, PrefixRule c g p e := by
  constructor
  · rintro ⟨z,o,rule⟩
    exact ⟨fun b => if b then o else z,fun x h => rule x (mem_range.mpr h)⟩
  · rintro ⟨g,rule⟩
    refine ⟨g false,g true,?_⟩
    intro x hx
    rw [rule x (mem_range.mp hx)]
    cases c x <;> rfl

/-- Past the horizon the upper word is identically false, so this block automatically
passes with a constant recoding. This prevents using an unrelated small Y. -/
theorem above_horizon_recoding {p e Y : ℕ} (above : Y<p^e) : finitePrefixRule (finiteColour Y) p e := by
  refine ⟨false,false,?_⟩
  intro x _
  have positive : 0<p^e+x := by omega
  have off : ¬reachesOneBy Y (p^e+x) := by
    rintro ⟨i,_,_,_,_,upper⟩
    have lower := iterate_lower positive i
    omega
  have colour : finiteColour Y (p^e+x)=false :=
    decide_eq_false_iff_not.mpr (not_or.mpr ⟨positive.ne',off⟩)
  rw [colour,ite_self]

/-- At most 1+floor(log₂ Y) exponents can possibly fail at a fixed horizon Y. -/
theorem horizon_limits_failures (p B X Y : ℕ) (hp : 2≤p) :
    (failedFiniteBlocks p B X Y).card≤dyadicLevels Y := by
  have subset : failedFiniteBlocks p B X Y ⊆ range (dyadicLevels Y) := by
    intro e hm
    have failed := (mem_filter.mp hm).2
    have inside : p^e≤Y := by
      by_contra! above
      exact failed (above_horizon_recoding above)
    have below := (Nat.pow_le_pow_left hp e).trans inside
    have cliff := Nat.lt_pow_succ_log_self (by decide : 1<2) Y
    apply mem_range.mpr
    by_contra! late
    have bound := Nat.pow_le_pow_right (by decide : 0<2) late
    exact cliff.not_ge (bound.trans below)
  simpa using card_le_card subset

private theorem finite_meets {x Y : ℕ} (h : reachesOneBy Y x) : Meets x 1 := by
  obtain ⟨i,_,j,_,eq,_⟩ := h
  exact ⟨i,j,eq⟩

private theorem finite_start_iff {x Y : ℕ} (hx : 0<x) (within : step x≤Y) :
    reachesOneBy Y (step x) ↔ reachesOneBy Y x := by
  constructor
  · rintro ⟨i,_,j,hj,eq,limit⟩
    have eq' : step^[i+1] x=step^[j] 1 := (iterate_succ_apply step i x).trans eq
    have cap : step^[i+1] x≤Y := by rwa [iterate_succ_apply]
    have low := iterate_lower hx (i+1)
    exact ⟨i+1,mem_range.mpr (by omega),j,hj,eq',cap⟩
  · rintro ⟨i,hi,j,_,eq,cap⟩
    cases i with
    | zero =>
      change x=step^[j] 1 at eq
      have eq' : step x=step^[j+1] 1 := by rw [iterate_succ_apply',←eq]
      have low := iterate_lower (by decide : 0<1) (j+1)
      refine ⟨0,mem_range.mpr (by omega),j+1,mem_range.mpr (by omega),eq',within⟩
    | succ i =>
      rw [iterate_succ_apply] at eq cap
      exact ⟨i,mem_range.mpr (by have bound := mem_range.mp hi; omega),j,mem_range.mpr (by
        have low := iterate_lower (by decide : 0<1) j
        omega),eq,cap⟩

private theorem finite_edge {x Y : ℕ} (hx : 0<x) (within : step x≤Y) :
    finiteColour Y (step x)=finiteColour Y x := by
  have positive : 0<step x := Nat.add_pos_left hx _
  simp only [finiteColour,positive.ne',hx.ne',false_or]
  by_cases good : reachesOneBy Y x
  · simp [good,(finite_start_iff hx within).mpr good]
  · have bad : ¬reachesOneBy Y (step x) := fun h => good ((finite_start_iff hx within).mp h)
    simp [good,bad]

private theorem finite_on_one {k Y : ℕ} (inside : step^[k] 1≤Y) : finiteColour Y (step^[k] 1)=true := by
  have bound := iterate_lower (by decide : 0<1) k
  have good : reachesOneBy Y (step^[k] 1) :=
    ⟨0,mem_range.mpr (by omega),k,mem_range.mpr (by omega),rfl,inside⟩
  simp [finiteColour,good]

private theorem back_from_iterate {a Y : ℕ} (ha : 0<a) (k : ℕ) :
    reachesOneBy Y (step^[k] a) → reachesOneBy Y a := by
  rintro ⟨i,_,j,hj,eq,hY⟩
  have comp := iterate_add_apply step i k a
  have low := iterate_lower ha (i+k)
  rw [comp] at low
  exact ⟨i+k,mem_range.mpr (by omega),j,hj,comp.trans eq,comp.le.trans hY⟩

private theorem finite_off_orbit {a Y : ℕ} (ha : 0<a) (miss : ¬reachesOneBy Y a) (k : ℕ) :
    finiteColour Y (step^[k] a)=false := by
  have low := iterate_lower ha k
  have nonzero : step^[k] a≠0 := by omega
  have off : ¬reachesOneBy Y (step^[k] a) := fun h => miss (back_from_iterate ha k h)
  simp [finiteColour,nonzero,off]

private theorem colours_in_block {p a e Y : ℕ} (ha : 0<a) (miss : ¬reachesOneBy Y a)
    (large : a<p^e) (within : 2*p^e≤Y) :
    ∀ b : Bool, ∃ t : ℕ, t<p^e ∧ finiteColour Y (p^e+t)=b := by
  intro b
  cases b with
  | false =>
    obtain ⟨k,t,low,eq⟩ := visits_leading_block ha large
    exact ⟨t,low,eq ▸ finite_off_orbit ha miss k⟩
  | true =>
    obtain ⟨k,t,low,eq⟩ := visits_leading_block (by decide : 0<1) (show 1<p^e by omega)
    refine ⟨t,low,?_⟩
    rw [←eq]
    exact finite_on_one (by omega)

/-- One unreached orbit point rules out *every* available prime base at the
same exponent. The threshold is checked separately for each candidate base. -/
theorem orbit_exponent_fails {p a e Y k : ℕ} (prime : p.Prime) (positive : 0<a)
    (miss : ¬reachesOneBy Y a) (recover : e+1=step^[k] a) (high : 2≤e)
    (within : 2*p^e≤Y) : ¬finitePrefixRule (finiteColour Y) p e := by
  have lower := iterate_lower positive k
  have fit := low_block_fits p e prime.two_le high
  intro good
  obtain ⟨g,rule⟩ := (finite_rule_iff (finiteColour Y) p e).mp good
  have inj : Injective g := (Finite.injective_iff_surjective (f:=g)).mpr (by
    intro b
    obtain ⟨t,ht,hb⟩ := colours_in_block positive miss (show a<p^e by omega) within b
    exact ⟨finiteColour Y t,(rule t ht).symm.trans hb⟩)
  have next : step (p^e)=p^e+(e+1) := by simp [step,Nat.divisors_prime_pow prime]
  have edge := finite_edge (Nat.pow_pos prime.pos : 0<p^e) (Y:=Y) (by rw [next]; omega)
  rw [next,rule (e+1) fit] at edge
  have empty := rule 0 (Nat.pow_pos prime.pos)
  rw [Nat.add_zero] at empty
  have eq := inj (edge.trans empty)
  rw [recover,finite_off_orbit positive miss k] at eq
  simp [finiteColour] at eq

/-- Any start whose meeting is still absent at Y forces this many failures in
the finite colouring, provided all tested high blocks are included by Y. -/
theorem finite_prefix_lower {p a B X Y : ℕ} (prime : p.Prime) (high : B+3≤a)
    (miss : ¬reachesOneBy Y a) (endp : 2*p^X≤Y) :
    (X+1-a)^2 ≤ (failedFiniteBlocks p B X Y).card*(X*(dyadicLevels X)^3) := by
  have positive : 0<a := by omega
  apply shifted_failure_mass positive
  intro k xmax
  have lower := iterate_lower positive k
  let e := step^[k] a-1
  have recover : e+1=step^[k] a := by dsimp [e]; omega
  have within : 2*p^e≤Y := (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right prime.pos (show e≤X by omega))).trans endp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    orbit_exponent_fails prime positive miss recover (by omega) within⟩

/-- A single successful finite test certifies an entire interval, including
the stated upper bound Y on every meeting. -/
theorem finite_prefix_certifies_start {p a B X Y : ℕ} (prime : p.Prime) (high : B+3≤a)
    (early : 2*a≤X) (inside : 2*p^X≤Y)
    (small : 4*(dyadicLevels X)^3*(failedFiniteBlocks p B X Y).card<X) :
    reachesOneBy Y a := by
  by_contra miss
  have lower := finite_prefix_lower prime high miss inside
  exact mass_rejects_small early lower small

/-- The full registered tail equals an arithmetical condition with finite certificates.
For each T a single pair X,Y and one finite evaluation suffice. -/
theorem registered_iff_finite_prefix_certificates (p : ℕ) (prime : p.Prime) :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      ∀ T : ℕ, ∃ X Y : ℕ, T≤X ∧ 2*p^X≤Y ∧
        4*(dyadicLevels X)^3*(failedFiniteBlocks p 0 X Y).card<X := by
  constructor
  · intro all T
    let X := T+1
    let Z := 2*p^X
    obtain ⟨Y,cover⟩ := finite_common_bound (Icc 1 Z) (fun n hn =>
      tail_positive all (mem_Icc.mp hn).1)
    let W := max Y Z
    have yes (x : ℕ) (hx : x≤Z) : finiteColour W x=true := by
      rcases eq_or_ne x 0 with rfl | nz
      · simp [finiteColour]
      · have good := reaches_mono (le_max_left Y Z) (cover x (mem_Icc.mpr ⟨Nat.pos_of_ne_zero nz,hx⟩))
        simp [finiteColour,W,good]
    refine ⟨X,W,by dsimp [X]; omega,le_max_right ..,?_⟩
    have empty : failedFiniteBlocks p 0 X W=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨range,bad⟩ := mem_filter.mp he
      apply bad
      refine ⟨true,true,?_⟩
      intro x hx
      have low := mem_range.mp hx
      have capped := Nat.pow_le_pow_right prime.pos (mem_Icc.mp range).2
      rw [yes (p^e+x) (by dsimp [Z]; omega)]
      simp
    simp [empty,X]
  · intro certificates n hn
    obtain ⟨X,Y,capped,inside,small⟩ := certificates (2*n)
    exact finite_meets (finite_prefix_certifies_start prime (by omega) capped inside small)

/-- An exponent is good when some prime has both a visible upper block and a
successful two-colour recoding. Different exponents can choose different primes. -/
def availablePrimeRule (e Y : ℕ) : Prop :=
  ∃ p∈Icc 2 Y, p.Prime ∧ 2*p^e≤Y ∧ finitePrefixRule (finiteColour Y) p e

instance (e Y : ℕ) : Decidable (availablePrimeRule e Y) := by
  unfold availablePrimeRule
  infer_instance

def failedAcrossPrimes (B X Y : ℕ) : Finset ℕ :=
  (Icc B X).filter fun e => ¬availablePrimeRule e Y

theorem synchronized_prefix_lower {a B X Y : ℕ} (high : B+3≤a) (miss : ¬reachesOneBy Y a) :
    (X+1-a)^2 ≤ (failedAcrossPrimes B X Y).card*(X*(dyadicLevels X)^3) := by
  have positive : 0<a := by omega
  apply shifted_failure_mass positive
  intro k xmax
  have lower := iterate_lower positive k
  let e := step^[k] a-1
  have recover : e+1=step^[k] a := by dsimp [e]; omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rintro ⟨p,_,prime,visible,success⟩
  exact orbit_exponent_fails prime positive miss recover (by omega) visible success

theorem synchronized_certificate_start {a B X Y : ℕ} (high : B+3≤a) (early : 2*a≤X)
    (small : 4*(dyadicLevels X)^3*(failedAcrossPrimes B X Y).card<X) : reachesOneBy Y a := by
  by_contra miss
  have lower := synchronized_prefix_lower high miss (X:=X)
  exact mass_rejects_small early lower small

/-- Good exponents all fit below log₂ Y. Any successful finite certificate
therefore needs a horizon exponential in its exponent cutoff. -/
theorem mixed_horizon_count (X Y : ℕ) :
    X+1 ≤ (failedAcrossPrimes 0 X Y).card + Nat.log 2 Y := by
  classical
  have union : Icc 0 X ⊆ failedAcrossPrimes 0 X Y ∪ range (Nat.log 2 Y) := by
    intro e member
    by_cases good : availablePrimeRule e Y
    · obtain ⟨p,hp,_,visible,_⟩ := good
      have minpow := Nat.pow_le_pow_left (mem_Icc.mp hp).1 e
      have below : 2^(e+1)≤Y := by rw [pow_succ]; omega
      have cliff := Nat.lt_pow_succ_log_self (by decide : 1<2) Y
      apply mem_union_right _ (mem_range.mpr ?_)
      by_contra! late
      have bound := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ late)
      exact cliff.not_ge (bound.trans below)
    · exact mem_union_left _ (mem_filter.mpr ⟨member,good⟩)
  simpa using (card_le_card union).trans (card_union_le ..)

theorem successful_horizon_exponential {X Y : ℕ}
    (small : 4*(dyadicLevels X)^3*(failedAcrossPrimes 0 X Y).card<X) :
    3*X < 4*Nat.log 2 Y := by
  have horizon := mixed_horizon_count X Y
  have powpos : 0<(dyadicLevels X)^3 := Nat.pow_pos (Nat.succ_pos _)
  have four := (Nat.mul_le_mul_right (failedAcrossPrimes 0 X Y).card
    (show 4≤4*(dyadicLevels X)^3 by omega)).trans_lt small
  omega

/-- No relation between the horizon and the greatest exponent is prescribed:
each available prime is charged its own block, and untested exponents count as failures. -/
theorem registered_iff_mixed_prime_certificates :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      ∀ T : ℕ, ∃ X Y : ℕ, T≤X ∧ 4*(dyadicLevels X)^3*(failedAcrossPrimes 0 X Y).card<X := by
  constructor
  · intro all T
    obtain ⟨X,Y,high,inside,small⟩ := (registered_iff_finite_prefix_certificates 2 Nat.prime_two).mp all T
    refine ⟨X,Y,high,?_⟩
    apply lt_of_le_of_lt _ small
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro e member
    obtain ⟨rng,bad⟩ := mem_filter.mp member
    refine mem_filter.mpr ⟨rng,?_⟩
    intro good
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp rng).2
    have positive : 0<2^X := Nat.pow_pos (by decide)
    exact bad ⟨2,mem_Icc.mpr ⟨le_rfl,by omega⟩,Nat.prime_two,by omega,good⟩
  · intro certificates n hn
    obtain ⟨X,Y,capped,small⟩ := certificates (2*n)
    exact finite_meets (synchronized_certificate_start (by omega) capped small)

/-- At horizon eight, the first failed binary block is [4,8). -/
example : failedFiniteBlocks 2 0 2 8={2} := by decide

#print axioms mixed_horizon_count
#print axioms successful_horizon_exponential
#print axioms orbit_exponent_fails
#print axioms synchronized_prefix_lower
#print axioms synchronized_certificate_start
#print axioms registered_iff_mixed_prime_certificates
#print axioms horizon_limits_failures
#print axioms above_horizon_recoding
#print axioms finite_prefix_certifies_start
#print axioms finite_prefix_lower
#print axioms registered_iff_finite_prefix_certificates

end Erdos414.OrbitWidth
