module

public import PeriodicObstruction

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- Every positive d-th power has a divisor count congruent to 1 modulo d. -/
theorem power_divisor_residue {x d : ℕ} (hx : 0<x) :
    (x^d).divisors.card ≡ 1 [MOD d] := by
  rw [Nat.card_divisors (Nat.pow_pos hx).ne']
  have one (p : ℕ) : (x^d).factorization p+1 ≡ 1 [MOD d] := by
    simp [Nat.factorization_pow,Nat.ModEq,Nat.add_mod]
  have all (S : Finset ℕ) : (∏ p∈S, ((x^d).factorization p+1)) ≡ 1 [MOD d] := by
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert p S hp ih => simpa [prod_insert hp] using (one p).mul ih
  exact all _

/-- For any integral degree at least two, consecutive values of C t^w are far enough
apart to contain the outgoing divisor-successor edge from the smaller value. -/
private theorem separated_powers {C t w : ℕ} (cp : 0<C) (tp : 0<t) (hw : 2≤w) :
    step (C*t^w) < C*(t+1)^w := by
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le hw
  let U := C*t^f
  have up : 0<U := Nat.mul_pos cp (Nat.pow_pos tp)
  have ident : C*t^(2+f)=U*t^2 := by dsimp [U]; rw [pow_add]; ring
  have sq : U*t^2≤(U*t)*(U*t) := by
    calc
      _ ≤ (U*U)*t^2 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ up)
      _ = _ := by ring
  rw [ident]
  apply (step_le_add sq).trans_lt
  calc
    _ < U*(t+1)^2 := by nlinarith only [up]
    _ ≤ (C*(t+1)^f)*(t+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_succ _) _))
    _ = _ := by rw [pow_add]; ring

/-- An infinite increasing sequence of disjoint edges with a common input residue, any
specified output residue, and a polynomial bound for the i-th endpoint. -/
structure ProgressionEdges (d b K : ℕ) where
  source : ℕ → ℕ
  positive : ∀ i, 0<source i
  start_residue : ∀ i, source i ≡ 1 [MOD d]
  end_residue : ∀ i, step (source i) ≡ b [MOD d]
  gap : ∀ i j, i<j → step (source i)<source j
  bound : ∀ i, step (source i)≤K*(i+1)^(max d 2)

theorem polynomial_residue_edges (d b : ℕ) (hd : 0<d) :
    ∃ K : ℕ, 0<K ∧ Nonempty (ProgressionEdges d b K) := by
  obtain ⟨p,hp,_,pm⟩ := Nat.exists_prime_gt_modEq_one 2 hd.ne'
  let e := b+4*d-2
  let C := p^e
  let t (i : ℕ) := 1+(d*p)*i
  let w := max d 2
  let source (i : ℕ) := C*(t i)^w
  have cp : 0<C := Nat.pow_pos hp.pos
  have tp (i : ℕ) : 0<t i := by dsimp [t]; omega
  have positive (i : ℕ) : 0<source i := Nat.mul_pos cp (Nat.pow_pos (tp i))
  have mod_t (i : ℕ) : t i ≡ 1 [MOD d] := by simp [t,Nat.ModEq,Nat.add_mod,Nat.mul_assoc]
  have cop (i : ℕ) : p.Coprime (t i) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dvd
    have eq := Nat.mod_eq_zero_of_dvd dvd
    have modp : t i % p=1 := by simp [t,Nat.mul_comm d p,Nat.mul_assoc,Nat.add_mod,
      Nat.mod_eq_of_lt hp.one_lt]
    omega
  have start (i : ℕ) : source i ≡ 1 [MOD d] := by
    simpa [source,C] using (pm.pow e).mul ((mod_t i).pow w)
  let K := 2*C*(1+d*p)^(max d 2)
  refine ⟨K, Nat.mul_pos (Nat.mul_pos (by decide) cp) (Nat.pow_pos (by omega)), ⟨{
    source := source, positive := positive, start_residue := start, end_residue := ?_,
    gap := ?_, bound := ?_ }⟩⟩
  · intro i
    have c := ((cop i).pow_left e).pow_right w
    have modpow : ((t i)^w).divisors.card ≡ 1 [MOD d] := by
      by_cases big : 2≤d
      · have weq : w=d := max_eq_left big
        rw [weq]
        exact power_divisor_residue (tp i)
      · have one : d=1 := by omega
        rw [one]
        exact Nat.modEq_one
    have count : (source i).divisors.card ≡ e+1 [MOD d] := by
      change (p^e*(t i)^w).divisors.card ≡ _ [MOD d]
      rw [c.card_divisors_mul,Nat.divisors_prime_pow hp,card_map,card_range]
      simpa using modpow.mul_left (e+1)
    have eq : 1+(e+1)=b+4*d := by dsimp [e]; omega
    exact ((start i).add count).trans (by rw [eq]; simp [Nat.ModEq])
  · intro i j lt
    have tl : t i<t j := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos hd hp.pos)) 1
    exact (separated_powers cp (tp i) (le_max_right d 2)).trans_le
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left tl w))
  · intro i
    have tl : t i≤(1+d*p)*(i+1) := by dsimp [t]; nlinarith
    have cap := Nat.pow_le_pow_left tl (max d 2)
    calc
      step (source i) ≤ 2*(source i) := by
        have bound := Nat.card_divisors_le_self (source i)
        change source i+(source i).divisors.card≤2*source i; omega
      _ = (2*C)*(t i)^w := by dsimp [source]; ring
      _ ≤ (2*C)*((1+d*p)*(i+1))^(max d 2) := Nat.mul_le_mul_left _ cap
      _ = _ := by dsimp [K]; rw [mul_pow]; ring

private theorem progression_errors {α : Type*} (colour pattern : ℕ → α) (d b K : ℕ)
    (edges : ProgressionEdges d b K) (inv : Invariant colour)
    (different : pattern (1%d)≠pattern (b%d)) (R : ℕ) :
    R≤(disagreements colour pattern d (K*(R+1)^(max d 2))).card := by
  classical
  let pick (i : ℕ) := if colour (edges.source i)≠pattern (edges.source i%d)
    then edges.source i else step (edges.source i)
  have lo (i) : edges.source i≤pick i := by
    dsimp only [pick]; split
    · rfl
    · exact Nat.le_add_right ..
  have hi (i) : pick i≤step (edges.source i) := by
    dsimp only [pick]; split
    · exact Nat.le_add_right ..
    · rfl
  have order : StrictMono pick := fun i j less =>
    (hi i).trans_lt ((edges.gap i j less).trans_le (lo j))
  have enough : (range R).card≤(disagreements colour pattern d (K*(R+1)^(max d 2))).card := by
    apply card_le_card_of_injOn pick
    · intro i member
      have lt := mem_range.mp member
      apply mem_disagreements.mpr
      refine ⟨mem_Icc.mpr ⟨(edges.positive i).trans_le (lo i),
        (hi i).trans ((edges.bound i).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) _)))⟩,?_⟩
      dsimp only [pick]; split
      · exact ‹_›
      · rename_i same
        have lhs : edges.source i%d=1%d := edges.start_residue i
        have rhs : step (edges.source i)%d=b%d := edges.end_residue i
        rw [inv _ (edges.positive i),not_ne_iff.mp same,lhs,rhs]
        exact different
    · exact fun _ _ _ _ eq => order.injective eq
  simpa only [card_range] using enough

private theorem orbit_errors {α : Type*} (colour pattern : ℕ → α) (d a : ℕ) (_hd : 0<d) (ha : 0<a)
    (inv : Invariant colour) (constant : ∀ b, pattern (b%d)=pattern (1%d))
    (different : colour a≠pattern (1%d)) :
    ∃ K : ℕ, 0<K ∧ ∀ R : ℕ, R≤(disagreements colour pattern d (K*(R+1)^(max d 2))).card := by
  refine ⟨(a+1)^2,Nat.pow_pos (Nat.succ_pos _),?_⟩
  intro R
  have cap (i : ℕ) (lt : i<R) : step^[i] a ≤ (a+1)^2*(R+1)^(max d 2) := by
    have ai : a+i≤(a+1)*(R+1) := by nlinarith
    calc
      _ ≤ (a+i)^2 := iterate_square_upper _ _
      _ ≤ ((a+1)*(R+1))^2 := Nat.pow_le_pow_left ai _
      _ = (a+1)^2*(R+1)^2 := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have enough : (range R).card≤(disagreements colour pattern d ((a+1)^2*(R+1)^(max d 2))).card := by
    apply card_le_card_of_injOn (fun i => step^[i] a)
    · intro i member
      have low := iterate_lower ha i
      apply mem_disagreements.mpr
      refine ⟨mem_Icc.mpr ⟨(show 1≤step^[i] a by omega),cap _ (mem_range.mp member)⟩,?_⟩
      rw [invariant_iterate inv ha,constant]
      exact different
    · exact fun _ _ _ _ eq => (strictly_advances ha).injective eq
  simpa only [card_range] using enough

/-- For fixed period d the nonconstant alternative has at least order X^(1/max(d,2))
mismatches, with the constants expressed in natural-number form. -/
theorem polynomial_profile_dichotomy {α : Type*} (colour pattern : ℕ → α) (d : ℕ)
    (hd : 0<d) (inv : Invariant colour) :
    ((∀ a : ℕ, 0<a → colour a=pattern (1%d)) ∧ (∀ b : ℕ, pattern (b%d)=pattern (1%d))) ∨
      (∃ K : ℕ, 0<K ∧ ∀ R : ℕ, R ≤ (disagreements colour pattern d (K*(R+1)^(max d 2))).card) := by
  classical
  by_cases constant : ∀ b : ℕ, pattern (b%d)=pattern (1%d)
  · by_cases all : ∀ a : ℕ, 0<a → colour a=pattern (1%d)
    · exact Or.inl ⟨all,constant⟩
    · push Not at all
      obtain ⟨a,ha,wrong⟩ := all
      exact Or.inr (orbit_errors colour pattern d a hd ha inv constant wrong)
  · push Not at constant
    obtain ⟨b,wrong⟩ := constant
    obtain ⟨K,hK,⟨edges⟩⟩ := polynomial_residue_edges d b hd
    exact Or.inr ⟨K,hK,progression_errors colour pattern d b K edges inv wrong.symm⟩

theorem power_periodic_rigidity {α : Type*} (colour pattern : ℕ → α) (d : ℕ) (hd : 0<d)
    (inv : Invariant colour) (N : ℕ)
    (small : ∀ X : ℕ, N≤X → (disagreements colour pattern d X).card^(max d 2+1)≤X) :
    (∀ a : ℕ, 0<a → colour a=pattern (1%d)) ∧ (∀ b : ℕ, pattern (b%d)=pattern (1%d)) := by
  rcases polynomial_profile_dichotomy colour pattern d hd inv with same | ⟨K,kp,errors⟩
  · exact same
  · let R := N+K*2^(max d 2)+1
    have rp : 0<R := Nat.succ_pos _
    have large : K*2^(max d 2)<R := by dsimp [R]; omega
    have lower : N ≤ K*(R+1)^(max d 2) :=
      (show N≤R+1 by dsimp [R]; omega).trans ((Nat.le_self_pow (by omega : max d 2≠0) _).trans
        (Nat.le_mul_of_pos_left _ kp))
    have impossible := (Nat.pow_le_pow_left (errors R) (max d 2+1)).trans (small _ lower)
    have strict : K*(R+1)^(max d 2) < R^(max d 2+1) := by
      calc
        _ ≤ K*(2*R)^(max d 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (K*2^(max d 2))*R^(max d 2) := by rw [mul_pow]; ring
        _ < R*R^(max d 2) := Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos rp)
        _ = _ := by rw [pow_succ]; ring
    exact (strict.not_ge impossible).elim

/-- The earlier arithmetic (orbit-independent) family may be discarded in its entirety
when searching for an eventual periodic description of the basin of 1. -/
theorem registered_iff_periodic_off_diagonal :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      ∃ d : ℕ, 0<d ∧ ∃ (pattern : ℕ → Prop) (N : ℕ), ∀ x : ℕ, N≤x →
        (∀ j : ℕ, x∉diagonalPairs j) → (Meets x 1 ↔ pattern (x%d)) := by
  classical
  constructor
  · intro all
    exact ⟨1,by decide,fun _ => True,1,fun _ hx _ => ⟨fun _ => trivial,fun _ => tail_positive all hx⟩⟩
  · rintro ⟨d,hd,pattern,N,off⟩ n hn
    let F := fun x => Meets x 1
    let t := max d 2+1
    let begin := max (diagonalCut (3*(2*t))) ((2*N+2)^t)
    have small (X : ℕ) (cap : begin≤X) : (disagreements F pattern d X).card^t≤X := by
      have subset : disagreements F pattern d X ⊆ range N ∪ testedBelow X := by
        intro x member
        obtain ⟨inside,wrong⟩ := mem_disagreements.mp member
        by_cases early : x<N
        · exact mem_union_left _ (mem_range.mpr early)
        · apply mem_union_right
          by_contra missing
          apply wrong
          exact propext (off x (by omega) (fun j hj => missing (mem_testedBelow.mpr ⟨(mem_Icc.mp inside).2,j,hj⟩)))
      let M := (testedBelow X).card
      have count : (disagreements F pattern d X).card ≤ N+M :=
        (card_le_card subset).trans (by simpa [M] using card_union_le (range N) (testedBelow X))
      apply (Nat.pow_le_pow_left count t).trans
      by_cases big : N≤M ∧ 2≤M
      · have sum : N+M≤M^2 := by nlinarith [Nat.mul_le_mul_right M big.2]
        have power := tested_below_power (2*t) X ((le_max_left ..).trans cap)
        exact (Nat.pow_le_pow_left sum t).trans (by simpa only [←pow_mul] using power)
      · have sum : N+M≤2*N+2 := by omega
        exact (Nat.pow_le_pow_left sum t).trans ((le_max_right ..).trans cap)
    have eq := (power_periodic_rigidity F pattern d hd basin_invariant begin small).1
    have trueOne : Meets 1 1 := ⟨0,0,rfl⟩
    exact ((eq _ (by omega : 0<n)).trans (eq 1 (by decide)).symm).mpr trueOne

#print axioms registered_iff_periodic_off_diagonal
#print axioms power_periodic_rigidity
#print axioms polynomial_profile_dichotomy
#print axioms polynomial_residue_edges
#print axioms power_divisor_residue

end Erdos414.OrbitWidth
