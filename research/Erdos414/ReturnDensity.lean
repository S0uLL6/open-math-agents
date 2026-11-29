module

public import ReturnSeeds
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

open Finset Filter Function

namespace Erdos414.OrbitWidth

def returnSourcesBelow (X : ℕ) : Finset ℕ := (Icc 1 X).filter ReturnSource

def pairedSeedsBelow (X : ℕ) : Finset ℕ :=
  ((returnSourcesBelow X).image pairedSeed).filter fun z => z≤X

private theorem reciprocal_square_step (X d : ℕ) (positive : 0<d) :
    X/(d+1)^2 + X/(d+1) ≤ X/d := by
  let q := X/(d+1)^2
  let t := X/(d+1)
  have rem : q*(d+1)≤t := by
    change X/(d+1)^2*(d+1)≤X/(d+1)
    rw [pow_two,←Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self ..
  have short : q*d≤t := (Nat.mul_le_mul_left q (Nat.le_succ d)).trans rem
  apply (Nat.le_div_iff_mul_le positive).mpr
  calc
    (q+t)*d = q*d+t*d := Nat.add_mul ..
    _ ≤ t+t*d := Nat.add_le_add_right short _
    _ = t*(d+1) := by ring
    _ ≤ X := Nat.div_mul_le_self ..

theorem tail_square_bound (X K M : ℕ) (positive : 0<K) :
    (∑ i∈range M, X/(K+i+1)^2)+X/(K+M)≤X/K := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have h := reciprocal_square_step X (K+M) (by omega)
    rw [show K+(M+1)=K+M+1 by omega]
    omega

private theorem source_shape {w X : ℕ} (member : w∈returnSourcesBelow X) :
    (∃ s : ℕ, w=s^2) ∨ (∃ p s : ℕ, p.Prime ∧ w=p*s^2) := by
  obtain ⟨bounds,gate⟩ := mem_filter.mp member
  rcases (return_source_iff (mem_Icc.mp bounds).1).mp gate with
    ⟨s,_,eq⟩ | ⟨_,_,witness⟩ | ⟨s,_,_,eq⟩
  · exact Or.inl ⟨s,eq⟩
  · exact Or.inr witness
  · exact Or.inl ⟨s,eq⟩

/-- A uniform, finite two-parameter upper bound on all possible return sources. -/
theorem source_count_split (X K : ℕ) (kp : 0<K) :
    (returnSourcesBelow X).card ≤ X.sqrt+(∑ i∈range K, (X/(i+1)^2).primeCounting)+X/K := by
  let squares := (Icc 1 X.sqrt).image (fun s : ℕ => s^2)
  let small (i : ℕ) := (X/(i+1)^2).primesLE.image (fun p : ℕ => p*(i+1)^2)
  let large (i : ℕ) := (Icc 1 (X/(K+i+1)^2)).image (fun p : ℕ => p*(K+i+1)^2)
  have covers : returnSourcesBelow X ⊆ (squares ∪ (range K).biUnion small) ∪ (range X).biUnion large := by
    intro w member
    obtain ⟨pos,limit⟩ := mem_Icc.mp (mem_filter.mp member).1
    rcases source_shape member with ⟨s,eq⟩ | ⟨p,s,prime,eq⟩
    · apply mem_union_left _ (mem_union_left _ ?_)
      refine mem_image.mpr ⟨s,mem_Icc.mpr ⟨?_,Nat.le_sqrt'.mpr (eq ▸ limit)⟩,eq.symm⟩
      by_contra! zero
      have sz : s=0 := by omega
      simp [sz] at eq
      omega
    · have sp : 0<s := by
        by_contra! zero
        have sz : s=0 := by omega
        simp [sz] at eq
        omega
      have sq := Nat.pow_pos (n:=2) sp
      have sc : s≤X := (Nat.le_self_pow (by decide : 2≠0) s).trans
        ((Nat.le_mul_of_pos_left (s^2) prime.pos).trans (eq ▸ limit))
      by_cases low : s≤K
      · apply mem_union_left _ (mem_union_right _ ?_)
        refine mem_biUnion.mpr ⟨s-1,mem_range.mpr (by omega),?_⟩
        unfold small
        rw [show s-1+1=s by omega]
        exact mem_image.mpr ⟨p,Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le sq).mpr (eq ▸ limit),prime⟩,
          eq.symm⟩
      · apply mem_union_right _
        let i := s-(K+1)
        have index : K+i+1=s := by dsimp [i]; omega
        refine mem_biUnion.mpr ⟨i,mem_range.mpr (by dsimp [i]; omega),?_⟩
        unfold large
        rw [index]
        exact mem_image.mpr ⟨p,mem_Icc.mpr ⟨prime.pos,(Nat.le_div_iff_mul_le sq).mpr (eq ▸ limit)⟩,eq.symm⟩
  have sqSize : squares.card≤X.sqrt := by
    simpa [squares] using (card_image_le (s:=Icc 1 X.sqrt) (f:=fun s : ℕ=>s^2))
  have smSize : ((range K).biUnion small).card≤∑ i∈range K, (X/(i+1)^2).primeCounting := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    exact (card_image_le (s:=(X/(i+1)^2).primesLE) (f:=fun p : ℕ=>p*(i+1)^2)).trans_eq
      (Nat.primesLE_card_eq_primeCounting _)
  have lgSize : ((range X).biUnion large).card≤X/K := by
    apply card_biUnion_le.trans
    have all (i : ℕ) : (large i).card≤X/(K+i+1)^2 := by
      simpa [large] using (card_image_le (s:=Icc 1 (X/(K+i+1)^2)) (f:=fun p : ℕ=>p*(K+i+1)^2))
    have total := sum_le_sum (s:=range X) (fun i _ => all i)
    have tail := tail_square_bound X K X kp
    exact total.trans ((Nat.le_add_right _ _).trans tail)
  exact (card_le_card covers).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add sqSize smSize)) lgSize))

theorem source_count_bound (X K : ℕ) (kp : 0<K) :
    (returnSourcesBelow X).card ≤ X.sqrt+K*X.primeCounting+X/K := by
  have each (i : ℕ) (_ : i∈range K) : (X/(i+1)^2).primeCounting≤X.primeCounting :=
    Nat.monotone_primeCounting (Nat.div_le_self ..)
  have bound : (∑ i∈range K, (X/(i+1)^2).primeCounting)≤K*X.primeCounting :=
    (sum_le_sum each).trans_eq (by simp)
  exact (source_count_split X K kp).trans (Nat.add_le_add_right (Nat.add_le_add_left bound _) _)

/-- In particular any fixed multiple of π(n) is eventually at most n. -/
private theorem scaled_primes_below (C : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N≤n → C*n.primeCounting≤n := by
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have cheb := cast.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  have logs := (Real.tendsto_log_atTop.comp cast).eventually_ge_atTop ((C:ℝ)*(Real.log 4+1))
  apply eventually_atTop.mp
  filter_upwards [cheb,logs,eventually_ge_atTop 2] with n hπ loglarge hn
  have N : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have lp := Real.log_pos N
  have bound : (n.primeCounting:ℝ)≤(Real.log 4+1)*(n:ℝ)/Real.log n := by simpa using hπ
  have logBound : (C:ℝ)*(Real.log 4+1)≤Real.log n := loglarge
  have last : (C:ℝ)*n.primeCounting≤(n:ℝ) := calc
    _ ≤ (C:ℝ)*((Real.log 4+1)*n/Real.log n) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = ((C:ℝ)*(Real.log 4+1)*n)/Real.log n := by ring
    _ ≤ (n:ℝ) := by
      apply (div_le_iff₀ lp).mpr
      calc
        _ ≤ Real.log n * (n:ℝ) := mul_le_mul_of_nonneg_right logBound (by positivity)
        _ = _ := mul_comm _ _
  exact_mod_cast last

theorem return_source_density_zero (M : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N≤X → M*(returnSourcesBelow X).card≤X := by
  let K := 3*M+1
  obtain ⟨N,hN⟩ := scaled_primes_below (3*M*K)
  refine ⟨max N ((3*M)^2),?_⟩
  intro X large
  have kp : 0<K := by dsimp [K]; omega
  have square : 3*M≤X.sqrt := Nat.le_sqrt'.mpr ((le_max_right ..).trans large)
  have ss := (Nat.mul_le_mul_right X.sqrt square).trans (Nat.sqrt_le X)
  have ps := hN X ((le_max_left ..).trans large)
  have ts := (Nat.mul_le_mul_right (X/K) (show 3*M≤K by dsimp [K]; omega)).trans
    (Nat.mul_div_le X K)
  have count := Nat.mul_le_mul_left (3*M) (source_count_bound X K kp)
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc (3*M) K X.primeCounting] at count
  rw [Nat.mul_assoc 3 M (returnSourcesBelow X).card] at count
  omega

theorem paired_seed_density_zero (M : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N≤X → M*(pairedSeedsBelow X).card≤X := by
  obtain ⟨N,bound⟩ := return_source_density_zero M
  refine ⟨N,?_⟩
  intro X large
  exact (Nat.mul_le_mul_left M ((card_filter_le ..).trans card_image_le)).trans (bound X large)

theorem paired_seed_ge_source (w : ℕ) : w≤pairedSeed w := by
  have stepBound : w≤step w := Nat.le_add_right ..
  unfold pairedSeed oddSeed
  split <;> omega

theorem mem_paired_seeds {z X : ℕ} :
    z∈pairedSeedsBelow X ↔ z≤X ∧ ∃ w : ℕ, 0<w ∧ ReturnSource w ∧ pairedSeed w=z := by
  constructor
  · intro h
    obtain ⟨sources,limit⟩ := mem_filter.mp h
    obtain ⟨w,h,eq⟩ := mem_image.mp sources
    obtain ⟨bounds,gate⟩ := mem_filter.mp h
    exact ⟨limit,w,(mem_Icc.mp bounds).1,gate,eq⟩
  · rintro ⟨limit,w,pos,gate,eq⟩
    have lower := paired_seed_ge_source w
    rw [eq] at lower
    exact mem_filter.mpr ⟨mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,lower.trans limit⟩,gate⟩,eq⟩,limit⟩

theorem registered_iff_even_and_sparse_seeds :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      EvenBasin ∧ (∀ X : ℕ, ∀ z∈pairedSeedsBelow X, HitsDoubledSquare z) := by
  rw [registered_iff_even_and_arithmetic_seeds]
  apply and_congr_right
  intro _
  constructor
  · intro all X z hz
    obtain ⟨_,w,positive,gate,eq⟩ := mem_paired_seeds.mp hz
    exact eq ▸ all w positive gate
  · intro all w pos gate
    exact all (pairedSeed w) _ (mem_paired_seeds.mpr ⟨le_rfl,w,pos,gate,rfl⟩)

#print axioms source_count_bound
#print axioms return_source_density_zero
#print axioms paired_seed_density_zero
#print axioms mem_paired_seeds
#print axioms registered_iff_even_and_sparse_seeds

end Erdos414.OrbitWidth
