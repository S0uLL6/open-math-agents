module

public import ReturnArithmetic

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- An exit from zero modulo four, or an entry into two modulo four from odd. -/
def ReturnSource (w : ℕ) : Prop :=
  (w%4=0 ∧ step w%4≠0) ∨ (w%2=1 ∧ step w%4=2)

instance (w : ℕ) : Decidable (ReturnSource w) := by unfold ReturnSource; infer_instance

def oddSeed (w : ℕ) : ℕ := if step w%2=1 then step w else step w/2

def pairedSeed (w : ℕ) : ℕ := 2*oddSeed w

theorem seed_is_odd {w : ℕ} (source : ReturnSource w) : oddSeed w%2=1 := by
  have bound : step w%4≠0 := by rcases source with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  unfold oddSeed
  split <;> omega

theorem paired_seed_two {w : ℕ} (source : ReturnSource w) : pairedSeed w%4=2 := by
  have odd := seed_is_odd source
  unfold pairedSeed
  omega

/-- Every possible exit source is an even square, an explicitly tested prime
times a square divisible by four, or an odd square whose root has even Ω. -/
theorem return_source_iff {w : ℕ} (positive : 0<w) :
    ReturnSource w ↔
      (∃ s : ℕ, s%2=0 ∧ w=s^2) ∨
      (w%4=0 ∧ w.divisors.card%4=2 ∧ ∃ p s : ℕ, p.Prime ∧ w=p*s^2) ∨
      (∃ s : ℕ, s%2=1 ∧ s.primeFactorsList.length%2=0 ∧ w=s^2) := by
  constructor
  · intro gate
    rcases gate with ⟨four,leaves⟩ | ⟨odd,two⟩
    · change (w+w.divisors.card)%4≠0 at leaves
      by_cases one : w.divisors.card%2=1
      · obtain ⟨s,eq⟩ := (low_divisor_shape w).1 one
        have par : s%2=0 := by
          by_contra! other
          have z := odd_square_residue (s:=s) (by omega)
          omega
        exact Or.inl ⟨s,par,eq⟩
      · have two : w.divisors.card%4=2 := by omega
        exact Or.inr (Or.inl ⟨four,two,(low_divisor_shape w).2 two⟩)
    · have tau : w.divisors.card%2=1 := by change (w+w.divisors.card)%4=2 at two; omega
      obtain ⟨s,eq⟩ := (low_divisor_shape w).1 tau
      have so : s%2=1 := by
        have square : (s*s)%2=1 := by simpa only [eq,pow_two] using odd
        exact (odd_product_args square).1
      exact Or.inr (Or.inr ⟨s,so,(odd_square_successor so).2.mp (eq ▸ two),eq⟩)
  · rintro (⟨s,se,eq⟩ | ⟨four,tau,_,_,_,_⟩ | ⟨s,so,omegaEven,eq⟩)
    · subst w
      have sp : 0<s := by
        by_contra! zero
        have sz : s=0 := by omega
        simp [sz] at positive
      have count := square_tau_mod_four s sp
      change (s^2).divisors.card%4=(2*s.primeFactorsList.length+1)%4 at count
      have four : s^2%4=0 := by
        have eq : s=2*(s/2) := by omega
        rw [eq,show (2*(s/2))^2=4*(s/2)^2 by ring]
        simp
      exact Or.inl ⟨four,by unfold step; omega⟩
    · exact Or.inl ⟨four,by unfold step; omega⟩
    · subst w
      have residue := odd_square_residue so
      exact Or.inr ⟨by omega,(odd_square_successor so).2.mpr omegaEven⟩

/-- Starting from a multiple of four with no subsequent return, locate the actual
entrance whose odd seed never escapes. -/
theorem missed_return_has_seed {a : ℕ} (four : a%4=0)
    (none : ∀ k : ℕ, 0<k → step^[k] a%4≠0) :
    ∃ j : ℕ, ReturnSource (step^[j] a) ∧ AlwaysOdd (oddSeed (step^[j] a)) := by
  let y := step a
  have first : y%4≠0 := none 1 (by decide)
  have gate : ReturnSource a := Or.inl ⟨four,first⟩
  have tail (k : ℕ) : step^[k] y%4≠0 := by
    change step^[k] (step a)%4≠0
    rw [←iterate_succ_apply step k a]
    exact none (k+1) (by omega)
  by_cases odd : y%2=1
  · by_cases stuck : AlwaysOdd y
    · refine ⟨0,gate,?_⟩
      change AlwaysOdd (if y%2=1 then y else y/2)
      rwa [if_pos odd]
    · obtain ⟨k,even⟩ := find_even_of_not_odd stuck
      let P (i : ℕ) := step^[i] y%2=0
      have existsEven : ∃ i : ℕ, P i := ⟨k,even⟩
      let i := Nat.find existsEven
      have exit : step^[i] y%2=0 := Nat.find_spec existsEven
      have ip : 0 < i := by
        by_contra! iz
        have zero : i=0 := by omega
        rw [zero] at exit
        change y%2=0 at exit
        omega
      let w := step^[i-1] y
      let z := step^[i] y
      have before : w%2=1 := by
        by_contra! other
        have too : i ≤ i-1 := Nat.find_min' existsEven (show P (i-1) by change w%2=0; omega)
        omega
      have edge : step w=z := by
        change step (step^[i-1] y)=step^[i] y
        rw [←iterate_succ_apply' step (i-1) y,show (i-1).succ=i by omega]
      have zv : z%4=2 := by have h := tail i; change z%4≠0 at h; change z%2=0 at exit; omega
      have standing : AlwaysTwo z := always_two_of_avoid_four exit (fun t => by
        change step^[t] (step^[i] y)%4≠0
        rw [←iterate_add_apply]
        exact tail _)
      have norm : 2*(z/2)=z := by omega
      have oddStuck := (double_trapped_iff (z/2)).mp (by rw [norm]; exact standing)
      have iw : step^[i] a=w := by
        change step^[i] a=step^[i-1] (step a)
        rw [←iterate_succ_apply step (i-1) a,show (i-1).succ=i by omega]
      refine ⟨i,?_,?_⟩
      · rw [iw]
        exact Or.inr ⟨before,edge ▸ zv⟩
      · rw [iw]
        simp only [oddSeed,edge,if_neg (show z%2≠1 by omega)]
        exact oddStuck
  · have ze : y%2=0 := by omega
    have two : y%4=2 := by omega
    have standing := always_two_of_avoid_four ze tail
    have norm : 2*(y/2)=y := by omega
    have stay := (double_trapped_iff (y/2)).mp (by rw [norm]; exact standing)
    refine ⟨0,gate,?_⟩
    change AlwaysOdd (if y%2=1 then y else y/2)
    rwa [if_neg odd]

/-- On any orbit which has reached a multiple of four, further returns are
equivalent to the paired tests generated by that orbit. -/
theorem four_recurrence_iff_paired_tests {a : ℕ} (visited : ∃ k : ℕ, step^[k] a%4=0) :
    (∀ J : ℕ, ∃ k : ℕ, J≤k ∧ step^[k] a%4=0) ↔
      ∀ j : ℕ, ReturnSource (step^[j] a) → HitsDoubledSquare (pairedSeed (step^[j] a)) := by
  constructor
  · intro returns j gate
    apply (paired_square_iff (seed_is_odd gate)).mpr
    intro stuck
    let w := step^[j] a
    let y := step w
    have eqY : y=step^[j+1] a := (iterate_succ_apply' step j a).symm
    change AlwaysOdd (if y%2=1 then y else y/2) at stuck
    obtain ⟨k,late,four⟩ := returns (j+1)
    let d := k-(j+1)
    have shift : step^[d] y=step^[k] a := by
      rw [eqY,←iterate_add_apply,show d+(j+1)=k by dsimp [d]; omega]
    by_cases odd : y%2=1
    · have hold : AlwaysOdd y := by simpa only [oddSeed,if_pos odd] using stuck
      have res := hold d
      rw [shift] at res
      omega
    · have hold : AlwaysOdd (y/2) := by simpa only [oddSeed,if_neg odd] using stuck
      have eq : 2*(y/2)=y := by omega
      have standing := (double_trapped_iff (y/2)).mpr hold
      rw [eq] at standing
      have res := standing d
      rw [shift] at res
      omega
  · intro tested J
    induction J with
    | zero => obtain ⟨k,four⟩ := visited; exact ⟨k,Nat.zero_le _,four⟩
    | succ J ih =>
      obtain ⟨j,high,four⟩ := ih
      by_cases next : J+1≤j
      · exact ⟨j,next,four⟩
      · by_contra! never
        have none (t : ℕ) (pos : 0<t) : step^[t] (step^[j] a)%4≠0 := by
          rw [←iterate_add_apply]
          exact never _ (by omega)
        obtain ⟨t,gate,stuck⟩ := missed_return_has_seed four none
        rw [←iterate_add_apply] at gate stuck
        exact ((paired_square_iff (seed_is_odd gate)).mp (tested _ gate)) stuck

theorem main_returns_iff_paired_square_tests :
    MainReturnsFour ↔ ∀ j : ℕ, ReturnSource (step^[j] 1) → HitsDoubledSquare (pairedSeed (step^[j] 1)) :=
  four_recurrence_iff_paired_tests ⟨2,by decide⟩

theorem odd_prime_source {p : ℕ} (prime : p.Prime) (odd : p%2=1) :
    ReturnSource (4*p) ∧ pairedSeed (4*p)=4*p+6 := by
  have cop : (4:ℕ).Coprime p := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left 2
  have cp : p.divisors.card=2 := by
    have h : (p^1).divisors.card=2 := by rw [Nat.divisors_prime_pow prime,card_map,card_range]
    simpa using h
  have size : (4*p).divisors.card=6 := by rw [cop.card_divisors_mul,cp]; decide
  have edge : step (4*p)=4*p+6 := by simp only [step,size]
  refine ⟨Or.inl ⟨by omega,by rw [edge]; omega⟩,?_⟩
  simp only [pairedSeed,oddSeed,edge,if_neg (show (4*p+6)%2≠1 by omega)]
  omega

theorem registered_iff_even_and_arithmetic_seeds :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      EvenBasin ∧ (∀ w : ℕ, 0<w → ReturnSource w → HitsDoubledSquare (pairedSeed w)) := by
  constructor
  · intro all
    refine ⟨(registered_iff_even_and_four_returns.mp all).1,?_⟩
    intro w pos gate
    have odd := seed_is_odd gate
    exact (paired_square_iff odd).mpr (full_excludes_odd_trap all (by omega))
  · rintro ⟨even,tests⟩
    apply registered_iff_even_and_four_returns.mpr
    refine ⟨even,main_returns_iff_paired_square_tests.mpr ?_⟩
    intro j gate
    have h := iterate_lower (by decide : 0<1) j
    exact tests _ (by omega) gate

#print axioms paired_seed_two
#print axioms return_source_iff
#print axioms missed_return_has_seed
#print axioms main_returns_iff_paired_square_tests
#print axioms odd_prime_source
#print axioms registered_iff_even_and_arithmetic_seeds

end Erdos414.OrbitWidth
