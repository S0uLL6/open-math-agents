module

public import ReturnLastSource
public import CubicDivisorBound

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- An odd edge which jumps strictly over the cut without arriving at an even value. -/
def oddBypasses (t : ℕ) : Finset ℕ :=
  (Ico 1 (t^2)).filter fun n => n%2=1 ∧ (step n)%2=1 ∧ t^2<step n

/-- A finite odd-square hit, bounded by the value reached. -/
def oddSquareBy (Y a : ℕ) : Prop :=
  ∃ i ∈ range (Y+1), let v := step^[i] a; v≤Y ∧ v.sqrt%2=1 ∧ v=v.sqrt^2

instance (Y a : ℕ) : Decidable (oddSquareBy Y a) := by
  unfold oddSquareBy
  infer_instance

theorem odd_square_by_iff {a Y : ℕ} (pos : 0<a) :
    oddSquareBy Y a ↔ ∃ i s : ℕ, s%2=1 ∧ step^[i] a=s^2 ∧ s^2≤Y := by
  constructor
  · rintro ⟨i,_,h⟩
    obtain ⟨hv,ho,eq⟩ := h
    exact ⟨i,_,ho,eq,eq ▸ hv⟩
  · rintro ⟨i,s,odd,eq,small⟩
    have bound := iterate_lower pos i
    refine ⟨i,mem_range.mpr (by omega),?_⟩
    simp only [eq,Nat.sqrt_eq',odd,small,and_self]

theorem odd_bypass_offset {n t : ℕ} (odd : t%2=1) :
    n∈oddBypasses t ↔ ∃ d : ℕ, 0<d ∧ n+2*d=t^2 ∧
      2*d<n.divisors.card ∧ n.divisors.card%2=0 := by
  have ont := odd_square_residue odd
  simp only [oddBypasses,mem_filter,mem_Ico,step]
  constructor
  · rintro ⟨⟨_,sm⟩,sourceOdd,arr,over⟩
    exact ⟨(t^2-n)/2,by omega,by omega,by omega,by omega⟩
  · rintro ⟨d,dp,rel,big,even⟩
    exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩

/-- Cut sources occupy an explicit cubic-root band below the odd square. -/
theorem odd_bypass_band {n t : ℕ} (odd : t%2=1) (mem : n∈oddBypasses t) :
    ∃ d : ℕ, 0<d ∧ n+2*d=t^2 ∧ (2*d+1)^3≤96*t^2 := by
  obtain ⟨d,pos,eq,big,_⟩ := (odd_bypass_offset odd).mp mem
  exact ⟨d,pos,eq,(Nat.pow_le_pow_left big 3).trans ((divisor_cube_bound n).trans
    (Nat.mul_le_mul_left 96 (by omega)))⟩

private theorem square_at_flip {a : ℕ} (odd : a%2=1) (flip : (step a)%2=0) :
    ∃ s : ℕ, s%2=1 ∧ a=s^2 := by
  change (a+a.divisors.card)%2=0 at flip
  obtain ⟨s,eq⟩ := (low_divisor_shape a).1 (by omega)
  have prod : (s*s)%2=1 := by simpa only [←pow_two,←eq] using odd
  exact ⟨s,(odd_product_args prod).1,eq⟩

/-- Resolving only the strict odd bypasses resolves all lower odd starts by the
same maximum value, even when there are nonempty bypasses at every square. -/
theorem odd_square_cut_covers {t Y : ℕ} (rootOdd : t%2=1) (hY : t^2≤Y)
    (checked : ∀ n∈oddBypasses t, oddSquareBy Y n) {a : ℕ} (ao : a%2=1) (low : a≤t^2) :
    oddSquareBy Y a := by
  generalize hd : t^2-a=d
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    apply (odd_square_by_iff (by omega)).mpr
    by_cases atCut : a=t^2
    · exact ⟨0,t,rootOdd,atCut,hY⟩
    by_cases flips : (step a)%2=0
    · obtain ⟨s,so,eq⟩ := square_at_flip ao flips
      exact ⟨0,s,so,eq,eq ▸ low.trans hY⟩
    by_cases lands : step a≤t^2
    · have bigger := iterate_lower (by omega : 0<a) 1
      change a+1≤step a at bigger
      obtain ⟨i,s,so,eq,small⟩ :=
        (odd_square_by_iff (by omega : 0<step a)).mp
          (ih (t^2-step a) (by omega) (by omega) lands rfl)
      exact ⟨i+1,s,so,by simpa only [iterate_succ_apply] using eq,small⟩
    · have mem : a∈oddBypasses t := mem_filter.mpr
        ⟨mem_Ico.mpr ⟨by omega,by omega⟩,ao,by omega,by omega⟩
      exact (odd_square_by_iff (by omega)).mp (checked a mem)

private theorem bound_square_hits (S : Finset ℕ)
    (hits : ∀ n∈S, HitsOddSquare n) (pos : ∀ n∈S, 0<n) :
    ∃ Y : ℕ, ∀ n∈S, oddSquareBy Y n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S fresh ih =>
    obtain ⟨i,s,so,eq⟩ := hits a (mem_insert_self ..)
    obtain ⟨Y,all⟩ := ih (fun n hn => hits n (mem_insert_of_mem hn))
      (fun n hn => pos n (mem_insert_of_mem hn))
    refine ⟨max Y (s^2),fun n hn => (odd_square_by_iff (pos n hn)).mpr ?_⟩
    rcases mem_insert.mp hn with rfl | rest
    · exact ⟨i,s,so,eq,le_max_right ..⟩
    · obtain ⟨j,r,ro,er,hr⟩ := (odd_square_by_iff (pos n (mem_insert_of_mem rest))).mp (all n rest)
      exact ⟨j,r,ro,er,hr.trans (le_max_left ..)⟩

/-- Tests at unbounded square cuts, with unrestricted finite continuation height. -/
def OddCutCertificates : Prop :=
  ∀ B : ℕ, ∃ t Y : ℕ, B≤t ∧ t%2=1 ∧ t^2≤Y ∧ ∀ n∈oddBypasses t, oddSquareBy Y n

theorem odd_escape_iff_square_cuts : OddEscape ↔ OddCutCertificates := by
  constructor
  · intro escape B
    let t := 2*B+1
    have pos {n : ℕ} (mem : n∈oddBypasses t) : 0<n := (mem_Ico.mp (mem_filter.mp mem).1).1
    have hits {n : ℕ} (mem : n∈oddBypasses t) : HitsOddSquare n := by
      have o := (mem_filter.mp mem).2.1
      exact (odd_escape_iff_square o).mp (escape n (pos mem) o)
    obtain ⟨Y,all⟩ := bound_square_hits (oddBypasses t) (fun _ => hits) (fun _ => pos)
    refine ⟨t,max Y (t^2),by dsimp [t]; omega,by dsimp [t]; omega,le_max_right ..,?_⟩
    intro n hn
    obtain ⟨j,s,so,eq,small⟩ := (odd_square_by_iff (pos hn)).mp (all _ hn)
    exact (odd_square_by_iff (pos hn)).mpr ⟨j,s,so,eq,small.trans (le_max_left ..)⟩
  · intro cert a pos odd
    obtain ⟨t,Y,big,rootOdd,hY,all⟩ := cert a
    have bound : a≤t^2 := big.trans (Nat.le_self_pow (by decide : 2≠0) t)
    obtain ⟨i,s,so,eq,_⟩ := (odd_square_by_iff pos).mp (odd_square_cut_covers rootOdd hY all odd bound)
    exact (odd_escape_iff_square odd).mpr ⟨i,s,so,eq⟩

/-- The same odd escape assertion forces recurrent multiples of four on
every positive orbit, without any initial coalescence assumption. -/
theorem recurrent_four_iff_odd_escape :
    (∀ a : ℕ, 0<a → ∀ J : ℕ, ∃ k : ℕ, J≤k ∧ step^[k] a%4=0) ↔ OddEscape := by
  constructor
  · intro all a pos _
    obtain ⟨k,_,hit⟩ := all a pos 0
    exact ⟨k,by omega⟩
  · intro esc a pos J
    have evenHit {x : ℕ} (px : 0<x) : ∃ j : ℕ, step^[j] x%2=0 := by
      by_cases ev : x%2=0
      · exact ⟨0,ev⟩
      · exact esc x px (by omega)
    have hp := iterate_lower pos J
    obtain ⟨i,even⟩ := evenHit (by omega : 0<step^[J] a)
    let y := step^[i] (step^[J] a)
    have hp' : 0<y := by have := iterate_lower (by omega : 0<step^[J] a) i; dsimp [y]; omega
    have reach : ∃ l : ℕ, step^[l] y%4=0 := by
      by_contra! no
      have two := always_two_of_avoid_four (a:=y) even no
      have initial := two 0
      change y%4=2 at initial
      have eq : 2*(y/2)=y := by omega
      have trap := (double_trapped_iff (y/2)).mp (by rw [eq]; exact two)
      obtain ⟨l,ev⟩ := evenHit (show 0<y/2 by omega)
      have := trap l
      omega
    obtain ⟨l,hit⟩ := reach
    exact ⟨l+i+J,by omega,by simpa only [iterate_add_apply] using hit⟩

theorem registered_iff_four_and_square_cuts :
    (∀ n : ℕ, 200<n → Meets n 1) ↔ FourBasin ∧ OddCutCertificates :=
  registered_iff_four_and_odd_escape.trans (and_congr_right fun _ => odd_escape_iff_square_cuts)

private theorem divisor_count_two_le {n : ℕ} (big : 1<n) : 2≤n.divisors.card := by
  have h1 : 1∈n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hn : n∈n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have sub : ({1,n}:Finset ℕ)⊆n.divisors := by
    intro z h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl | rfl <;> assumption
  have h := card_le_card sub
  simpa [show 1≠n by omega] using h

private theorem prime_of_two_divisors {n : ℕ} (big : 1<n) (few : n.divisors.card≤2) : n.Prime := by
  by_contra nope
  have small := (Nat.not_prime_iff_minFac_lt big).mp nope
  have large := (Nat.minFac_prime (by omega : n≠1)).two_le
  have h1 : 1∈n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hp : n.minFac∈n.divisors := Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n,by omega⟩
  have hn : n∈n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have sub : ({1,n.minFac,n}:Finset ℕ)⊆n.divisors := by
    intro z h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  have h := card_le_card sub
  simp [show 1≠n by omega,show n.minFac≠n by omega,show 1≠n.minFac by omega] at h
  omega

theorem tau_even_between_squares {t n : ℕ} (low : (t-1)^2<n) (high : n<t^2) :
    n.divisors.card%2=0 := by
  by_contra! other
  obtain ⟨s,eq⟩ := (low_divisor_shape n).1 (by omega)
  by_cases small : s<t
  · have := Nat.pow_le_pow_left (show s≤t-1 by omega) 2; omega
  · have := Nat.pow_le_pow_left (show t≤s by omega) 2; omega

/-- At least three simultaneous prime conditions are necessary to seal a
single odd square. Arbitrarily large individually sealed squares would in
particular produce unbounded pairs of primes differing by four. -/
theorem empty_bypass_forces_prime_triple {t : ℕ} (big : 7≤t) (odd : t%2=1)
    (closed : oddBypasses t=∅) : (t-2).Prime ∧ (t+2).Prime ∧ (t^2-2).Prime := by
  have band : (t-1)^2+4<t^2 := by
    obtain ⟨u,et⟩ := Nat.exists_eq_add_of_le big
    rw [et,show 7+u-1=6+u by omega]
    nlinarith
  have cap (d : ℕ) (stepPos : 0<d) (short : 2*d≤4) :
      (t^2-2*d).divisors.card≤2*d := by
    by_contra! large
    have even := tau_even_between_squares (t:=t) (n:=t^2-2*d) (by omega) (by omega)
    have mem : (t^2-2*d)∈oddBypasses t :=
      (odd_bypass_offset odd).mpr ⟨d,stepPos,by omega,large,even⟩
    simp [closed] at mem
  have cap2 : (t^2-2).divisors.card≤2 := cap 1 (by decide) (by decide)
  have cap4 : (t^2-4).divisors.card≤4 := cap 2 (by decide) (by decide)
  have fac : t^2-4=(t-2)*(t+2) := by
    obtain ⟨u,et⟩ := Nat.exists_eq_add_of_le big
    rw [et,show 7+u-2=5+u by omega]
    have := Nat.sub_add_cancel (show 4≤(7+u)^2 by nlinarith)
    nlinarith
  have cop4 : (t-2).Coprime 4 :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 2
  have cop : (t-2).Coprime (t+2) := by
    rw [show t+2=4+(t-2) by omega]
    exact Nat.coprime_add_self_right.mpr cop4
  rw [fac,cop.card_divisors_mul] at cap4
  have left := divisor_count_two_le (n:=t-2) (by omega)
  have right := divisor_count_two_le (n:=t+2) (by omega)
  have twoLeft : (t-2).divisors.card≤2 := by
    have h := Nat.mul_le_mul_left (t-2).divisors.card right
    omega
  have twoRight : (t+2).divisors.card≤2 := by
    have h := Nat.mul_le_mul_right (t+2).divisors.card left
    omega
  exact ⟨prime_of_two_divisors (by omega) twoLeft,prime_of_two_divisors (by omega) twoRight,
    prime_of_two_divisors (by omega) cap2⟩

theorem empty_bypass_forces_three_dvd {t : ℕ} (big : 7≤t) (odd : t%2=1)
    (closed : oddBypasses t=∅) : 3∣t := by
  obtain ⟨left,right,_⟩ := empty_bypass_forces_prime_triple big odd closed
  have first : ¬3∣t-2 := fun h => by have := (Nat.dvd_prime left).mp h; omega
  have second : ¬3∣t+2 := fun h => by have := (Nat.dvd_prime right).mp h; omega
  have residues : t%3<3 := Nat.mod_lt _ (by decide)
  have reconstruct := Nat.div_add_mod t 3
  by_cases zero : t%3=0
  · exact Nat.dvd_of_mod_eq_zero zero
  by_cases one : t%3=1
  · exact False.elim (second ⟨t/3+1,by omega⟩)
  · exact False.elim (first ⟨t/3,by omega⟩)

#print axioms odd_bypass_offset
#print axioms odd_bypass_band
#print axioms odd_square_cut_covers
#print axioms odd_escape_iff_square_cuts
#print axioms recurrent_four_iff_odd_escape
#print axioms registered_iff_four_and_square_cuts
#print axioms empty_bypass_forces_prime_triple
#print axioms empty_bypass_forces_three_dvd

end Erdos414.OrbitWidth
