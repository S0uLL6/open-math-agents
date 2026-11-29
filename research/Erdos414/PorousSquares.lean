module

public import OddSquareCuts

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- Fix a full odd arithmetic progression on which every one of a prescribed
run of odd linear factors is divisible by a high prime power of its own. -/
private theorem prime_power_run (W D : ℕ) :
    ∃ M A : ℕ, 0<M ∧ ∀ x : ℕ, x ≡ A [MOD M] →
      x%2=1 ∧ ∀ j : ℕ, j<W → ∃ p : ℕ, p.Prime ∧ p^(D+1)∣x+2*j := by
  induction W with
  | zero => exact ⟨2,1,by decide,fun _ eq => ⟨eq,by omega⟩⟩
  | succ W ih =>
    obtain ⟨M,A,positive,previous⟩ := ih
    obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes (M+2*W+1)
    let q := p^(D+1)
    have pLarge : M<p := by omega
    have qLarge : 2*W<q := by
      have bound : p≤p^(D+1) := Nat.le_self_pow (by omega) p
      dsimp [q]; omega
    have cop : M.Coprime q :=
      (prime.coprime_iff_not_dvd.mpr (fun h => pLarge.not_ge (Nat.le_of_dvd positive h))).symm.pow_right _
    let r := Nat.chineseRemainder cop A (q-2*W)
    refine ⟨M*q,r.val,Nat.mul_pos positive (Nat.pow_pos prime.pos),?_⟩
    intro x eq
    have old : x≡A [MOD M] := (eq.of_dvd (dvd_mul_right M q)).trans r.property.1
    have new : x≡q-2*W [MOD q] := (eq.of_dvd (dvd_mul_left q M)).trans r.property.2
    refine ⟨(previous x old).1,?_⟩
    intro j lo
    by_cases high : j=W
    · subst j
      refine ⟨p,prime,Nat.modEq_zero_iff_dvd.mp ?_⟩
      have plus := new.add_right (2*W)
      rw [Nat.sub_add_cancel qLarge.le] at plus
      exact plus.trans Nat.modulus_modEq_zero
    · exact (previous x old).2 j (by omega)

private theorem many_divisors_of_power {p D n : ℕ} (prime : p.Prime) (dv : p^(D+1)∣n) (pos : 0<n) :
    D+2≤n.divisors.card := by
  have incl : (p^(D+1)).divisors⊆n.divisors := by
    intro y mem
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp mem).1.trans dv,pos.ne'⟩
  have h := card_le_card incl
  simpa only [Nat.divisors_prime_pow prime,card_map,card_range] using h

/-- Every cut in a run of L consecutive odd squares can have K distinct odd
bypasses, each overshooting its target by more than H. The starting root can
be taken beyond any B. -/
theorem arbitrary_porous_square_runs (L K H B : ℕ) :
    ∃ t : ℕ, B≤t ∧ t%2=1 ∧ ∀ i : ℕ, i<L → ∀ j : ℕ, 0<j → j≤K →
      let s := t+2*i; let n := s^2-(2*j)^2
      n∈oddBypasses s ∧ s^2+H<step n := by
  let D := (2*K)^2+H
  obtain ⟨M,A,positive,progression⟩ := prime_power_run (K+L+1) D
  let x := (B+D+3)*M+A
  have congr : x≡A [MOD M] := Nat.mul_modulus_add_modEq_iff.mpr Nat.ModEq.rfl
  obtain ⟨xo,cells⟩ := progression x congr
  have xl : B+D+3≤x := by
    have temp := Nat.le_mul_of_pos_right (B+D+3) positive
    dsimp [x]; omega
  let t := x+2*K
  refine ⟨t,by dsimp [t]; omega,by dsimp [t]; omega,?_⟩
  intro i iLimit j jPos jLimit
  let s := t+2*i
  let n := s^2-(2*j)^2
  change n∈oddBypasses s ∧ s^2+H<step n
  have sOdd : s%2=1 := by dsimp [s,t]; omega
  have offset : 0<(2*j)^2 := Nat.pow_pos (by omega)
  have delta : (2*j)^2≤(2*K)^2 := Nat.pow_le_pow_left (by omega) _
  have sb : D+3≤s := by dsimp [s,t]; omega
  have sl : (2*j)^2+2≤s := by dsimp [D] at sb; omega
  have squareGap : (s-1)^2+(2*j)^2<s^2 := by
    have back : s-1+1=s := by omega
    have eq : s^2=(s-1)^2+2*(s-1)+1 := by
      calc
        s^2 = (s-1+1)^2 := congrArg (·^2) back.symm
        _ = _ := by ring
    omega
  have lo : (s-1)^2<n := by dsimp [n]; omega
  have hi : n<s^2 := by dsimp [n]; omega
  have iden : n+(2*j)^2=s^2 := by dsimp [n]; omega
  have sf : 2*j≤s := by dsimp [s,t]; omega
  have factor : n=(s-2*j)*(s+2*j) := by
    have restore : s-2*j+2*j=s := Nat.sub_add_cancel sf
    have eq : (s-2*j)*(s+2*j)+(2*j)^2=s^2 := by
      let y := s-2*j
      change y*(s+2*j)+(2*j)^2=s^2
      have yes : s=y+2*j := restore.symm
      rw [yes]
      ring
    omega
  obtain ⟨p,prime,dv⟩ := cells (K+i-j) (by omega)
  have sm : x+2*(K+i-j)=s-2*j := by dsimp [s,t]; omega
  rw [sm] at dv
  have divides : p^(D+1)∣n := by rw [factor]; exact dv.trans (dvd_mul_right _ _)
  have many := many_divisors_of_power prime divides (show 0<n by omega)
  have even := tau_even_between_squares lo hi
  have evenOffset : (2*j)^2=2*(2*j^2) := by ring
  refine ⟨(odd_bypass_offset sOdd).mpr ⟨2*j^2,by omega,by omega,by dsimp [D] at many; omega,even⟩,?_⟩
  change s^2+H<n+n.divisors.card
  dsimp [D] at many
  omega

/-- Even the best of any bounded number of consecutive odd square cuts can
require arbitrarily many bypass trajectories, all overshooting by a chosen amount. -/
theorem unbounded_minimum_bypass_count (L K H B : ℕ) :
    ∃ t : ℕ, B≤t ∧ t%2=1 ∧ ∀ i : ℕ, i<L →
      K≤((oddBypasses (t+2*i)).filter (fun n => (t+2*i)^2+H<step n)).card := by
  obtain ⟨t,above,odd,per⟩ := arbitrary_porous_square_runs L K H B
  refine ⟨t,above,odd,?_⟩
  intro i low
  let s := t+2*i
  let f := fun j : ℕ => s^2-(2*j)^2
  let cuts := (oddBypasses s).filter (fun n => s^2+H<step n)
  have part {j : ℕ} (mem : j∈Icc 1 K) : f j∈cuts :=
    mem_filter.mpr (per i low j (mem_Icc.mp mem).1 (mem_Icc.mp mem).2)
  have positive {j : ℕ} (mem : j∈Icc 1 K) : 0<f j :=
    (mem_Ico.mp (mem_filter.mp (mem_filter.mp (part mem)).1).1).1
  have count : (Icc 1 K).card≤cuts.card := by
    apply card_le_card_of_injOn f (fun _ => part)
    intro j hj k hk same
    have posj := positive hj
    have posk := positive hk
    change s^2-(2*j)^2=s^2-(2*k)^2 at same
    change 0<s^2-(2*j)^2 at posj
    change 0<s^2-(2*k)^2 at posk
    have hpow : (2*j)^2=(2*k)^2 := by omega
    have eq := (Nat.pow_left_injective (by decide : 2≠0)) hpow
    omega
  simpa [cuts,s] using count

#print axioms arbitrary_porous_square_runs
#print axioms unbounded_minimum_bypass_count

end Erdos414.OrbitWidth
