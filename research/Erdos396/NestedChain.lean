module

public import NestedEndpoints

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- Arbitrarily high power-smoothness persists down an infinite family.
At each step all the previous site's full factors have already passed at
the next site, with any newly appended factors coprime to that old site. -/
theorem nested_smooth_chain (L w B T Q : ℕ) (hq : 0<Q) :
    ∃ X : ℕ→ℕ, StrictMono X ∧ ∀ j : ℕ,
      L<X j ∧ Q∣X j ∧ binomialAlignment L∣X j ∧
      ((X j-1).choose L∣(X (j+1)-1).choose L) ∧
      ((X j-1).choose L∣(X (j+1)).centralBinom) ∧
      ∀ s : ℕ, 0<s → s≤L →
        (X j-s).Coprime ((X (j+1)-s)/(X j-s)) ∧
        ∀ p : ℕ, p.Prime →
          (p≤B → (X j-s).factorization p+T≤(X j-s).centralBinom.factorization p) ∧
          (L<p → p∣X j-s → (p^((X j-s).factorization p))^w≤X j-s) := by
  classical
  have ap : 0<binomialAlignment L := pow_pos (Nat.factorial_pos _) _
  obtain ⟨D,R,dp,rp,all⟩ := simultaneous_primary_windows L w B T (Q*binomialAlignment L) (Nat.mul_pos hq ap)
  let F (t : ℕ) := D*(R*t)^R
  let Pos := {t : ℕ // 0<t}
  have rt (t : Pos) : 0<R*t.val := Nat.mul_pos rp t.property
  have rx (t : Pos) : R∣F t.val := (dvd_mul_right R t.val).trans
    ((dvd_pow_self (R*t.val) rp.ne').trans (dvd_mul_left _ D))
  have lx (t : Pos) : L<F t.val := (all _ (rt t)).1
  have align (t : Pos) : binomialAlignment L∣F t.val :=
    (dvd_mul_left _ Q).trans (all _ (rt t)).2.1
  have expand (t : Pos) : ∃ v : Pos, F t.val<F v.val ∧
      ((F t.val-1).choose L∣(F v.val-1).choose L) ∧
      ((F t.val-1).choose L∣(F v.val).centralBinom) ∧
      (∀ s : ℕ, 0<s → s≤L → (F t.val-s).Coprime ((F v.val-s)/(F t.val-s))) := by
    obtain ⟨u,big,div,carry,co⟩ := nested_single_choose (lx t) (rx t) (align t) 1
    have eq : F (t.val*u)=F t.val*u^R := by
      dsimp only [F]
      rw [←Nat.mul_assoc R t.val u,mul_pow,Nat.mul_assoc]
    refine ⟨⟨t.val*u,Nat.mul_pos t.property (by omega)⟩,?_,?_⟩
    · change F t.val<F (t.val*u)
      rw [eq]
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow rp.ne' big) (Nat.zero_lt_of_lt (lx t))
    · change ((F t.val-1).choose L∣(F (t.val*u)-1).choose L) ∧ _
      simpa only [eq] using (show ((F t.val-1).choose L∣(F t.val*u^R-1).choose L) ∧ _
        from ⟨div,carry,co⟩)
  choose next step using expand
  let param : ℕ→Pos := Nat.rec ⟨1,by decide⟩ (fun _ t => next t)
  let X (j : ℕ) := F (param j).val
  have evolve (j : ℕ) : param (j+1) = next (param j) := rfl
  have mono : StrictMono X := strictMono_nat_of_lt_succ (fun j => by
    dsimp only [X]; rw [evolve]; exact (step (param j)).1)
  refine ⟨X,mono,?_⟩
  intro j
  let t := param j
  have info := (all _ (rt t))
  have move := step t
  change L<F t.val ∧ Q∣F t.val ∧ binomialAlignment L∣F t.val ∧
    ((F t.val-1).choose L∣(F (param (j+1)).val-1).choose L) ∧ _
  rw [evolve]
  refine ⟨lx t,(dvd_mul_right Q _).trans info.2.1,align t,move.2.1,move.2.2.1,?_⟩
  intro s hs hsL
  exact ⟨move.2.2.2 s hs hsL,info.2.2 s hs hsL⟩

end Erdos396.LocalCarries
