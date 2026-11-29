module
public import JointLocalSieve
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.GCD.BigOperators
public section

namespace Erdos242Egyptian

open Finset

private theorem congruent_prime_product {a b : ℕ} (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime) (hc : ∀ q∈Q, a ≡ b [MOD q]) :
    a ≡ b [MOD ∏ q ∈ Q, q] := by
  classical
  induction Q using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one (a:=a) (b:=b))
  | @insert q Q hn ih =>
    have hsmall : ∀ r ∈ Q, r.Prime := fun r h => hQ r (mem_insert_of_mem h)
    have pr := hQ q (mem_insert_self ..)
    have hcop : q.Coprime (∏ r ∈ Q, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      pr.coprime_iff_not_dvd.mpr fun h =>
        hn (((Nat.prime_dvd_prime_iff_eq pr (hsmall r hr)).mp h) ▸ hr)
    rw [prod_insert hn]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨hc q (mem_insert_self ..), ih hsmall fun r hr => hc r (mem_insert_of_mem hr)⟩

/-- Any finite choice of local sets gives an unconditional bound valid for
every cutoff, by counting residue tuples with a fixed period quotient. -/
theorem finite_local_count {N : ℕ} {A Q : Finset ℕ} (R : ℕ → Finset ℕ)
    (hA : A ⊆ range N) (hQ : ∀ q∈Q, q.Prime) (hu : ∀ q∈Q, Nat.Coprime 1260 q)
    (hr : ∀ k∈A, ∀ q∈Q, (1260*k+1)%q ∈ R q) :
    A.card ≤ (N/(∏ q ∈ Q, q)+1) * ∏ q ∈ Q, (R q).card := by
  classical
  let U := ∏ q ∈ Q, q
  let F (k : ℕ) := (k/U, fun q : Q => (1260*k+1)%q.val)
  have hcop : Nat.Coprime 1260 U := Nat.coprime_prod_right_iff.mpr hu
  have hinj : Set.InjOn F A := by
    intro a _ b _ hab
    have hquot : a/U=b/U := congrArg Prod.fst hab
    have hw (q) (hq : q∈Q) : 1260*a+1 ≡ 1260*b+1 [MOD q] :=
      congrFun (congrArg Prod.snd hab) ⟨q,hq⟩
    have hmod : a%U=b%U := Nat.ModEq.cancel_left_of_coprime hcop.symm
      (Nat.ModEq.add_right_cancel' 1 (congruent_prime_product Q hQ hw))
    calc a = a%U+U*(a/U) := (Nat.mod_add_div _ _).symm
         _ = b%U+U*(b/U) := by rw [hmod,hquot]
         _ = b := Nat.mod_add_div _ _
  have hs : A.image F ⊆ (range (N/U+1)) ×ˢ (Fintype.piFinset fun q : Q => R q.val) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    have hle : k/U≤N/U := Nat.div_le_div_right (mem_range.mp (hA hk)).le
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [F]; omega),
      Fintype.mem_piFinset.mpr fun q => hr k hk q.val q.prop⟩
  calc
    A.card = (A.image F).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hs
    _ = _ := by
      rw [card_product,card_range,Fintype.card_piFinset,← Q.attach_eq_univ,prod_attach (f:=fun q : ℕ => (R q).card)]

/-- The k<N satisfying all the registered conditions and failing all three
prescribed first denominators, beyond the chosen small-prime range. -/
noncomputable def jointExceptions (N cutoff : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun k => 0<k ∧ cutoff<1260*k+1 ∧
    (1260*k+1).Prime ∧ Sieve (1260*k+1) ∧ FirstThreeFail k

theorem coprime_1260_of_prime_gt {q : ℕ} (pr : q.Prime) (hg : 14<q) :
    Nat.Coprime 1260 q := by
  apply Nat.Coprime.symm
  apply pr.coprime_iff_not_dvd.mpr
  rw [show 1260=2*(2*(3*(3*(5*7)))) by decide]
  simp only [pr.dvd_mul, Nat.prime_dvd_prime_iff_eq pr Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq pr Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 7)]
  omega

/-- For the three-denominator intersection the finite upper bound carries
all simultaneous local factors q−ν(q), with no independence assumption. -/
theorem joint_exception_count (N cutoff : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ 14<q ∧ q≤cutoff) :
    (jointExceptions N cutoff).card ≤
      (N/(∏ q ∈ Q, q)+1) * ∏ q ∈ Q, (q-localWeight q) := by
  classical
  have cop (q) (hq : q∈Q) : Nat.Coprime 1260 q :=
    coprime_1260_of_prime_gt (hQ q hq).1 (hQ q hq).2.1
  have ha := finite_local_count (A:=jointExceptions N cutoff) jointClasses
    (filter_subset ..) (fun q hq => (hQ q hq).1) cop (by
      intro k hk q hq
      obtain ⟨hpos,hlarge,hp,hs,hf⟩ := (mem_filter.mp hk).2
      obtain ⟨pr,hg,hle⟩ := hQ q hq
      exact joint_allowed_of_failure hpos hp hs hf pr hg (hle.trans_lt hlarge).ne)
  simpa only [prod_congr rfl (fun q hq => joint_classes_card (hQ q hq).2.1)] using ha

#print axioms finite_local_count
#print axioms joint_exception_count

end Erdos242Egyptian
