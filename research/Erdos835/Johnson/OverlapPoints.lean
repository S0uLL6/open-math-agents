import research.Erdos835.Johnson.DistanceParity

/-! Conditional sign statistics on the intersection of two one-label trades. -/

namespace Erdos835Links

open Finset

def relativeStratum {α : Type*} [DecidableEq α] (Q R : Finset (Finset α))
    (s t : Finset α → Bool) (same : Bool) : Finset (Finset α) :=
  (Q ∩ R).filter (fun A => (s A == t A) = same)

theorem relative_stratum_closed {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1))
    (d : Paint k) (hd : ProperFaces d) {l j : Fin (k+1)}
    {Q R : Finset (Finset (Ground k))} {s t : Finset (Ground k) → Bool}
    (q : BipartiteVacantFamily d l Q s) (r : BipartiteVacantFamily d j R t) (same : Bool)
    (A : Finset (Ground k)) (ha : A ∈ relativeStratum Q R s t same) :
    Aᶜ ∈ relativeStratum Q R s t same := by
  obtain ⟨hab,hval⟩ := mem_filter.mp ha
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hab
  have a := vacant_component_obstruction hk ho d hd l Q s q A h₁
  have b := vacant_component_obstruction hk ho d hd j R t r A h₂
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨a.1,b.1⟩,?_⟩
  cases hsa : s A <;> cases hta : t A <;> cases hsc : s Aᶜ <;> cases htc : t Aᶜ <;> simp_all

private theorem reflect_filter_card {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset (Finset α)) (closed : ∀ A ∈ P, Aᶜ ∈ P)
    (f g : Finset α → Prop) [DecidablePred f] [DecidablePred g]
    (swap : ∀ A ∈ P, f A ↔ g Aᶜ) : (P.filter f).card = (P.filter g).card := by
  apply card_bij (fun A _ => Aᶜ)
  · intro A ha
    obtain ⟨hp,hf⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨closed A hp,(swap A hp).1 hf⟩
  · intro A _ B _ he
    simpa using congrArg (fun C : Finset α => Cᶜ) he
  · intro B hb
    obtain ⟨hp,hg⟩ := mem_filter.mp hb
    have hc := closed B hp
    exact ⟨Bᶜ,mem_filter.mpr ⟨hc,(swap Bᶜ hc).2 (by simpa using hg)⟩,compl_compl B⟩

/-- An odd-order point-parity test cuts *each* sign stratum in half, even
when it has both consistent and inconsistent partners. -/
theorem odd_probe_half {α : Type*} [Fintype α] [DecidableEq α] (P : Finset (Finset α))
    (closed : ∀ A ∈ P, Aᶜ ∈ P) (S : Finset α) (odd : Odd S.card) :
    2 * (P.filter (fun A => Odd (A ∩ S).card)).card = P.card := by
  have swap (A : Finset α) (_ : A ∈ P) : Odd (A ∩ S).card ↔ ¬Odd (Aᶜ ∩ S).card := by
    have he : Aᶜ ∩ S = S \ A := by ext x; simp [mem_sdiff,and_comm]
    have cnt := card_sdiff_add_card_inter S A
    rw [inter_comm S A] at cnt
    rw [he]
    simp only [Nat.odd_iff] at odd ⊢
    omega
  have h := reflect_filter_card P closed (fun A => Odd (A ∩ S).card) (fun A => ¬Odd (A ∩ S).card) swap
  have total := P.card_filter_add_card_filter_not (fun A => Odd (A ∩ S).card)
  omega

/-- A one-point test on either signed stratum has precisely half its size. -/
theorem stratum_point_half {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1))
    (d : Paint k) (hd : ProperFaces d) {l j : Fin (k+1)}
    {Q R : Finset (Finset (Ground k))} {s t : Finset (Ground k) → Bool}
    (q : BipartiteVacantFamily d l Q s) (r : BipartiteVacantFamily d j R t) (same : Bool)
    (x : Ground k) :
    2 * ((relativeStratum Q R s t same).filter (x ∈ ·)).card = (relativeStratum Q R s t same).card := by
  let P := relativeStratum Q R s t same
  have closed := relative_stratum_closed hk ho d hd q r same
  have h := reflect_filter_card P closed (fun A => x ∈ A) (fun A => x ∉ A) (by simp)
  have total := P.card_filter_add_card_filter_not (fun A => x ∈ A)
  change 2*(P.filter (x ∈ ·)).card = P.card
  omega

/-- Two-point tests have two equal-diagonal pairs of cells. Only one
independent joint count remains once the stratum size is known. -/
theorem two_point_cells {α : Type*} [Fintype α] [DecidableEq α] (P : Finset (Finset α))
    (closed : ∀ A ∈ P, Aᶜ ∈ P) (x y : α) :
    (P.filter (fun A => x ∈ A ∧ y ∈ A)).card = (P.filter (fun A => x ∉ A ∧ y ∉ A)).card ∧
    (P.filter (fun A => x ∈ A ∧ y ∉ A)).card = (P.filter (fun A => x ∉ A ∧ y ∈ A)).card := by
  constructor <;> apply reflect_filter_card P closed <;> simp

#print axioms relative_stratum_closed
#print axioms odd_probe_half
#print axioms stratum_point_half
#print axioms two_point_cells

end Erdos835Links
