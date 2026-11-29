import research.Erdos835.Johnson.DistanceParity

/-! A geometric obstruction for three minimum components, beyond comparisons
of repeated edges connecting the same two components. -/

namespace Erdos835Links

open Finset

def blockDistance {α : Type*} [DecidableEq α] (A B : Finset α) : ℕ :=
  A.card-(A ∩ B).card

private theorem triangle_bits :
    ∀ a b c d e f x y z : Bool, a ≠ b → c ≠ d → e ≠ f →
      c = (b != x) → e = (d != y) → a = (f != z) → ((x != y) != z) = true := by
  intro a b c d e f x y z ab cd ef cx ey az
  cases x <;> cases y <;> cases z <;> cases b <;> cases d <;> cases f <;> simp_all

private theorem expected_bit (b : Bool) (n : ℕ) :
    distanceSide b n = (b != decide (Odd n)) := by
  by_cases h : Even n
  · have no : ¬Odd n := Nat.not_odd_iff_even.mpr h
    cases b <;> simp [distanceSide,h,no]
  · have odd := Nat.not_even_iff_odd.mp h
    cases b <;> simp [distanceSide,h,odd]

private theorem triangle_lengths (a b c d e f : Bool) (x y z : ℕ)
    (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f)
    (xb : c = distanceSide b x) (yd : e = distanceSide d y) (zf : a = distanceSide f z) :
    Odd (x+y+z) := by
  rw [expected_bit] at xb yd zf
  have h := triangle_bits _ _ _ _ _ _ _ _ _ ab cd ef xb yd zf
  by_cases hx : Odd x <;> by_cases hy : Odd y <;> by_cases hz : Odd z <;>
    simp [hx,hy,hz] at h <;> simp only [Nat.odd_iff] at * <;> omega

private theorem recolor {k : ℕ} {d : Paint k} {l : Fin (k+1)}
    {Q : Finset (Finset (Ground k))} {old : Finset (Ground k) → Bool}
    (q : BipartiteVacantFamily d l Q old) {s} (hs : OrdinaryFlags d s) :
    BipartiteVacantFamily d l Q (fun B => s B l) := by
  refine ⟨q.contained,q.closed,?_⟩
  intro A ha B hb adj
  have p := (mem_vacantBlocks d l A).mp (q.contained ha)
  have r := (mem_vacantBlocks d l B).mp (q.contained hb)
  exact hs.across A B p.1 r.1 adj l p.2 r.2

/-- On the middle layer the perimeter of three blocks is the number of
ground points at which their three membership bits are not all identical. -/
theorem triangle_perimeter {α : Type*} [DecidableEq α] (A B C : Finset α)
    (ab : A.card = B.card) (bc : B.card = C.card) :
    blockDistance A B + blockDistance B C + blockDistance C A =
      ((A ∪ B) ∪ C).card - ((A ∩ B) ∩ C).card := by
  have u := card_union_add_card_inter A B
  have v := card_union_add_card_inter (A ∪ B) C
  have w := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h₁ : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by ext x; simp only [mem_inter,mem_union]; tauto
  have h₂ : (A ∩ C) ∩ (B ∩ C) = (A ∩ B) ∩ C := by ext x; simp only [mem_inter]; tauto
  rw [h₁] at v
  rw [h₂] at w
  have e₁ := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  have e₂ := card_le_card (inter_subset_left (s₁ := B) (s₂ := C))
  have e₃ := card_le_card (inter_subset_left (s₁ := A) (s₂ := C))
  simp only [blockDistance,inter_comm C A]
  omega

/-- A globally liftable configuration of three pairwise meeting minimum
components forces an odd geometric perimeter for any three coupling blocks. -/
theorem minimum_triangle_obstruction {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (d : Paint k)
    (hw : ∃ c : Paint k, Witness k c d) {i j l : Fin (k+1)}
    (ij : i ≠ j) (jl : j ≠ l) (li : l ≠ i)
    {P Q R : Finset (Finset (Ground k))} {p q r : Finset (Ground k) → Bool}
    (pp : BipartiteVacantFamily d i P p) (qq : BipartiteVacantFamily d j Q q)
    (rr : BipartiteVacantFamily d l R r)
    (pm : P.card = 2^(k-1)) (qm : Q.card = 2^(k-1)) (rm : R.card = 2^(k-1))
    (A B C : Finset (Ground k)) (ap : A ∈ P) (aq : A ∈ Q)
    (bq : B ∈ Q) (br : B ∈ R) (cr : C ∈ R) (cp : C ∈ P) :
    Odd (((A ∪ B) ∪ C).card - ((A ∩ B) ∩ C).card) := by
  obtain ⟨hd,s,hs⟩ := (witness_iff_ordinary_flags hk ho d).1 hw
  have h₁ := (mem_vacantBlocks d i A).mp (pp.contained ap)
  have h₂ := (mem_vacantBlocks d j B).mp (qq.contained bq)
  have h₃ := (mem_vacantBlocks d l C).mp (rr.contained cr)
  rw [← triangle_perimeter A B C (h₁.1.trans h₂.1.symm) (h₂.1.trans h₃.1.symm)]
  apply triangle_lengths (s A i) (s A j) (s B j) (s B l) (s C l) (s C i)
  · exact hs.within A h₁.1 i h₁.2 j ((mem_vacantBlocks d j A).mp (qq.contained aq)).2 ij
  · exact hs.within B h₂.1 j h₂.2 l ((mem_vacantBlocks d l B).mp (rr.contained br)).2 jl
  · exact hs.within C h₃.1 l h₃.2 i ((mem_vacantBlocks d i C).mp (pp.contained cp)).2 li
  · exact minimum_distance_side hk d hd j Q _ (recolor qq hs) qm aq bq
  · exact minimum_distance_side hk d hd l R _ (recolor rr hs) rm br cr
  · exact minimum_distance_side hk d hd i P _ (recolor pp hs) pm cp ap

#print axioms triangle_perimeter
#print axioms minimum_triangle_obstruction

end Erdos835Links
