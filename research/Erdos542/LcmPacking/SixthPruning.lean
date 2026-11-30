module
public import SixthCore
public import OddTail

public section
open Finset
namespace Erdos542Packing.SixthPruning
open SixthOptimum ParityStrip QuotientProfile JointLevels

/-- On the core side of the seventh cut, the only positive even gains
come from the half-open interval where the doubled quotient is 21. -/
theorem even_core_gain {n a : ℕ} (ap : 0<a) (al : 7*a≤n) (even : a%2=0)
    (positive : 0<gain n a) :
    n/a=10 ∧ 21*a≤2*n ∧ gain n a=(23/1260:ℚ)/a := by
  have jmin := (Nat.le_div_iff_mul_le ap).mpr al
  have an : a≤n := by omega
  have ex := even_excess ap an even
  change (0:ℚ)<1/a-charge n a at positive
  have q : n/a=10 := by
    by_contra h
    rw [allowance,if_neg (by omega),if_neg (by omega),if_neg h,zero_div] at ex
    linarith
  let d := a/2
  have dpos : 0<d := by dsimp [d]; omega
  have ad : d*2=a := by dsimp [d]; omega
  have split : n/d=20 ∨ n/d=21 := by
    have h : n/d/2=10 := by rw [Nat.div_div_eq_div_mul,ad,q]
    omega
  have rat : (d:ℚ)*2=a := by exact_mod_cast ad
  have form : gain n a = (1-(top (n/a)+stripMass (n/d)))/a := by
    unfold gain charge reduced
    rw [if_pos even]
    change (1:ℚ)/a-(top (n/a)/a+stripMass (n/d)/d/2)=_
    rw [div_div,rat,←add_div,←sub_div]
  rcases split with h|h
  · have neg : (1-top 10-stripMass 20:ℚ)≤0 := by decide +kernel
    have bad : gain n a≤0 := by
      rw [form,q,h]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact (not_lt_of_ge bad positive).elim
  · have ge := (Nat.le_div_iff_mul_le dpos).mp h.ge
    have value : (1-(top 10+stripMass 21):ℚ)=23/1260 := by decide +kernel
    exact ⟨q,by omega,by rw [form,q,h,value]⟩

/-- The deep odd reciprocal mass is unchanged when taking the completion
through quotient six. Every new denominator lies above the seventh cut. -/
theorem completion_deep_mass {n : ℕ} {B A : Finset ℕ} (incl : B⊆A)
    (shallow : ∀ a∈A, a∉B → n<7*a) :
    A.filter (fun a => a%2=1 ∧ 11*a≤n) =
      B.filter (fun a => a%2=1 ∧ 11*a≤n) := by
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨am,odd,low⟩
    refine ⟨?_,odd,low⟩
    by_contra h
    have := shallow a am h
    omega
  · rintro ⟨bm,odd,low⟩
    exact ⟨incl bm,odd,low⟩

/-- Nonpositive deep terms can be omitted. A failing optimum needs
positive odd mass at quotient eleven and beyond, with the even part
of its core confined to the upper half of quotient ten. -/
@[expose] def positiveCoreBound : Prop := ∀ (n : ℕ) (B : Finset ℕ), 1000000≤n →
  (∀ b∈B, 0<b ∧ 7*b≤n ∧ n<b*b ∧ 0<gain n b ∧ (b%2=1 ∨ 21*b≤2*n ∧ n/b=10)) →
  (1/1000:ℚ)<∑ b∈B.filter (fun b => b%2=1 ∧ 11*b≤n),(1:ℚ)/b →
  separated n B → score n B≤1

theorem large_core_iff_positive : SixthCore.largeCoreBound ↔ positiveCoreBound := by
  constructor
  · intro h n B hn shape mass sep
    have nonempty : (B.filter (fun b => b%2=1 ∧ 11*b≤n)).Nonempty := by
      by_contra! empty
      rw [empty,sum_empty] at mass
      norm_num at mass
    obtain ⟨b,mem⟩ := nonempty
    exact h n B hn ⟨b,(mem_filter.mp mem).1,(mem_filter.mp mem).2.2⟩
      (fun a ha => ⟨(shape a ha).1,(shape a ha).2.1,(shape a ha).2.2.1⟩) sep
  · intro h n B hn _ shape sep
    have sub : B⊆Icc 1 n := fun a ha =>
      mem_Icc.mpr ⟨(shape a ha).1,by have e := (shape a ha).2.1; omega⟩
    obtain ⟨A,BA,An,sepA,shallow,attained⟩ := attains sub sep
    let C := B.filter (fun b => 0<gain n b)
    have CB : C⊆B := filter_subset _ _
    have CA : C⊆A := CB.trans BA
    have Cn : C⊆Icc 1 n := CB.trans sub
    have sepC : separated n C := fun a ha b hb ne => sep a (CB ha) b (CB hb) ne
    have upperA := upper_of_positive_deep CA An sepA (fun a am missing pos =>
      shallow a am (fun bm => missing (mem_filter.mpr ⟨bm,pos⟩)))
    rw [attained] at upperA
    have allC (c : ℕ) (cm : c∈C) :
        0<c ∧ 7*c≤n ∧ n<c*c ∧ 0<gain n c ∧
          (c%2=1 ∨ 21*c≤2*n ∧ n/c=10) := by
      obtain ⟨p,j,s⟩ := shape c (CB cm)
      have pos := (mem_filter.mp cm).2
      refine ⟨p,j,s,pos,?_⟩
      by_cases even : c%2=0
      · obtain ⟨q,half,_⟩ := even_core_gain p j even pos
        exact .inr ⟨half,q⟩
      · exact .inl (by omega)
    have target : score n C≤1 := by
      by_contra! failure
      obtain ⟨D,CD,Dn,sepD,high,eq⟩ := attains Cn sepC
      have cap := OddTail.reciprocal_tail hn D Dn sepD
      rw [eq,completion_deep_mass CD high] at cap
      have mass : (1/1000:ℚ)<∑ b∈C.filter (fun b => b%2=1 ∧ 11*b≤n),(1:ℚ)/b := by
        linarith
      exact (not_lt_of_ge (h n C hn allC mass sepC)) failure
    exact upperA.trans target

theorem large_registered_iff_positive_core : FourthCore.largeRegistered ↔ positiveCoreBound :=
  SixthCore.large_registered_iff_core.trans large_core_iff_positive

/-- Deleting core denominators can unlock shallow candidates. The old
score therefore exceeds the new score by at most the signed removed gain. -/
theorem score_le_after_deleting {n : ℕ} {C B : Finset ℕ} (sub : C⊆B) :
    score n B≤score n C+∑ a∈B \ C,gain n a := by
  classical
  have cand : candidates n B ⊆ candidates n C := by
    intro a ha
    obtain ⟨range,pos,against⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨range,pos,fun b hb => against b (sub hb)⟩
  have keySub : keys n B⊆keys n C := image_subset_image cand
  have localScore (k) : best n (fiber n B k)≤best n (fiber n C k) := by
    obtain ⟨T,small,sep,eq⟩ := best_attains n (fiber n B k)
    rw [←eq]
    apply best_upper _ sep
    intro a ha
    have facts := mem_filter.mp (small ha)
    exact mem_filter.mpr ⟨cand facts.1,facts.2⟩
  have sumScore : (∑ k∈keys n B,best n (fiber n B k)) ≤
      ∑ k∈keys n C,best n (fiber n C k) := by
    apply (sum_le_sum (fun k _ => localScore k)).trans
    apply sum_le_sum_of_subset_of_nonneg keySub
    intro k _ _
    simpa using (best_upper (n:=n) (D:=fiber n C k) (empty_subset _) (by simp [separated]))
  have parts := sum_sdiff sub (f:=gain n)
  change price n+(∑ b∈B,gain n b)+(∑ k∈keys n B,best n (fiber n B k)) ≤
    price n+(∑ b∈C,gain n b)+(∑ k∈keys n C,best n (fiber n C k))+
      ∑ a∈B \ C,gain n a
  linarith

/-- Even core members are confined to a strip whose complete gain is
below one two-thousandth, without a separation assumption. -/
theorem even_core_total {n : ℕ} {E : Finset ℕ} (hn : 1000000≤n)
    (shape : ∀ a∈E, 0<a ∧ 7*a≤n ∧ a%2=0 ∧ 0<gain n a) :
    (∑ a∈E,gain n a) ≤ (1/2000:ℚ) := by
  have npos : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
  have nlo : (1000000:ℚ)≤n := by exact_mod_cast hn
  have interval (a : ℕ) (ha : a∈E) :
      n<11*a ∧ n/22<a/2 ∧ a/2≤n/21 ∧ gain n a=(23/1260:ℚ)/a := by
    obtain ⟨pos,low,even,g⟩ := shape a ha
    obtain ⟨q,half,eq⟩ := even_core_gain pos low even g
    have out : n<11*a := (Nat.div_lt_iff_lt_mul pos).mp (by omega : n/a<11)
    refine ⟨out,(Nat.div_lt_iff_lt_mul (by decide : 0<22)).mpr (by omega),?_,eq⟩
    exact (Nat.le_div_iff_mul_le (by decide : 0<21)).mpr (by omega)
  have into : E.card≤(Ioc (n/22) (n/21)).card := by
    apply card_le_card_of_injOn (fun a : ℕ => a/2)
    · intro a ha
      obtain ⟨_,lo,hi,_⟩ := interval a ha
      exact mem_Ioc.mpr ⟨lo,hi⟩
    · intro a ha b hb eq
      have ea := (shape a ha).2.2.1
      have eb := (shape b hb).2.2.1
      change a/2=b/2 at eq
      omega
  have cnt : 462*E.card≤n+462 := by
    rw [Nat.card_Ioc] at into
    omega
  have rat : (462:ℚ)*E.card≤n+462 := by exact_mod_cast cnt
  have summand (a : ℕ) (ha : a∈E) : gain n a≤(23/1260:ℚ)*(11/n) := by
    have al : (0:ℚ)<a := by exact_mod_cast (shape a ha).1
    have max : (n:ℚ)≤11*a := by exact_mod_cast (interval a ha).1.le
    have cmp : (1:ℚ)/a≤11/n := (div_le_div_iff₀ al npos).mpr (by linarith)
    rw [(interval a ha).2.2.2,←mul_one_div]
    exact mul_le_mul_of_nonneg_left cmp (by norm_num)
  calc
    _ ≤ ∑ _∈E,(23/1260:ℚ)*(11/n) := sum_le_sum summand
    _ = (E.card:ℚ)*((23/1260:ℚ)*(11/n)) := by simp
    _ = ((E.card:ℚ)*(23/1260)*11)/n := by ring
    _ ≤ (1/2000:ℚ) := (div_le_iff₀ npos).mpr (by linarith)

/-- Dropping the even members of a positive core loses at most the
explicit narrow-strip allowance, including any reopened candidates. -/
theorem score_le_odd_core {n : ℕ} {B : Finset ℕ} (hn : 1000000≤n)
    (shape : ∀ a∈B, 0<a ∧ 7*a≤n ∧ 0<gain n a) :
    score n B≤score n (B.filter fun a => a%2=1)+ (1/2000:ℚ) := by
  let C := B.filter fun a => a%2=1
  let E := B.filter fun a => a%2=0
  have eq : B \ C = E := by
    ext a
    simp only [C,E,mem_sdiff,mem_filter]
    constructor
    · rintro ⟨m,neg⟩
      have ne : a%2≠1 := fun k => neg ⟨m,k⟩
      exact ⟨m,by omega⟩
    · rintro ⟨m,even⟩
      exact ⟨m,fun h => by have odd := h.2; omega⟩
  have cap := score_le_after_deleting (n:=n) (B:=B) (C:=C) (filter_subset _ _)
  rw [eq] at cap
  have total := even_core_total hn (E:=E) (fun a ha =>
    let m := mem_filter.mp ha
    ⟨(shape a m.1).1,(shape a m.1).2.1,m.2,(shape a m.1).2.2⟩)
  exact cap.trans (add_le_add (le_refl _) total)

/-- A uniform reserve of 1/2000 for the positive odd cores suffices for
the exact large-n target. The deep odd-mass filter stays the same. -/
theorem large_of_odd_core_margin
    (margin : ∀ (n : ℕ) (C : Finset ℕ), 1000000≤n →
      (∀ a∈C, 0<a ∧ 7*a≤n ∧ n<a*a ∧ 0<gain n a ∧ a%2=1) →
      (1/1000:ℚ)<∑ a∈C.filter (fun a => 11*a≤n),(1:ℚ)/a →
      separated n C → score n C≤1999/2000) :
    FourthCore.largeRegistered := by
  apply large_registered_iff_positive_core.mpr
  intro n B hn shape mass sep
  let C := B.filter (fun a => a%2=1)
  have sub : C⊆B := filter_subset _ _
  have cf : C.filter (fun a => 11*a≤n) = B.filter (fun a => a%2=1 ∧ 11*a≤n) := by
    ext a
    simp only [C,mem_filter]
    tauto
  have cap := margin n C hn (fun a am =>
    let h := shape a (sub am)
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,(mem_filter.mp am).2⟩)
    (by rw [cf]; exact mass) (fun a am b bm ne => sep a (sub am) b (sub bm) ne)
  have bl := score_le_odd_core hn (fun a am =>
    let h := shape a am
    ⟨h.1,h.2.1,h.2.2.2.1⟩)
  change score n B≤score n C+1/2000 at bl
  linarith

#print axioms large_of_odd_core_margin
#print axioms score_le_after_deleting
#print axioms even_core_total
#print axioms score_le_odd_core

#print axioms even_core_gain
#print axioms completion_deep_mass
#print axioms large_core_iff_positive
#print axioms large_registered_iff_positive_core

end Erdos542Packing.SixthPruning
