module
public import OffsetBound
public section

namespace Erdos242Egyptian

/-- The sum of two nondivisible denominators must exceed 4p/5. For p=5a+1,
the first lattice interval for that sum and the fact c=4 or c≥9 leave a
quadratic exclusion zone at the largest possible first denominator. -/
private theorem lone_edge_shape {a x u t c d : ℕ} (hxu : x<u) (hc : 0<c)
    (hc5 : (5*a+1)*c+1=5*t) (key : c*(x*u)=t*(x+u)) (hd : x+d=2*a) :
    a≤(d+1)^2 ∨ ∃ s g : ℕ, 0<s ∧ s*g=(2*d+1)^2 ∧
      a=5*d*(d+1)+1+g ∧ s*a=(5*s+4)*d*(d+1)+s+1 := by
  by_cases large : a≤d
  · exact Or.inl (by nlinarith only [large,Nat.zero_le (d*d)])
  have scaled : c*(5*(x*u))=((5*a+1)*c+1)*(x+u) := by
    rw [hc5]
    nlinarith only [key]
  have prod : (5*a+1)*(x+u) < 5*(x*u) := by
    by_contra! H
    nlinarith only [scaled,Nat.mul_le_mul_left c H,hxu]
  have amgm : 4*(x*u)≤(x+u)^2 := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hxu.le
    rw [hv]; ring_nf; omega
  have sum : 4*a+1≤x+u := by
    by_contra! H
    have hle : x+u≤4*a := by omega
    nlinarith only [prod,amgm,Nat.mul_le_mul_right (x+u) hle]
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le sum
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le prod.le
  have cg : c*g=4*a+1+b := by
    nlinarith only [hb,scaled,congrArg (fun z => c*z) hg]
  have hu : u=2*a+d+1+b := by omega
  have hg' : 5*(x*(2*a+d+1+b))=(5*a+1)*(4*a+1+b)+g := by
    rw [←hu,←hb,hg]
  have identity : g+5*d^2+5*d*(1+b)+1+b=(1+5*b)*a := by
    nlinarith only [hg',congrArg (fun z => z*(2*a+d+1+b)) hd]
  have cmod : c%5=4 := by
    have : 5*(a*c)+c+1=5*t := by nlinarith only [hc5]
    omega
  by_cases bz : b=0
  · rw [bz] at identity cg
    let s := c/5
    have cform : c=5*s+4 := by dsimp [s]; omega
    rw [cform] at cg
    have prodsg : s*g=(2*d+1)^2 := by nlinarith only [identity,cg]
    have sPos : 0<s := by
      by_contra! H
      have sz : s=0 := by omega
      rw [sz,zero_mul] at prodsg
      exact (Nat.ne_of_gt (by positivity : 0<(2*d+1)^2)) prodsg.symm
    have value : a=5*d*(d+1)+1+g := by nlinarith only [identity]
    have residue : s*a=(5*s+4)*d*(d+1)+s+1 := by
      nlinarith only [prodsg,congrArg (fun u => s*u) value]
    exact Or.inr ⟨s,g,sPos,prodsg,value,residue⟩
  · have bpos : 0<b := by omega
    have bd := Nat.mul_le_mul_right d (show 1≤b by omega)
    have bd2 := Nat.mul_le_mul_right (d*d) (show 1≤b by omega)
    have cg4 := Nat.mul_le_mul_right g (show 4≤c by omega)
    have bound : b*(4*a)≤b*(4*(d+1)^2) := by
      nlinarith only [identity,cg,cg4,bd,bd2,bpos]
    exact Or.inl (by have := Nat.le_of_mul_le_mul_left bound bpos; omega)

/-- Beyond the quadratic cutoff a=(d+1)², every representation has a
factorization of the odd square (2d+1)² tied to a, where d=2a−x. -/
theorem denominator_edge_shape {a x y z : ℕ} (pp : (5*a+1).Prime)
    (rep : Represents (5*a+1) x y z) :
    let d := 2*a-x
    x≤2*a ∧ (a≤(d+1)^2 ∨ ∃ s g : ℕ, 0<s ∧ s*g=(2*d+1)^2 ∧
      a=5*d*(d+1)+1+g ∧ s*a=(5*s+4)*d*(d+1)+s+1) := by
  let d := 2*a-x
  change x≤2*a ∧ (a≤(d+1)^2 ∨ _)
  have hb := first_denominator_bound pp (by omega) rep
  have hx : x≤2*a := by omega
  refine ⟨hx,?_⟩
  obtain small|⟨u,t,ht,hxu,px,pu,eq⟩ := representation_denominator_cases pp (by omega) rep
  · have hd : a≤3*d+1 := by dsimp [d]; omega
    have dd : d≤d^2 := by
      cases d with
      | zero => decide
      | succ v => nlinarith only [Nat.zero_le (v*v)]
    exact Or.inl (by nlinarith only [hd,dd])
  · obtain ⟨c,hc,hc5,key⟩ := lone_multiple_data pp ht px pu eq
    exact lone_edge_shape hxu hc hc5 key (by dsimp [d]; omega)

/-- Every ordered representation for a prime p=5a+1 avoids a whole interval
of first denominators next to 2a. If x=2a−d then a≤9d(d+1)+2. -/
theorem first_denominator_quadratic_gap {a x y z : ℕ} (pp : (5*a+1).Prime)
    (rep : Represents (5*a+1) x y z) :
    x≤2*a ∧ a≤9*(2*a-x)*(2*a-x+1)+2 := by
  obtain ⟨hx,small|⟨s,g,hs,prodsg,value,_⟩⟩ := denominator_edge_shape pp rep
  · exact ⟨hx,by nlinarith only [small,Nat.zero_le ((2*a-x)^2)]⟩
  · have hg := Nat.mul_le_mul_right g (show 1≤s by omega)
    exact ⟨hx,by nlinarith only [hg,prodsg,value]⟩

/-- Uniform range of a successful offset, expressed without a square root.
It applies even when the first denominator has no fixed modular description. -/
theorem finite_offsets_with_gap {a : ℕ} (pp : (5*a+1).Prime) :
    (∃ x y z, Represents (5*a+1) x y z) ↔
    ∃ h : ℕ, 0<h ∧ h≤a ∧ a≤9*(a-h)*(a-h+1)+2 ∧
      ∃ d : ℕ, d∣(a+h)^2 ∧ (5*h-1∣5*d+1 ∨ 5*h-1∣a+h+d) := by
  constructor
  · intro w
    obtain ⟨h,hh,ha,d,hd,hit⟩ := (representation_iff_finite_offsets pp).mp w
    obtain ⟨y,z,sol⟩ := (arbitrary_offset_iff pp hh ha).mpr ⟨d,hd,hit⟩
    have gap := (first_denominator_quadratic_gap pp sol).2
    rw [show 2*a-(a+h)=a-h by omega] at gap
    exact ⟨h,hh,ha,gap,d,hd,hit⟩
  · rintro ⟨h,hh,ha,_,d,hd,hit⟩
    exact (representation_iff_finite_offsets pp).mpr ⟨h,hh,ha,d,hd,hit⟩

#print axioms denominator_edge_shape
#print axioms first_denominator_quadratic_gap
#print axioms finite_offsets_with_gap

end Erdos242Egyptian
