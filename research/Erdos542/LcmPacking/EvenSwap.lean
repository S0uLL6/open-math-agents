module
public import SixthPruning

public section
open Finset
namespace Erdos542Packing.EvenSwap
open SixthOptimum VacantStrip

/-- The odd third-quotient replacement lies above the core cut and pays
strictly more than its even tenth-quotient predecessor. -/
theorem replacement_gain {n d : ℕ} (dp : 0<d) (odd : d%2=1)
    (lo : 21*d≤n) (hi : n<22*d) :
    n/(7*d)=3 ∧ gain n (2*d) < gain n (7*d) := by
  have q : n/(7*d)=3 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have eq : n/(2*d)=10 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have strip : n/d=21 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have original : gain n (2*d)=(23/1260:ℚ)/(2*d:ℕ) := by
    unfold gain ParityStrip.charge ParityStrip.reduced
    rw [if_pos (by omega : (2*d)%2=0),show (2*d)/2=d by omega,eq,strip]
    have rat : (d:ℚ)*2=(2*d:ℕ) := by push_cast; ring
    rw [div_div,rat,←add_div,←sub_div,
      show (1-(QuotientProfile.top 10+JointLevels.stripMass 21):ℚ)=23/1260 by decide +kernel]
  refine ⟨q,?_⟩
  rw [original,show gain n (7*d)=(1/6:ℚ)/(7*d:ℕ) from
    by simpa only [gain,div_eq_mul_inv,one_mul] using ThirdLayer.odd_gain q (by omega)]
  push_cast
  have dq : (0:ℚ)<d := by exact_mod_cast dp
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

/-- A blocker divides the odd common multiple 21d. Its lcm with the
existing even member is forced to be the next common multiple 42d. -/
theorem blocker_lcms {n d c : ℕ} (dp : 0<d) (cp : 0<c)
    (lo : 21*d≤n) (hi : n<22*d) (old : n<(2*d).lcm c)
    (block : (7*d).lcm c≤n) :
    (7*d).lcm c=21*d ∧ (2*d).lcm c=42*d := by
  obtain ⟨k,hk⟩ := Nat.dvd_lcm_left (7*d) c
  have pos := Nat.lcm_pos (by omega : 0<7*d) cp
  have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  have ku : k≤3 := by
    by_contra! h
    have le := Nat.mul_le_mul_left (7*d) h
    rw [←hk] at le
    omega
  have three : k=3 := by
    by_contra h
    have cd : c∣14*d := by
      have cc := Nat.dvd_lcm_right (7*d) c
      interval_cases k
      · exact cc.trans (show (7*d).lcm c ∣ 14*d from ⟨2,by omega⟩)
      · exact cc.trans (show (7*d).lcm c ∣ 14*d from ⟨1,by omega⟩)
      · contradiction
    have small : (2*d).lcm c≤14*d := Nat.le_of_dvd (by omega)
      (Nat.lcm_dvd (show 2*d∣14*d from ⟨7,by omega⟩) cd)
    omega
  have eql : (7*d).lcm c=21*d := by rw [hk,three]; omega
  have cd : c∣42*d := (eql ▸ Nat.dvd_lcm_right (7*d) c).trans ⟨2,by omega⟩
  obtain ⟨j,hj⟩ := Nat.lcm_dvd (show 2*d∣42*d from ⟨21,by omega⟩) cd
  have jpos : 0<j := by by_contra! h; simp [show j=0 by omega] at hj; omega
  have jo : j=1 := by
    by_contra h
    have le := Nat.mul_le_mul_left ((2*d).lcm c) (show 2≤j by omega)
    rw [←hj] at le
    omega
  exact ⟨eql,by simpa [jo] using hj.symm⟩

/-- Positive blockers belong to the odd deep core. The two possible
shallow odd quotients 1 and 5 cannot carry positive gain. -/
theorem positive_blocker {n d c : ℕ} (dp : 0<d) (odd : d%2=1)
    (cp : 0<c) (lo : 21*d≤n) (hi : n<22*d)
    (old : n<(2*d).lcm c) (block : (7*d).lcm c ≤ n) (positive : 0<gain n c) :
    c%2=1 ∧ 11*c≤n ∧ c∣21*d := by
  obtain ⟨eq,_⟩ := blocker_lcms dp cp lo hi old block
  have cd := eq ▸ Nat.dvd_lcm_right (7*d) c
  obtain ⟨k,hk⟩ := cd
  have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  have oddprod : (c*k)%2=1 := by omega
  rw [Nat.mul_mod] at oddprod
  have parity {a b : ℕ} (ha : a<2) (hb : b<2) (h : a*b%2=1) : a=1 ∧ b=1 := by
    interval_cases a <;> interval_cases b <;> omega
  obtain ⟨co,ko⟩ := parity (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) oddprod
  refine ⟨co,?_,⟨k,hk⟩⟩
  by_contra! low
  have ku : k≤10 := by
    by_contra! h
    have le := Nat.mul_le_mul_left c h
    rw [←hk] at le
    omega
  have clash (m : ℕ) (hp : 0<m) (hm : m≤n) (bd : 2*d∣m) (hc : c∣m) : False :=
    (not_lt_of_ge ((Nat.le_of_dvd hp (Nat.lcm_dvd bd hc)).trans hm)) old
  have split : k=1 ∨ k=3 ∨ k=5 ∨ k=7 ∨ k=9 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl
  · have paid := shallow_paid cp (by omega : c≤n) (by omega : n<3*c)
    exact (not_lt_of_ge (sub_nonpos.mpr paid)) positive
  · exact clash (14*d) (by omega) (by omega) ⟨7,by omega⟩ ⟨2,by omega⟩
  · have quotient : n/c=5 := by apply Nat.div_eq_of_lt_le <;> omega
    exact (not_lt_of_ge (sub_nonpos.mpr (FourthLayer.fifth_paid cp quotient))) positive
  · exact clash (6*d) (by omega) (by omega) ⟨3,by omega⟩ ⟨2,by omega⟩
  · exact clash (14*d) (by omega) (by omega) ⟨7,by omega⟩ ⟨6,by omega⟩

/-- At most one distinct old denominator can block the replacement,
because all blockers divide the same number at most n. -/
theorem blocker_unique {n d c e : ℕ} {A : Finset ℕ} (dp : 0<d)
    (lo : 21*d≤n) (hi : n<22*d) (sep : separated n A)
    (bd : 2*d∈A) (cm : c∈A) (em : e∈A)
    (cp : 0<c) (ep : 0<e) (cn : c≠2*d) (en : e≠2*d)
    (cb : (7*d).lcm c≤n) (eb : (7*d).lcm e≤n) : c=e := by
  have cl := (blocker_lcms dp cp lo hi (sep _ bd _ cm cn.symm) cb).1
  have el := (blocker_lcms dp ep lo hi (sep _ bd _ em en.symm) eb).1
  have cd : c∣21*d := cl ▸ Nat.dvd_lcm_right (7*d) c
  have ed : e∣21*d := el ▸ Nat.dvd_lcm_right (7*d) e
  by_contra h
  exact (not_lt_of_ge ((Nat.le_of_dvd (by omega : 0<21*d) (Nat.lcm_dvd cd ed)).trans lo))
    (sep _ cm _ em h)

/-- In a maximum-gain separated selection, each member of the even strip
with exactly one factor 2 must have a deep odd blocker. -/
theorem blocker_of_maximizer {n d : ℕ} {D A : Finset ℕ}
    (dp : 0<d) (odd : d%2=1) (lo : 21*d≤n) (hi : n<22*d)
    (AS : A⊆D) (sep : separated n A)
    (positive : ∀ a∈A, 0<a ∧ 0<gain n a)
    (bd : 2*d∈A) (rd : 7*d∈D)
    (maximal : (∑ a∈A,gain n a)=best n D) :
    ∃ c∈A, c%2=1 ∧ 11*c≤n ∧ c∣21*d ∧ (2*d).lcm c=42*d := by
  classical
  by_contra! no
  let R := A.erase (2*d)
  have rs (c : ℕ) (cm : c∈R) : n<(7*d).lcm c := by
    have ⟨cn,ca⟩ := mem_erase.mp cm
    by_contra! conflict
    obtain ⟨cp,cg⟩ := positive c ca
    have old := sep _ bd _ ca cn.symm
    obtain ⟨co,deep,cd⟩ := positive_blocker dp odd cp lo hi old conflict cg
    exact no c ca co deep cd (blocker_lcms dp cp lo hi old conflict).2
  have fresh : 7*d∉R := by
    intro rm
    have h := rs _ rm
    rw [Nat.lcm_self] at h
    omega
  let T := insert (7*d) R
  have TD : T⊆D := insert_subset rd ((erase_subset _ _).trans AS)
  have sepT : separated n T := by
    intro a am c cm ne
    rcases mem_insert.mp am with rfl|am <;> rcases mem_insert.mp cm with rfl|cm
    · contradiction
    · exact rs _ cm
    · rw [Nat.lcm_comm]
      exact rs _ am
    · exact sep _ (mem_erase.mp am).2 _ (mem_erase.mp cm).2 ne
  have bound := best_upper TD sepT
  rw [←maximal,show T=insert (7*d) R by rfl,sum_insert fresh] at bound
  have original := sum_erase_add (s:=A) (f:=gain n) bd
  change (∑ a∈R,gain n a)+gain n (2*d)=_ at original
  linarith [(replacement_gain dp odd lo hi).2]

/-- The blocker has the form 21g, where g divides d and d/g is coprime to 21. -/
theorem blocker_factorization {d c : ℕ} (dp : 0<d) (cd : c∣21*d)
    (cl : (2*d).lcm c=42*d) :
    ∃ g k : ℕ, 0<g ∧ d=g*k ∧ c=21*g ∧ Nat.Coprime k 21 := by
  have cgcd := Nat.gcd_mul_lcm (2*d) c
  rw [cl] at cgcd
  let g := (2*d).gcd c
  have gc : c=21*g := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2*d by omega)
    calc
      (2*d)*c = g*(42*d) := cgcd.symm
      _ = (2*d)*(21*g) := by ring
  have gp : 0<g := by
    have cp : 0<c := by
      by_contra! h
      simp [show c=0 by omega] at cl
      omega
    omega
  rw [gc] at cd
  obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<21) cd
  refine ⟨g,k,gp,hk,gc,?_⟩
  have scaled : (g*(2*k)).gcd (g*21)=g := by
    rw [show g*(2*k)=2*d by rw [hk]; ring,show g*21=c by omega]
  rw [Nat.gcd_mul_left] at scaled
  have cc : Nat.Coprime (2*k) 21 := by
    change (2*k).gcd 21=1
    apply Nat.eq_of_mul_eq_mul_left gp
    simpa using scaled
  exact cc.of_dvd_left ⟨2,by ring⟩

/-- The positive core criterion only needs cores in which every even
member congruent to 2 modulo 4 is blocked by a deep odd member. -/
@[expose] def blockedCoreBound : Prop := ∀ (n : ℕ) (B : Finset ℕ), 1000000≤n →
  (∀ b∈B, 0<b ∧ 7*b≤n ∧ n<b*b ∧ 0<gain n b ∧ (b%2=1 ∨ 21*b≤2*n ∧ n/b=10)) →
  (1/1000:ℚ)<∑ b∈B.filter (fun b => b%2=1 ∧ 11*b≤n),(1:ℚ)/b →
  separated n B →
  (∀ d, d%2=1 → 2*d∈B →
    ∃ c∈B, c%2=1 ∧ 11*c≤n ∧ c∣21*d ∧ (2*d).lcm c=42*d) →
  score n B≤1

@[expose] def positiveDomain (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun a => n<a*a ∧ 0<gain n a)

@[expose] def deepCore (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun a => 7*a≤n)

/-- Facts common to admissible swaps of a denominator with one factor of two. -/
theorem even_swap_data {n d : ℕ} {A : Finset ℕ} (AD : A⊆positiveDomain n)
    (dm : 2*d∈deepCore n A) : 0<d ∧ 21*d≤n ∧ n<22*d ∧
      ∀ r, 2*d≤r → r≤n → gain n (2*d)<gain n r → r∈positiveDomain n := by
  obtain ⟨am,deep⟩ := mem_filter.mp dm
  obtain ⟨interval,sq,pos⟩ := mem_filter.mp (AD am)
  have posd := (mem_Icc.mp interval).1
  have ⟨q,lo,_⟩ := SixthPruning.even_core_gain posd deep (by omega) pos
  have hi := (Nat.div_lt_iff_lt_mul posd).mp (show n/(2*d)<11 by omega)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro r lower upper gainImproves
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,upper⟩,
    sq.trans_le (Nat.mul_self_le_mul_self lower),pos.trans gainImproves⟩

theorem third_blockers_in_deep_core {n : ℕ} {A : Finset ℕ} (AD : A⊆positiveDomain n)
    (sep : separated n A) (maximal : (∑ a∈A,gain n a)=best n (positiveDomain n))
    (d : ℕ) (odd : d%2=1) (dm : 2*d∈deepCore n A) :
    ∃ c∈deepCore n A, c%2=1 ∧ 11*c≤n ∧ c∣21*d ∧ (2*d).lcm c=42*d := by
  obtain ⟨dp,lo,hi,eligible⟩ := even_swap_data AD dm
  have rd := eligible (7*d) (by omega) (by omega) (replacement_gain dp odd lo hi).2
  have facts (a : ℕ) (am : a∈A) : 0<a ∧ 0<gain n a :=
    ⟨(mem_Icc.mp (mem_filter.mp (AD am)).1).1,(mem_filter.mp (AD am)).2.2⟩
  obtain ⟨c,cm,co,deep,cd,cl⟩ := blocker_of_maximizer dp odd lo hi AD sep
    facts (mem_filter.mp dm).1 rd maximal
  exact ⟨c,mem_filter.mpr ⟨cm,by omega⟩,co,deep,cd,cl⟩

/-- Any property satisfied by the deep core of every global maximizer
can be imposed in the exact large-n score criterion. -/
theorem large_registered_iff_refined_core (P : ℕ → Finset ℕ → Prop)
    (normalized : ∀ n M, M⊆positiveDomain n → separated n M →
      (∑ a∈M,gain n a)=best n (positiveDomain n) → P n (deepCore n M)) :
    FourthCore.largeRegistered ↔ (∀ (n : ℕ) (B : Finset ℕ), 1000000≤n →
      (∀ b∈B, 0<b ∧ 7*b≤n ∧ n<b*b ∧ 0<gain n b ∧ (b%2=1 ∨ 21*b≤2*n ∧ n/b=10)) →
      (1/1000:ℚ)<∑ b∈B.filter (fun b => b%2=1 ∧ 11*b≤n),(1:ℚ)/b →
      separated n B → P n B → score n B≤1) := by
  constructor
  · intro valid n B hn shape mass sep _
    exact SixthPruning.large_registered_iff_positive_core.mp valid n B hn shape mass sep
  · intro bound n A hn valid large _
    have sep : separated n A := fun _ ha _ hb ne => valid.2 ha hb ne
    apply loss_of_sum_le_one A valid.1 sep
    let D := positiveDomain n
    let P := A.filter (fun a => 0<gain n a)
    have PD : P⊆D := by
      intro a ha
      obtain ⟨am,g⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨valid.1 am,large a am,g⟩
    have PA : P⊆A := filter_subset _ _
    have sepP : separated n P := fun a ha b hb ne => sep a (PA ha) b (PA hb) ne
    obtain ⟨M,MD,sepM,maxM⟩ := best_attains n D
    have gainP := best_upper PD sepP
    rw [←maxM] at gainP
    have gA : (∑ a∈A,gain n a) ≤ ∑ a∈P,gain n a := by
      rw [sum_filter]
      apply sum_le_sum
      intro a _
      split <;> linarith
    have MDn : M⊆Icc 1 n := MD.trans (filter_subset _ _)
    have mFacts (a : ℕ) (am : a∈M) : 0<a ∧ n<a*a ∧ 0<gain n a :=
      ⟨(mem_Icc.mp (MDn am)).1,(mem_filter.mp (MD am)).2⟩
    let F := OptimalTail.completion n M
    obtain ⟨Fn,sepF,_⟩ := OptimalTail.admissible MDn sepM
    have eval := OptimalTail.attains MDn sepM
    change (∑ a∈F,(1:ℚ)/a) = JointLevels.price n+∑ a∈M,gain n a at eval
    have source : (∑ a∈A,(1:ℚ)/a) ≤ ∑ a∈F,(1:ℚ)/a := by
      have charge := ParityStrip.charge_capacity A valid.1 sep
      have sumGain : (∑ a∈A,gain n a) =
          (∑ a∈A,(1:ℚ)/a) - ∑ a∈A,ParityStrip.charge n a := sum_sub_distrib ..
      linarith
    by_contra! bad
    have badF := bad.trans_le source
    let B := deepCore n M
    have BM : B⊆M := filter_subset _ _
    have MF : M⊆F := OptimalTail.contains n M
    have BF := BM.trans MF
    have outside : ∀ a∈F, a∉B → n<7*a := by
      intro a af ab
      by_cases am : a∈M
      · by_contra! h
        exact ab (mem_filter.mpr ⟨am,h⟩)
      · have small := OptimalTail.other_shallow af am
        omega
    have needed := OddTail.reciprocal_tail hn F Fn sepF
    rw [SixthPruning.completion_deep_mass BF outside] at needed
    have mass : (1/1000:ℚ)<∑ b∈B.filter (fun b => b%2=1 ∧ 11*b≤n),(1:ℚ)/b := by
      linarith
    have shapes (a : ℕ) (ab : a∈B) :
        0<a ∧ 7*a≤n ∧ n<a*a ∧ 0<gain n a ∧ (a%2=1 ∨ 21*a≤2*n ∧ n/a=10) := by
      obtain ⟨ap,asq,ag⟩ := mFacts a (BM ab)
      have deep := (mem_filter.mp ab).2
      refine ⟨ap,deep,asq,ag,?_⟩
      by_cases even : a%2=0
      · obtain ⟨q,lo,_⟩ := SixthPruning.even_core_gain ap deep even ag
        exact Or.inr ⟨lo,q⟩
      · exact Or.inl (by omega)
    have target := bound n B hn shapes mass (fun a ha b hb ne => sepM a (BM ha) b (BM hb) ne) (normalized n M MD sepM maxM)
    exact (not_lt_of_ge ((upper BF Fn sepF outside).trans target)) badF

theorem large_registered_iff_blocked_core :
    FourthCore.largeRegistered ↔ blockedCoreBound :=
  large_registered_iff_refined_core _ (fun _ _ AD sep max => third_blockers_in_deep_core AD sep max)

/-- Restricting the strip to multiples of four halves its allowance. -/
theorem fourfold_strip_total {n : ℕ} {E : Finset ℕ} (hn : 1000000≤n)
    (shape : ∀ a∈E, 0<a ∧ 7*a≤n ∧ 4∣a ∧ 0<gain n a) :
    (∑ a∈E,gain n a)≤(1/4000:ℚ) := by
  have npos : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
  have nlo : (1000000:ℚ)≤n := by exact_mod_cast hn
  have band (a : ℕ) (am : a∈E) :
      n<11*a ∧ n/44<a/4 ∧ a/4≤n/42 ∧ gain n a=(23/1260:ℚ)/a := by
    obtain ⟨ap,deep,four,ag⟩ := shape a am
    obtain ⟨t,rfl⟩ := four
    obtain ⟨q,lo,exactGain⟩ := SixthPruning.even_core_gain ap deep (by omega) ag
    have out := (Nat.div_lt_iff_lt_mul ap).mp (show n/(4*t)<11 by omega)
    have low := (Nat.div_lt_iff_lt_mul (by decide : 0<44)).mpr (show n<t*44 by omega)
    have high := (Nat.le_div_iff_mul_le (by decide : 0<42)).mpr (show t*42≤n by omega)
    exact ⟨by omega,by omega,by omega,exactGain⟩
  have cnt : E.card≤(Ioc (n/44) (n/42)).card := by
    apply card_le_card_of_injOn (fun a : ℕ => a/4)
    · intro a am
      obtain ⟨_,al,au,_⟩ := band a am
      exact mem_Ioc.mpr ⟨al,au⟩
    · intro a am b bm eq
      obtain ⟨c,ac⟩ := (shape a am).2.2.1
      obtain ⟨d,bd⟩ := (shape b bm).2.2.1
      change a/4=b/4 at eq
      omega
  have cnt' : 924*E.card≤n+924 := by rw [Nat.card_Ioc] at cnt; omega
  have rat : (924:ℚ)*E.card≤n+924 := by exact_mod_cast cnt'
  have term (a : ℕ) (am : a∈E) : gain n a≤(23/1260:ℚ)*(11/n) := by
    have ap : (0:ℚ)<a := by exact_mod_cast (shape a am).1
    have au : (n:ℚ)≤11*a := by exact_mod_cast (band a am).1.le
    have cmp : (1:ℚ)/a≤11/n := (div_le_div_iff₀ ap npos).mpr (by linarith)
    rw [(band a am).2.2.2,←mul_one_div]
    exact mul_le_mul_of_nonneg_left cmp (by norm_num)
  calc
    _ ≤ ∑ _∈E,(23/1260:ℚ)*(11/n) := sum_le_sum term
    _ = (E.card:ℚ)*((23/1260:ℚ)*(11/n)) := by simp
    _ = ((E.card:ℚ)*(23/1260)*11)/n := by ring
    _ ≤ (1/4000:ℚ) := (div_le_iff₀ npos).mpr (by linarith)

/-- Without a deep odd multiple of 21 the exact normalized criterion
only pays the allowance for multiples of four. -/
theorem score_le_odd_core_without_blockers {n : ℕ} {B : Finset ℕ} (hn : 1000000≤n)
    (shape : ∀ a∈B, 0<a ∧ 7*a≤n ∧ 0<gain n a)
    (no : ∀ c∈B, c%2=1 → 11*c≤n → ¬21∣c)
    (blockers : ∀ d, d%2=1 → 2*d∈B →
      ∃ c∈B, c%2=1 ∧ 11*c≤n ∧ c∣21*d ∧ (2*d).lcm c=42*d) :
    score n B≤score n (B.filter fun a => a%2=1)+(1/4000:ℚ) := by
  let C := B.filter fun a => a%2=1
  have CB : C⊆B := filter_subset _ _
  have total := fourfold_strip_total hn (E:=B \ C) (fun a ha => by
    obtain ⟨am,out⟩ := mem_sdiff.mp ha
    obtain ⟨ap,deep,ag⟩ := shape a am
    have even : a%2=0 := by
      by_contra! ae
      exact out (mem_filter.mpr ⟨am,by omega⟩)
    refine ⟨ap,deep,?_,ag⟩
    by_contra! h
    let d := a/2
    have ad : a=2*d := by dsimp [d]; omega
    have od : d%2=1 := by
      by_contra! hd
      exact h ⟨d/2,by omega⟩
    obtain ⟨c,cm,co,dc,cd,cl⟩ := blockers d od (ad ▸ am)
    obtain ⟨g,_,_,_,eq,_⟩ := blocker_factorization (by omega) cd cl
    exact no c cm co dc ⟨g,eq⟩)
  exact (SixthPruning.score_le_after_deleting CB).trans (add_le_add (le_refl (score n C)) total)

#print axioms replacement_gain
#print axioms blocker_lcms
#print axioms positive_blocker
#print axioms blocker_unique
#print axioms blocker_of_maximizer
#print axioms blocker_factorization
#print axioms even_swap_data
#print axioms third_blockers_in_deep_core
#print axioms large_registered_iff_refined_core
#print axioms large_registered_iff_blocked_core
#print axioms fourfold_strip_total
#print axioms score_le_odd_core_without_blockers

end Erdos542Packing.EvenSwap
