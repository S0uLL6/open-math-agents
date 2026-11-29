import SeedBudget.NonseedCount
import SeedBudget.PrimePowerFamily

namespace Erdos1052SeedBudget
open Finset ForestSix

/-- An odd seed prime greater than three never has a power of two as its
successor. Odd exponents exclude residue 7 mod 8, and even exponents force
the seed prime to be 1 mod 4. -/
theorem seed_not_mersenne {q a : ℕ} (pr : q.Prime) (large : 3 < q) (root : q ∣ 2^a+1)
    {k : ℕ} (pure : q+1 = 2^k) : False := by
  have k3 : 3 ≤ k := by
    by_contra! small
    interval_cases k <;> simp_all
  have eight : 8 ∣ q+1 := pure ▸ (pow_dvd_pow 2 k3)
  rcases Nat.even_or_odd a with even|odd
  · have dt : 2^1 ∣ a := by simpa using even_iff_two_dvd.mp even
    have := dyadic_seed_order pr (by omega) dt root
    norm_num at this
    omega
  · have := seed_prime_mod_eight pr (by omega) odd root
    omega

/-- The only components whose count still needs to be bounded are nonseed
residual primes whose successors do not contribute a factor of 3. -/
def unchargedNonseed (n : ℕ) : Finset ℕ :=
  ((residualSupport n).filter (fun q => ¬ 3 ∣ q+1)).filter (fun q => ¬ q ∣ 2^(padicValNat 2 n)+1)

theorem mem_uncharged_nonseed {n q : ℕ} : q ∈ unchargedNonseed n ↔
    q ∈ residualSupport n ∧ ¬ 3 ∣ q+1 ∧ ¬ q ∣ 2^(padicValNat 2 n)+1 := by
  simp [unchargedNonseed, and_assoc]

theorem residual_prefix_from_uncharged (T₀ : ℕ) {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19) :
    ((residualSupport n).filter (· ≤ T₀)).card ≤ 2*((unchargedNonseed n).filter (· ≤ T₀)).card + 28 := by
  classical
  let F := residualSupport n
  let Q := F.filter (· ≤ T₀)
  let a := padicValNat 2 n
  let C := Q.filter (fun q => 3 ∣ q+1)
  let U := Q.filter (fun q => ¬ 3 ∣ q+1)
  let X := U.filter (fun q => q ∣ 2^a+1)
  let N := U.filter (fun q => ¬ q ∣ 2^a+1)
  let T := Q.filter (fun q => ¬ q ∣ 2^a+1)
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  have h3 : 3 ∉ F := fun h => absent 3 h (by decide)
  obtain ⟨budget,coords⟩ := balance_coordinates pr h3 bal
  obtain ⟨closed,uniq⟩ := residual_edges pr h3 bal
  change (2^a+1).factorization 3 + (∑ q ∈ F,(q+1).factorization 3) = 14 at budget
  have limited : C.card ≤ 14 := by
    calc
      _ = ∑ _q ∈ C, 1 := by simp
      _ ≤ ∑ q ∈ C, (q+1).factorization 3 := sum_le_sum fun q h =>
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp h).2
      _ ≤ ∑ q ∈ F, (q+1).factorization 3 := sum_le_sum_of_subset ((filter_subset _ _).trans (filter_subset _ _))
      _ ≤ _ := by omega
  obtain ⟨g,hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_child {3}
  have child (p : ℕ) (hp : p ∈ X) : (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 := by
    obtain ⟨hu,root⟩ := mem_filter.mp hp
    obtain ⟨hq,no3⟩ := mem_filter.mp hu
    have full := (mem_filter.mp hq).1
    have gp : g p ≠ 1 := by
      intro one
      obtain ⟨k,hk⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
        (M := p+1) (by
          intro r hr n2 hd
          have eq := mem_singleton.mp ((hg p).2.1 one r hr n2 hd)
          exact no3 (eq ▸ hd))
      have lim : 3 < p := by
        have := (pr p full).two_le
        have n2 : p ≠ 2 := fun e => absent p full (by rw [e]; decide)
        have n3 : p ≠ 3 := fun e => absent p full (by rw [e]; decide)
        omega
      exact seed_not_mersenne (pr p full) lim root hk
    simpa using (hg p).2.2.1 gp
  have xsub : X ⊆ Q := (filter_subset _ _).trans (filter_subset _ _)
  have xfull {p} (hp : p ∈ X) : p ∈ F := (mem_filter.mp (xsub hp)).1
  have count : X.card ≤ T.card := by
    apply card_le_card_of_injOn g
    · intro p hp
      obtain ⟨rpr,n2,n3⟩ := child p hp
      have hd := (hg p).1
      have mem := closed (g p) rpr n2 n3 p (xfull hp) hd
      have pn2 : p ≠ 2 := fun eq => absent p (xfull hp) (by rw [eq]; decide)
      have sz := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le rpr n2 (pr p (xfull hp)) pn2 hd
      have parentBound := (mem_filter.mp (xsub hp)).2
      apply mem_filter.mpr ⟨mem_filter.mpr ⟨mem,by omega⟩,?_⟩
      intro root
      have val := coords (g p) n2 n3
      simp only [mem,if_true] at val
      have s1 := rpr.factorization_pos_of_dvd (by positivity) root
      have p1 := rpr.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
      have le := single_le_sum (f := fun r : ℕ => (r+1).factorization (g p)) (fun _ _ => Nat.zero_le _) (xfull hp)
      have bad : (2:ℕ) ≤ 1 := (Nat.add_le_add s1 (p1.trans_le le)).trans val.le
      omega
    · intro p hp r hr eq
      obtain ⟨rpr,n2,n3⟩ := child p hp
      exact uniq (g p) rpr n2 n3 p (xfull hp) r (xfull hr) (hg p).1 (eq ▸ (hg r).1)
  have sub : T ⊆ N ∪ C := by
    intro q h
    obtain ⟨hq,hs⟩ := mem_filter.mp h
    by_cases c : 3 ∣ q+1
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,c⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,c⟩,hs⟩)
  have total : C.card+U.card=Q.card := card_filter_add_card_filter_not _
  have unpaid : X.card+N.card=U.card := card_filter_add_card_filter_not _
  have t := (card_le_card sub).trans (card_union_le N C)
  have same : N = (unchargedNonseed n).filter (· ≤ T₀) := by
    ext q
    simp [N,U,Q,F,unchargedNonseed,a,and_assoc,and_left_comm,and_comm]
  rw [←same]
  change Q.card ≤ 2*N.card+28
  omega

private theorem full_prefix (S : Finset ℕ) {T : Finset ℕ} (sub : T ⊆ S) :
    T.filter (· ≤ S.sup id) = T := filter_eq_self.mpr (fun _ h => le_sup (f := id) (sub h))

theorem residual_card_from_uncharged {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19) :
    (residualSupport n).card ≤ 2*(unchargedNonseed n).card + 28 := by
  let Q := residualSupport n
  have b := residual_prefix_from_uncharged (Q.sup id) perfect repeatOdd exponent
  have sub : unchargedNonseed n ⊆ Q := fun _ h => (mem_uncharged_nonseed.mp h).1
  change (Q.filter (· ≤ Q.sup id)).card ≤ _ at b
  simpa only [full_prefix Q (Subset.rfl : Q ⊆ Q), full_prefix Q sub] using b

/-- A uniform bound in the entire registered family for each fixed cap on
the number of uncharged nonseed residual primes, with either parity of a. -/
theorem bounded_nonseed_count_registered (M : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3=19 →
      (unchargedNonseed n).card ≤ M → padicValNat 2 n ≤ A := by
  classical
  let B : ℚ := 3^14/2^22
  obtain ⟨d,hd,gap⟩ := bounded_product_gap B (2*M+28)
  obtain ⟨A,hA⟩ := exists_nat_gt (B/d)
  refine ⟨A,?_⟩
  intro n perf repeats exponent cardinal
  let a := padicValNat 2 n
  let Q := residualSupport n
  let whole := ∏ q ∈ Q, abundance q
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perf repeats exponent
  have count := residual_card_from_uncharged perf repeats exponent
  have limit : Q.card ≤ 2*M+28 := by change (residualSupport n).card ≤ _; omega
  have ratio := abundance_formula pr bal
  change whole = (3^14:ℚ)*2^a/(2^22*(2^a+1)) at ratio
  have eq : whole*((2:ℚ)^a+1) = B*2^a := by
    rw [ratio]
    dsimp [B]
    field_simp
  have wp : 0 < whole := prod_pos fun q h => abundance_pos (pr q h).two_le
  have xp : (0:ℚ) < 2^a := by positivity
  have below : whole < B := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad xp.le]
  have g := gap Q limit (fun q h => (pr q h).pos) below
  change whole+d ≤ B at g
  change a ≤ A
  by_contra! big
  have cast : (A:ℚ) ≤ a := by exact_mod_cast big.le
  have far := (div_lt_iff₀ hd).mp (hA.trans_le cast)
  have lin := one_add_mul_le_pow (a := (1:ℚ)) (by norm_num) a
  simp only [mul_one,one_add_one_eq_two] at lin
  nlinarith [mul_le_mul_of_nonneg_right g xp.le,
    mul_le_mul_of_nonneg_right (show (a:ℚ) ≤ 2^a by linarith) hd.le]

theorem uncharged_count_le_exponent {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19) :
    (unchargedNonseed n).card ≤ padicValNat 2 n := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perf rep exp
  have total := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have sub : unchargedNonseed n ⊆ residualSupport n := (filter_subset _ _).trans (filter_subset _ _)
  have := card_le_card sub
  omega

private def otherSuccessorFactors (p : ℕ) : Finset ℕ :=
  (p+1).primeFactors.filter (fun r => r ≠ 2 ∧ r%3 ≠ 1)

private theorem otherFactors_empty (p : ℕ) :
    otherSuccessorFactors p = ∅ ↔ ∀ r ∈ (p+1).primeFactors, r=2 ∨ r%3=1 := by
  constructor
  · intro eq r hr
    by_contra! bad
    have mem : r ∈ otherSuccessorFactors p := mem_filter.mpr ⟨hr,bad⟩
    rw [eq] at mem
    exact (notMem_empty _ mem)
  · intro all
    apply eq_empty_iff_forall_notMem.mpr
    intro r h
    obtain ⟨hr,n2,n1⟩ := mem_filter.mp h
    exact n1 ((all r hr).resolve_left n2)

/-- Residual nonseed primes 1 modulo 3 for which every odd prime divisor of
the successor is again 1 modulo 3. -/
def nonseedWithOneModThreeFactors (n : ℕ) : Finset ℕ :=
  (unchargedNonseed n).filter (fun p => otherSuccessorFactors p = ∅)

theorem mem_successor_of_factors {n p : ℕ} (h : p ∈ unchargedNonseed n)
    (clean : ∀ r ∈ (p+1).primeFactors, r=2 ∨ r%3=1) : p ∈ nonseedWithOneModThreeFactors n :=
  mem_filter.mpr ⟨h,(otherFactors_empty p).mpr clean⟩

theorem successor_factors {n p : ℕ} (h : p ∈ nonseedWithOneModThreeFactors n) :
    ∀ r ∈ (p+1).primeFactors, r=2 ∨ r%3=1 :=
  (otherFactors_empty p).mp (mem_filter.mp h).2

theorem successor_subset (n : ℕ) : nonseedWithOneModThreeFactors n ⊆ unchargedNonseed n := by
  classical
  exact filter_subset _ _

/-- Each prime left by the successor criterion is 1 modulo 3 and contributes
an odd number of factors of 2 through its successor. -/
theorem successor_residues {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (exponent : n.factorization 3=19)
    (member : p ∈ nonseedWithOneModThreeFactors n) :
    p%3=1 ∧ Odd ((p+1).factorization 2) := by
  classical
  obtain ⟨pr,absent,_⟩ := registered_support_balance perfect repeatOdd exponent
  obtain ⟨unpaid,hclean⟩ := mem_filter.mp member
  have clean := (otherFactors_empty p).mp hclean
  obtain ⟨hu,_⟩ := mem_filter.mp unpaid
  obtain ⟨hp,not3⟩ := mem_filter.mp hu
  have n2 : p ≠ 2 := fun eq => absent p hp (by rw [eq]; decide)
  have n3 : p ≠ 3 := fun eq => absent p hp (by rw [eq]; decide)
  have n0 : p%3 ≠ 0 := fun hz => n3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp)).mp
    (Nat.dvd_of_mod_eq_zero hz)).symm
  have res : p%3=1 := by omega
  refine ⟨res,?_⟩
  have two : 2 ∈ (p+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    even_iff_two_dvd.mp ((pr p hp).odd_of_ne_two n2).add_one,by omega⟩
  have factor := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
  rw [←mul_prod_erase (p+1).primeFactors (fun r => r^(p+1).factorization r) two] at factor
  have oddPart : (∏ r ∈ (p+1).primeFactors.erase 2, (r:ZMod 3)^(p+1).factorization r)=1 := by
    apply prod_eq_one
    intro r hr
    have mod1 := (clean r (mem_of_mem_erase hr)).resolve_left (ne_of_mem_erase hr)
    have red := ZMod.natCast_mod r 3
    rw [mod1] at red
    rw [←red]
    simp
  have full := congrArg (fun t : ℕ => (t:ZMod 3)) factor
  push_cast at full
  rw [oddPart,mul_one] at full
  have p1 := ZMod.natCast_mod p 3
  rw [res] at p1
  rcases Nat.even_or_odd ((p+1).factorization 2) with even|odd
  · exfalso
    have pow : (2:ZMod 3)^((p+1).factorization 2)=1 := by
      rw [show (2:ZMod 3)=-1 by decide]
      exact even.neg_one_pow
    rw [pow,←p1] at full
    exact (by decide : ¬ ((1:ℕ):ZMod 3)+1=1) full
  · exact odd

theorem uncharged_prefix_from_successors (T₀ : ℕ) {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19) :
    ((unchargedNonseed n).filter (· ≤ T₀)).card ≤ ((nonseedWithOneModThreeFactors n).filter (· ≤ T₀)).card+14 := by
  classical
  let Q := residualSupport n
  let N := (unchargedNonseed n).filter (· ≤ T₀)
  let C := Q.filter (fun r => 3 ∣ r+1)
  let cond := fun p : ℕ => otherSuccessorFactors p = ∅
  let E := N.filter (fun p => ¬ cond p)
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  have h3 : 3 ∉ Q := fun h => absent 3 h (by decide)
  obtain ⟨budget,_⟩ := balance_coordinates pr h3 bal
  obtain ⟨closed,unique⟩ := residual_edges pr h3 bal
  have esub : E ⊆ Q := fun _ h => (mem_uncharged_nonseed.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have charged : C.card ≤ 14 := by
    calc
      _ = ∑ _r ∈ C, 1 := by simp
      _ ≤ ∑ r ∈ C,(r+1).factorization 3 := sum_le_sum fun r h =>
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) (mem_filter.mp h).2
      _ ≤ ∑ r ∈ residualSupport n,(r+1).factorization 3 := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := by omega
  have find (p : ℕ) (hp : p ∈ E) : ∃ r, r ∈ C ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ p+1 := by
    obtain ⟨hn,other⟩ := mem_filter.mp hp
    have no := mt (otherFactors_empty p).mpr other
    push Not at no
    obtain ⟨r,hr,n2,n1⟩ := no
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hr
    have n3 : r ≠ 3 := by
      rintro rfl
      exact (mem_uncharged_nonseed.mp (mem_filter.mp hn).1).2.1 div
    have n0 : r%3 ≠ 0 := fun hz => n3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
      (Nat.dvd_of_mod_eq_zero hz)).symm
    exact ⟨r,mem_filter.mpr ⟨closed r prime n2 n3 p (esub hp) div,by omega⟩,prime,n2,n3,div⟩
  choose! g hg using find
  have few : E.card ≤ C.card := by
    apply card_le_card_of_injOn g (fun p hp => (hg p hp).1)
    intro p hp r hr eq
    obtain ⟨_,pp,n2,n3,dv⟩ := hg p hp
    exact unique _ pp n2 n3 p (esub hp) r (esub hr) dv (eq ▸ (hg r hr).2.2.2.2)
  have same : N.filter cond = (nonseedWithOneModThreeFactors n).filter (· ≤ T₀) := by
    ext q
    simp [N,cond,nonseedWithOneModThreeFactors,and_assoc,and_comm]
  have partition : (N.filter cond).card+E.card=N.card :=
    card_filter_add_card_filter_not cond
  rw [same] at partition
  change N.card ≤ _
  omega

theorem uncharged_count_from_successors {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19) :
    (unchargedNonseed n).card ≤ (nonseedWithOneModThreeFactors n).card+14 := by
  let N := unchargedNonseed n
  have b := uncharged_prefix_from_successors (N.sup id) perfect repeatOdd exponent
  change (N.filter (· ≤ N.sup id)).card ≤ _ at b
  simpa only [full_prefix N (Subset.rfl : N ⊆ N), full_prefix N (successor_subset n)] using b

/-- Fixing only the count of nonseed primes whose successors contain exclusively
odd factors 1 modulo 3 suffices for a uniform bound in every exponent branch. -/
theorem bounded_successor_count_registered (M : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3=19 →
      (nonseedWithOneModThreeFactors n).card ≤ M → padicValNat 2 n ≤ A := by
  obtain ⟨A,h⟩ := bounded_nonseed_count_registered (M+14)
  refine ⟨A,?_⟩
  intro n perf rep exp cap
  have count := uncharged_count_from_successors perf rep exp
  exact h n perf rep exp (by omega)

end Erdos1052SeedBudget
