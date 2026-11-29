import SeedBudget.PeriodGaps
import Mathlib.NumberTheory.Multiplicity

namespace Erdos1052SeedBudget

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- An endpoint compatible with a marked Mersenne starting prime, even if
the intervening vertices do not belong to the registered support. -/
@[expose] def MersenneEndpoint (q : ℕ) : Prop :=
  ∃ s m j : ℕ, s%24=7 ∧ s.Prime ∧ s+1=2^(m+1) ∧ q-1=2^j*(s-1)

@[expose] noncomputable def matchedPrimes (z : ℕ) : Finset ℕ := by
  classical
  exact z.primeFactors.filter MersenneEndpoint

@[expose] noncomputable def unmatchedMultiplicity (z : ℕ) : ℕ := Ω z - (matchedPrimes z).card

private theorem prime_count (z : ℕ) : (matchedPrimes z).card ≤ Ω z := by
  classical
  apply (card_le_card (filter_subset _ _)).trans
  rw [cardFactors_apply,←Nat.toFinset_factors]
  exact List.toFinset_card_le _

theorem unmatched_seed_bound {n : ℕ} (hn : RegisteredNumber n) :
    unmatchedMultiplicity (2^(padicValNat 2 n)+1) ≤ (interiorFactors n).card+13 := by
  classical
  let z := 2^(padicValNat 2 n)+1
  let F := mersenneLeaves n \ interiorFactors n
  have select (s : ℕ) (hs : s ∈ F) : ∃ q ∈ matchedPrimes z, ∃ j, q-1=2^j*(s-1) := by
    obtain ⟨leaf,notI⟩ := mem_sdiff.mp hs
    obtain ⟨sm,seven,sp,t,t3,pure⟩ := mersenne_leaf_mark hn leaf
    have terminal : EndsAtSeed (padicValNat 2 n) s := by
      by_contra no
      exact notI (mem_interiorFactors.mpr ⟨sm,no⟩)
    obtain ⟨q,j,qp,_,_,root,_,edge⟩ := terminal
    refine ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,root,by dsimp [z]; positivity⟩,?_⟩,j,edge⟩
    exact ⟨s,t-1,j,seven,sp,by rwa [Nat.sub_add_cancel (by omega)],edge⟩
  choose! q qmem j edge using select
  have seven (s : ℕ) (h : s ∈ F) : s%24=7 :=
    (mersenne_leaf_mark hn (mem_sdiff.mp h).1).2.1
  have count : F.card≤(matchedPrimes z).card := by
    apply card_le_card_of_injOn q qmem
    intro s hs t ht eq
    exact same_mark (seven s hs) (seven t ht) ((edge s hs).symm.trans (eq ▸ edge t ht))
  have split := card_le_card_sdiff_add_card (s:=mersenneLeaves n) (t:=interiorFactors n)
  have upper := seed_factor_count_from_leaves hn.1 hn.2.1 hn.2.2.1
  change Ω z ≤ _ at upper
  change _ ≤ F.card+_ at split
  change Ω z - (matchedPrimes z).card ≤ _
  omega

theorem unmatched_mono {x y : ℕ} (yp : 0<y) (div : x∣y) :
    unmatchedMultiplicity x ≤ unmatchedMultiplicity y := by
  classical
  obtain ⟨w,rfl⟩ := div
  have xp : 0<x := Nat.pos_of_mul_pos_right yp
  have wp : 0<w := Nat.pos_of_mul_pos_left yp
  have union : matchedPrimes (x*w)=matchedPrimes x ∪ matchedPrimes w := by
    simp [matchedPrimes,Nat.primeFactors_mul xp.ne' wp.ne',filter_union]
  have bound := card_union_le (matchedPrimes x) (matchedPrimes w)
  have xlim := prime_count x
  have wlim := prime_count w
  simp only [unmatchedMultiplicity,cardFactors_mul xp.ne' wp.ne',union]
  omega

def towerSeed (u p i : ℕ) := 2^(u*p^i)+1

private theorem tower_step {u p : ℕ} (up : 0<u) (pp : p.Prime) (op : Odd p) (i : ℕ) :
    ∃ w>1, towerSeed u p (i+1)=towerSeed u p i*w := by
  let x := 2^(u*p^i)
  have xp : 1<x := Nat.one_lt_pow (Nat.mul_ne_zero up.ne' (pow_ne_zero _ pp.ne_zero)) (by decide)
  have val : towerSeed u p (i+1)=x^p+1 := by simp [towerSeed,x,pow_succ p,←Nat.mul_assoc,pow_mul]
  obtain ⟨w,hw⟩ := (show x+1 ∣ x^p+1 by simpa using Odd.nat_add_dvd_pow_add_pow x 1 op)
  refine ⟨w,?_,val.trans hw⟩
  have gt : x < x^p := by simpa using (Nat.pow_lt_pow_right xp pp.one_lt)
  by_contra! low
  have := Nat.mul_le_mul_left (x+1) low
  omega

private theorem unmatched_rises {u p i : ℕ} (up : 0<u) (pp : p.Prime) (op : Odd p)
    (gap : ∀ q, q.Prime → q ∣ towerSeed u p (i+1) → ¬q ∣ towerSeed u p i → ¬MersenneEndpoint q) :
    unmatchedMultiplicity (towerSeed u p i) < unmatchedMultiplicity (towerSeed u p (i+1)) := by
  classical
  obtain ⟨w,gt,eq⟩ := tower_step up pp op i
  have sub : matchedPrimes (towerSeed u p (i+1)) ⊆ matchedPrimes (towerSeed u p i) := by
    intro q h
    obtain ⟨f,ep⟩ := mem_filter.mp h
    have qp := Nat.prime_of_mem_primeFactors f
    have hit := Nat.dvd_of_mem_primeFactors f
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,by
      by_contra no
      exact gap q qp hit no ep,by simp [towerSeed]⟩,ep⟩
  have lim := card_le_card sub
  have old := prime_count (towerSeed u p i)
  have cost := cardFactors_pos_iff_one_lt.mpr gt
  have total := cardFactors_mul (show towerSeed u p i≠0 by simp [towerSeed]) (by omega : w≠0)
  rw [←eq] at total
  unfold unmatchedMultiplicity
  omega

/-- At fixed odd p all but a fixed power of p^i must divide a period m
of 2 modulo p^(i+1). The loss is independent of the layer. -/
private theorem period_divisibility {p : ℕ} (pp : p.Prime) (op : Odd p) :
    ∃ C : ℕ, ∀ j m : ℕ, 0<m → p^(C+j+1) ∣ 2^m-1 → p^j ∣ m := by
  let : Fact p.Prime := ⟨pp⟩
  let x := 2^(p-1)
  have x1 : 1<x := Nat.one_lt_pow (by have := pp.two_le; omega) (by decide)
  have ferm := Nat.ModEq.pow_totient (Nat.prime_two.coprime_iff_not_dvd.mpr op.not_two_dvd_nat)
  rw [Nat.totient_prime pp] at ferm
  have pd : p ∣ x-1 := (Nat.modEq_iff_dvd' x1.le).mp ferm.symm
  have no : ¬p ∣ x := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h)
    exact op.not_two_dvd_nat (e ▸ dvd_refl p)
  let C := padicValNat p (x-1)
  refine ⟨C,?_⟩
  intro j m mp dv
  have sub : 2^m-1 ∣ x^m-1 := by
    simpa only [x,one_pow,←pow_mul,Nat.mul_comm m (p-1)] using Nat.sub_dvd_pow_sub_pow (2^m) 1 (p-1)
  have xn : x^m-1≠0 := by have := Nat.one_lt_pow mp.ne' x1; omega
  have lo := (padicValNat_dvd_iff_le xn).mp (dv.trans sub)
  have lte := padicValNat.pow_sub_pow op x1 pd no mp.ne'
  rw [one_pow] at lte
  rw [lte] at lo
  apply (padicValNat_dvd_iff_le mp.ne').mpr
  change C+j+1 ≤ C+_ at lo
  omega

/-- Every fixed odd prime tower, with any fixed positive core, has an
arithmetic progression where no new prime can be a Mersenne endpoint. -/
theorem unconditional_empty_layers {u p : ℕ} (up : 0<u) (pp : p.Prime) (op : Odd p) :
    ∃ N P : ℕ, 0<P ∧ ∀ h q, let i := N+h*P
      q.Prime → q ∣ towerSeed u p (i+1) → ¬q ∣ towerSeed u p i → ¬MersenneEndpoint q := by
  classical
  obtain ⟨C,force⟩ := period_divisibility pp op
  let B := u*p^C*(p-1)
  obtain ⟨N,P,period,miss⟩ := affine_prime_gaps (Icc 1 B) pp (by decide : 0<1)
    (Nat.coprime_one_right p) (fun _ h => (mem_Icc.mp h).1)
  refine ⟨C+N,P,period,?_⟩
  intro h q
  let l := N+h*P
  let i := C+l
  dsimp only
  rw [Nat.add_assoc C N]
  change q.Prime → q ∣ towerSeed u p (i+1) → ¬q ∣ towerSeed u p i → ¬MersenneEndpoint q
  rintro qp root old ⟨s,m,j,seven,sp,pure,edge⟩
  have mp : 0<m := by
    by_contra! bad
    rw [show m=0 by omega] at pure
    norm_num at pure
    omega
  have pt : (m+1).Prime := (Nat.prime_of_pow_sub_one_prime (by omega : m+1≠1)
    (show (2^(m+1)-1).Prime from (show 2^(m+1)-1=s by omega) ▸ sp)).2
  have q2 : q≠2 := by
    rintro rfl
    have dv : 2 ∣ 2^(u*p^(i+1)) := dvd_pow_self 2 (Nat.mul_ne_zero up.ne' (pow_ne_zero _ pp.ne_zero))
    change 2 ∣ 2^(u*p^(i+1))+1 at root
    omega
  have periodDiv := relative_mersenne_period pp op qp q2 root old edge pure
  obtain ⟨c,hc⟩ := force l m mp periodDiv
  have weight : 2^m≤s-1 := by
    rw [pow_succ] at pure
    have := Nat.one_lt_pow mp.ne' (by decide : 1<2)
    omega
  have budget := terminal_layer_budget {s} (fun _ => q) (fun _ => j) (fun _ => m)
    (Nat.mul_pos up (pow_pos pp.pos i)) op pp.one_lt (by simpa) (by simpa) (by
      simp only [mem_singleton,forall_eq]
      exact ⟨qp,by simpa only [towerSeed,pow_succ p,←Nat.mul_assoc] using root,old,edge⟩)
  simp only [sum_singleton] at budget
  have cb : c<B := by
    have eq : u*p^i*(p-1)=p^l*B := by dsimp [i,B]; rw [pow_add]; ring
    rw [eq,hc] at budget
    exact Nat.lt_of_mul_lt_mul_left (by omega : p^l*c<p^l*B)
  have cp : 0<c := by by_contra! z; rw [show c=0 by omega,mul_zero] at hc; omega
  exact miss h (m+1) pt c (mem_Icc.mpr ⟨cp,cb.le⟩) (by change 1*(m+1)=1+c*p^l; rw [one_mul,hc,Nat.mul_comm c]; omega)

private theorem tower_dvd {u p i j : ℕ} (up : 0<u) (pp : p.Prime) (op : Odd p) (lt : i≤j) :
    towerSeed u p i ∣ towerSeed u p j := by
  induction j,lt using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    obtain ⟨w,_,eq⟩ := tower_step up pp op j
    exact ih.trans ⟨w,eq⟩

/-- A fixed odd prime can occur only to bounded multiplicity in the odd
cofactor of a fixed core when the interior marked count is bounded. -/
theorem interior_tower_height (M : ℕ) {u p : ℕ} (up : 0<u) (pp : p.Prime) (op : Odd p) :
    ∃ H : ℕ, ∀ n k w, RegisteredNumber n → padicValNat 2 n=(u*p^k)*w →
    Odd w → (interiorFactors n).card ≤ M → k≤H := by
  obtain ⟨N,P,pos,miss⟩ := unconditional_empty_layers up pp op
  have lower (h : ℕ) : h ≤ unmatchedMultiplicity (towerSeed u p (N+h*P)) := by
    induction h with
    | zero => exact Nat.zero_le _
    | succ h ih =>
      have rise := unmatched_rises up pp op (miss h)
      have lt : N+h*P+1 ≤ N+(h+1)*P := by rw [Nat.succ_mul]; omega
      have mono := unmatched_mono (show 0<towerSeed u p (N+(h+1)*P) by simp [towerSeed])
        (tower_dvd up pp op lt)
      omega
  refine ⟨N+(M+14)*P,?_⟩
  intro n k w hn form ow mi
  by_contra! big
  have dv : towerSeed u p k ∣ 2^(padicValNat 2 n)+1 := by
    rw [form,pow_mul]
    simpa only [towerSeed,one_pow] using Odd.nat_add_dvd_pow_add_pow (2^(u*p^k)) 1 ow
  have mono := unmatched_mono (by positivity : 0<2^(padicValNat 2 n)+1)
    ((tower_dvd up pp op big.le).trans dv)
  have count := lower (M+14)
  have bound := unmatched_seed_bound hn
  omega

/-- For a fixed core it suffices to bound the number of distinct primes in
the odd cofactor. Prime multiplicities are unrestricted. -/
theorem interior_distinct_cofactor (M r : ℕ) (u : ℕ) (up : 0<u) :
    ∃ A : ℕ, ∀ n v, RegisteredNumber n → padicValNat 2 n=u*v → Odd v →
    (interiorFactors n).card ≤ M → v.primeFactors.card ≤ r → padicValNat 2 n≤A := by
  classical
  induction r generalizing u with
  | zero =>
    refine ⟨u,?_⟩
    intro n v hn form ov mi count
    have empty := card_eq_zero.mp (show v.primeFactors.card=0 by omega)
    have one := (Nat.primeFactors_eq_empty.mp empty).resolve_left ov.pos.ne'
    simpa [one] using form.le
  | succ r ih =>
    let T := startCut (2*(M+(2^u+1).primeFactors.card)+43)
    have enough (p : ℕ) : ∃ A : ℕ, ∀ n v, RegisteredNumber n → padicValNat 2 n=u*v →
        Odd v → (interiorFactors n).card ≤ M → v.primeFactors.card ≤ r+1 →
        p.Prime → p∣v → padicValNat 2 n≤A := by
      by_cases good : p.Prime ∧ Odd p
      · obtain ⟨pp,op⟩ := good
        obtain ⟨H,height⟩ := interior_tower_height M up pp op
        have next (k : ℕ) := ih (u*p^k) (Nat.mul_pos up (pow_pos pp.pos k))
        choose cap bound using next
        refine ⟨(range (H+1)).sup cap,?_⟩
        intro n v hn form ov mi size _ pv
        let k := v.factorization p
        let w := v/(p^k)
        have vw : v=p^k*w := (Nat.ordProj_mul_ordCompl_eq_self v p).symm
        have ow := (Nat.odd_mul.mp (vw ▸ ov)).2
        have eq : padicValNat 2 n=u*p^k*w := by rw [form,vw,Nat.mul_assoc]
        have kh := height n k w hn eq ow mi
        have sub : w.primeFactors ⊆ v.primeFactors.erase p := by
          intro x hx
          obtain ⟨xp,xw,_⟩ := Nat.mem_primeFactors.mp hx
          refine mem_erase.mpr ⟨by rintro rfl; exact Nat.not_dvd_ordCompl pp ov.pos.ne' xw,?_⟩
          exact Nat.mem_primeFactors.mpr ⟨xp,xw.trans (Nat.ordCompl_dvd v p),ov.pos.ne'⟩
        have cut := card_le_card sub
        rw [card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨pp,pv,ov.pos.ne'⟩)] at cut
        exact (bound k n w hn eq ow mi (by omega)).trans (le_sup (f:=cap) (mem_range.mpr (by omega)))
      · refine ⟨0,?_⟩
        intro n v hn form ov mi size pp pv
        exact False.elim (good ⟨pp,pp.odd_of_ne_two (fun e => ov.not_two_dvd_nat (e ▸ pv))⟩)
    choose cap bound using enough
    refine ⟨max T ((range T).sup cap),?_⟩
    intro n v hn form ov mi size
    have sub : interiorWindow n T ⊆ interiorFactors n := by
      intro s h
      obtain ⟨m,_,no⟩ := mem_filter.mp h
      exact mem_interiorFactors.mpr ⟨m,no⟩
    rcases terminal_factor_alternative hn.1 hn.2.1 hn.2.2.1 form ov ((card_le_card sub).trans mi)
      with stop|⟨p,pp,pv,lo⟩
    · exact stop.le.trans (le_max_left _ _)
    · exact (bound p n v hn form ov mi size pp pv).trans
        ((le_sup (f:=cap) (mem_range.mpr lo)).trans (le_max_right _ _))

/-- All odd exponents, with arbitrarily many repeated prime factors,
are controlled by the single interior count. -/
theorem odd_interior_bound (M : ℕ) : ∃ A : ℕ, ∀ n, RegisteredNumber n →
    Odd (padicValNat 2 n) → (interiorFactors n).card ≤ M → padicValNat 2 n ≤ A := by
  obtain ⟨A,spec⟩ := interior_distinct_cofactor M 3 1 (by decide)
  exact ⟨A,fun n hn odd mi => spec n _ hn (by simp) odd mi
    (unitaryPerfect_odd_at_most_three hn.1 hn.2.1 hn.2.2.1 odd)⟩

/-- Exact registered H3 needs only the interior marked count for odd a.
For even a, an extra bound on the number of distinct odd prime factors of
a suffices. The multiplicities of those primes may grow arbitrarily. -/
theorem exact_H3_iff_interior_and_distinct_even :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
    ∃ M : ℕ, ∀ n, RegisteredNumber n → (interiorFactors n).card ≤ M ∧
      ∀ e v : ℕ, 0<e → Odd v → padicValNat 2 n=2^e*v → v.primeFactors.card≤M := by
  classical
  constructor
  · intro h
    obtain ⟨A,acap⟩ := exact_H3_iff_registered_bound.mp h
    obtain ⟨I,icap⟩ := exact_H3_iff_interior_and_mersenne.mp h
    refine ⟨max A I,?_⟩
    intro n hn
    refine ⟨(icap n hn).1.trans (le_max_right _ _),?_⟩
    intro e v ep ov form
    have incl : v.primeFactors ⊆ Icc 1 v := fun x hx => mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hx).pos,Nat.le_of_dvd ov.pos (Nat.dvd_of_mem_primeFactors hx)⟩
    have ct := card_le_card incl
    rw [Nat.card_Icc] at ct
    have le := Nat.le_mul_of_pos_left v (Nat.two_pow_pos e)
    have cap := acap n hn
    exact (show v.primeFactors.card≤A by omega).trans (le_max_left _ _)
  · rintro ⟨M,all⟩
    rw [exact_H3_iff_registered_bound]
    obtain ⟨A,oddBound⟩ := odd_interior_bound M
    have each (e : ℕ) := interior_distinct_cofactor M M (2^e) (Nat.two_pow_pos e)
    choose cap bound using each
    let H := 2*startCut (2*M+43)
    refine ⟨max A ((range H).sup cap),?_⟩
    intro n hn
    obtain ⟨mi,extra⟩ := all n hn
    obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
    have age := card_two_budget pr (fun h => absent 2 h (by decide)) bal
    obtain ⟨e,v,ov,form⟩ := Nat.exists_eq_two_pow_mul_odd (show padicValNat 2 n≠0 by omega)
    by_cases zero : e=0
    · rw [zero,pow_zero,one_mul] at form
      exact (oddBound n hn (form ▸ ov) mi).trans (le_max_left _ _)
    · have el := interior_dyadic_bound hn.1 hn.2.1 hn.2.2.1 mi (show 2^e ∣ padicValNat 2 n from ⟨v,form⟩)
      exact (bound e n v hn form ov mi (extra e v (by omega) ov form)).trans
        ((le_sup (f:=cap) (mem_range.mpr el)).trans (le_max_right _ _))

end Erdos1052SeedBudget
