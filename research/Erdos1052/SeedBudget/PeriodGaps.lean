import SeedBudget.MersenneTerminal
import Mathlib.NumberTheory.Fermat
import Mathlib.FieldTheory.Finite.Basic

namespace Erdos1052SeedBudget

open Finset

/-- For any finite list of positive coefficients a common progression of
exponents misses primes in every one of the affine equations. -/
theorem affine_prime_gaps (C : Finset ℕ) {p b : ℕ} (pp : p.Prime) (bp : 0<b)
    (cop : p.Coprime b) (pos : ∀ c ∈ C, 0<c) :
    ∃ N P : ℕ, 0<P ∧ ∀ h t, t.Prime → ∀ c ∈ C, b*t ≠ b+c*p^(N+h*P) := by
  classical
  let z := fun c => b+c*p
  let P := ∏ c ∈ C, (z c).totient
  let K := C.sup z
  have period : 0<P := Finset.prod_pos (fun c _ => Nat.totient_pos.mpr
    (show 0<z c by dsimp [z]; omega))
  let N := 1+(b*K)*P
  refine ⟨N,P,period,?_⟩
  intro h t tp c hc eq
  have cp := pos c hc
  have zp : b < z c := Nat.lt_add_of_pos_right (Nat.mul_pos cp pp.pos)
  have copz : p.Coprime (z c) := by
    apply pp.coprime_iff_not_dvd.mpr
    intro dv
    exact pp.coprime_iff_not_dvd.mp cop ((Nat.dvd_add_iff_left (dvd_mul_left p c)).mpr dv)
  obtain ⟨u,hu⟩ := (show (z c).totient ∣ P from dvd_prod_of_mem _ hc)
  have modP : p^P ≡ 1 [MOD z c] := by
    rw [hu,pow_mul]
    simpa using (Nat.ModEq.pow_totient copz).pow u
  have same : p^(N+h*P) ≡ p [MOD z c] := by
    rw [show N+h*P=1+P*(b*K+h) by dsimp [N]; ring,pow_add,pow_one,pow_mul]
    simpa using ((modP.pow (b*K+h)).mul_left p)
  have dv : z c ∣ b*t := by
    apply Nat.modEq_zero_iff_dvd.mp
    rw [eq]
    exact (((same.mul_left c).add_left b).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (z c))))
  have big : K<t := by
    by_contra! small
    have upper := Nat.mul_le_mul_left b small
    have lower := Nat.mul_le_mul_left (b*K) period
    have hi := (Nat.lt_two_pow_self (n:=N+h*P)).trans_le (Nat.pow_le_pow_left pp.two_le _)
    have hi2 := Nat.mul_le_mul_right (p^(N+h*P)) cp
    have idxle : b*K≤N+h*P := by dsimp [N]; omega
    omega
  have below := (le_sup (f:=z) hc).trans_lt big
  have tc := tp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (bp.trans zp) below)
  exact (not_le_of_gt zp) (Nat.le_of_dvd bp (tc.symm.dvd_of_dvd_mul_right dv))

/-- A marked Mersenne prime with an endpoint in this layer of the seed. -/
@[expose] def MersenneOnLayer (p i s : ℕ) : Prop :=
  ∃ m q j : ℕ, s%24=7 ∧ s.Prime ∧ s+1=2^(m+1) ∧ q.Prime ∧ q≠2 ∧
    q ∣ 2^(p^(i+1))+1 ∧ ¬q ∣ 2^(p^i)+1 ∧ q-1=2^j*(s-1)

@[expose] noncomputable def evenOrder (p i : ℕ) := Nat.lcm 2 (orderOf (2 : ZMod (p^(i+1))))

theorem at_most_one_on_layer {p i : ℕ} (pp : p.Prime) (op : Odd p)
    (large : p^i*(p-1) ≤ 3*evenOrder p i) (S : Finset ℕ) (all : ∀ s ∈ S, MersenneOnLayer p i s) :
    S.card ≤ 1 := by
  classical
  choose! m q j h using (show ∀ s ∈ S, ∃ m q j : ℕ, _ from all)
  have budget := mersenne_layer_count S q j m pp op
    (fun s hs => ⟨(h s hs).1,(h s hs).2.1,(h s hs).2.2.1⟩) (fun s hs => (h s hs).2.2.2)
  change evenOrder p i*S.card*(S.card+1)+_ < _ at budget
  by_contra! many
  have times := Nat.mul_le_mul (show 2≤S.card by omega) (show 3≤S.card+1 by omega)
  have le := Nat.mul_le_mul_left (evenOrder p i) times
  rw [←Nat.mul_assoc (evenOrder p i) S.card] at le
  omega

private theorem even_order_dvd_budget {p i : ℕ} (pp : p.Prime) (op : Odd p) :
    evenOrder p i ∣ p^i*(p-1) := by
  apply Nat.lcm_dvd
  · obtain ⟨w,hw⟩ := op
    exact dvd_mul_of_dvd_right (show 2 ∣ p-1 from ⟨w,by omega⟩) _
  · have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr op.not_two_dvd_nat).pow_right (i+1)
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient cop)
    rw [Nat.totient_prime_pow_succ pp,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at eq
    exact orderOf_dvd_of_pow_eq_one eq

/-- For fixed p>3, one entire arithmetic progression of layers has no
marked Mersenne start whenever the even order is at least a third of the totient. -/
theorem empty_mersenne_layers {p : ℕ} (pp : p.Prime) (big : 3<p) :
    ∃ N P : ℕ, 0<P ∧ ∀ h s, let i := N+h*P
      p^i*(p-1) ≤ 3*evenOrder p i → ¬MersenneOnLayer p i s := by
  classical
  let C := (Icc 1 5).image (fun j : ℕ => j*(p-1))
  have pos (c : ℕ) (hc : c∈C) : 0<c := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    exact Nat.mul_pos (mem_Icc.mp hj).1 (by omega)
  have c6 : p.Coprime 6 := by
    apply pp.coprime_iff_not_dvd.mpr
    intro dv
    rcases pp.dvd_mul.mp (show p ∣ 2*3 from dv) with h|h
    · have := Nat.le_of_dvd (by decide : 0<2) h; omega
    · have := Nat.le_of_dvd (by decide : 0<3) h; omega
  obtain ⟨N,P,ppos,miss⟩ := affine_prime_gaps C pp (by decide : 0<6) c6 pos
  refine ⟨N,P,ppos,?_⟩
  intro h s
  let i := N+h*P
  change p^i*(p-1) ≤ 3*evenOrder p i → ¬MersenneOnLayer p i s
  rintro large ⟨m,q,j,seven,sp,pure,qp,q2,root,old,edge⟩
  have op := pp.odd_of_ne_two (by omega)
  have mp : 0<m := by
    by_contra! bad
    rw [show m=0 by omega] at pure
    norm_num at pure
    omega
  have pt : (m+1).Prime := (Nat.prime_of_pow_sub_one_prime (by omega : m+1≠1)
    (show (2^(m+1)-1).Prime from (show 2^(m+1)-1=s by omega) ▸ sp)).2
  have ot := pt.odd_of_ne_two (by rintro eq; rw [eq] at pure; norm_num at pure; omega)
  have ev : 2 ∣ m := by obtain ⟨u,hu⟩ := ot; exact ⟨u,by omega⟩
  have dv := mersenne_layer_period pp op qp q2 root old edge pure
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [Nat.cast_sub (Nat.one_le_two_pow (n:=m)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at zero
  have dm : evenOrder p i ∣ m := Nat.lcm_dvd ev (orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp zero))
  have weight : 2^m≤s-1 := by
    rw [pow_succ] at pure
    have := Nat.one_lt_pow mp.ne' (by decide : 1<2)
    omega
  have budget := terminal_layer_budget {s} (fun _ => q) (fun _ => j) (fun _ => m)
    (pow_pos pp.pos i) op pp.one_lt (by simpa) (by simpa) (by
      simp only [mem_singleton,forall_eq]
      exact ⟨qp,by simpa only [pow_succ p] using root,old,edge⟩)
  simp only [sum_singleton] at budget
  let A := p^i*(p-1)
  have ap : 0<A := Nat.mul_pos (pow_pos pp.pos _) (by omega)
  obtain ⟨r,er⟩ := even_order_dvd_budget (i:=i) pp op
  change A = evenOrder p i*r at er
  have dpos := Nat.pos_of_dvd_of_pos dm mp
  have rpos : 0<r := by by_contra! z; rw [show r=0 by omega,mul_zero] at er; omega
  have r3 : r≤3 := by
    change A≤_ at large
    rw [er,Nat.mul_comm 3] at large
    exact Nat.le_of_mul_le_mul_left large dpos
  have r6 : r ∣ 6 := by interval_cases r <;> decide
  have am : A ∣ 6*m := by
    obtain ⟨v,hv⟩ := dm
    obtain ⟨u,hu⟩ := r6
    exact ⟨u*v,by rw [er,hv,hu]; ring⟩
  obtain ⟨c,hc⟩ := am
  have cpos : 0<c := by by_contra! bad; rw [show c=0 by omega,mul_zero] at hc; omega
  have c6 : c<6 := by
    by_contra! bad
    have hi := Nat.mul_le_mul_left A bad
    change j+m<A at budget
    omega
  have member : c*(p-1) ∈ C := mem_image.mpr ⟨c,mem_Icc.mpr ⟨cpos,by omega⟩,rfl⟩
  apply miss h (m+1) pt _ member
  change 6*(m+1)=6+c*(p-1)*p^i
  dsimp [A] at hc
  nlinarith only [hc]

private theorem first_layer {p k q : ℕ} (qp : q.Prime) (q3 : q≠3)
    (root : q ∣ 2^(p^k)+1) : ∃ i<k, q ∣ 2^(p^(i+1))+1 ∧ ¬q ∣ 2^(p^i)+1 := by
  induction k with
  | zero =>
    have div : q ∣ 3 := by simpa using root
    exact False.elim (q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp div))
  | succ k ih =>
    by_cases old : q ∣ 2^(p^k)+1
    · obtain ⟨i,lt,h⟩ := ih old
      exact ⟨i,by omega,h⟩
    · exact ⟨k,by omega,root,old⟩

private theorem terminal_leaf_layer {n p k s : ℕ} (hn : RegisteredNumber n)
    (form : padicValNat 2 n=p^k) (member : s ∈ mersenneLeaves n \ interiorFactors n) :
    ∃ i<k, MersenneOnLayer p i s := by
  classical
  obtain ⟨leaf,notI⟩ := mem_sdiff.mp member
  obtain ⟨e,t,pure⟩ := mem_mersenneLeaves.mp leaf
  obtain ⟨res,unpaid,_⟩ := mem_uncharged_nonseed.mp (successor_subset n e)
  obtain ⟨pr,absent,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sp := pr s res
  have s3 : s≠3 := fun eq => absent s res (by rw [eq]; decide)
  have t3 : 3≤t := by
    by_contra! h
    interval_cases t <;> norm_num at pure <;> have := sp.two_le <;> omega
  have d8 : 8∣s+1 := pure ▸ pow_dvd_pow 2 t3
  have no3 : ¬3 ∣ s := fun d => s3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three sp).mp d).symm
  have mod3 : s%3=1 := by omega
  have seven : s%24=7 := by omega
  have sm : s ∈ simpleSevenFactors n :=
    mem_filter.mpr ⟨residual_prime_factor res,seven,Or.inl ⟨t,pure⟩⟩
  have terminal : EndsAtSeed (padicValNat 2 n) s := by
    by_contra no
    exact notI (mem_interiorFactors.mpr ⟨sm,no⟩)
  rw [form] at terminal
  obtain ⟨q,j,qp,q2,q3,root,_,edge⟩ := terminal
  obtain ⟨i,lt,new,old⟩ := first_layer qp q3 root
  exact ⟨i,lt,t-1,q,j,seven,sp,by rwa [Nat.sub_add_cancel (by omega)],qp,q2,new,old,edge⟩

/-- With even order at least one third of the totient on every layer,
a fixed prime tower has bounded height if the interior count is bounded. -/
theorem third_order_height (M : ℕ) {p : ℕ} (pp : p.Prime) (big : 3<p) :
    ∃ H : ℕ, ∀ n k, RegisteredNumber n → padicValNat 2 n=p^k →
    (interiorFactors n).card ≤ M → (∀ i<k, p^i*(p-1)≤3*evenOrder p i) → k≤H := by
  classical
  obtain ⟨N,P,pos,miss⟩ := empty_mersenne_layers pp big
  refine ⟨N+(M+13)*P,?_⟩
  intro n k hn form mi near
  by_contra! large
  let F := (range (M+13)).image (fun h : ℕ => N+h*P)
  have subF : F ⊆ range k := by
    intro i hi
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hi
    have lo := Nat.mul_le_mul_right P (mem_range.mp hh).le
    exact mem_range.mpr (by omega)
  have cf : F.card=M+13 := by
    rw [show F=(range (M+13)).image (fun h : ℕ => N+h*P) from rfl,card_image_of_injective,card_range]
    intro x y eq
    exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel eq)
  let L := mersenneLeaves n \ interiorFactors n
  have assigned (s : ℕ) (hs : s ∈ L) := terminal_leaf_layer hn form hs
  choose! layer spec using assigned
  have within (s : ℕ) (hs : s ∈ L) : layer s ∈ range k \ F := by
    obtain ⟨lt,h⟩ := spec s hs
    refine mem_sdiff.mpr ⟨mem_range.mpr lt,?_⟩
    intro mem
    obtain ⟨j,hj,eq⟩ := mem_image.mp mem
    exact miss j s (eq.symm ▸ near _ lt) (eq.symm ▸ h)
  have op := pp.odd_of_ne_two (by omega)
  have bound : L.card ≤ (range k \ F).card := by
    apply card_le_card_of_injOn layer within
    intro s hs t ht eq
    by_contra ne
    obtain ⟨lt,sp⟩ := spec s hs
    have tp := (spec t ht).2
    have small := at_most_one_on_layer pp op (near _ lt) {s,t} (by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact sp
      · rw [mem_singleton.mp hx,eq]; exact tp)
    simp [ne] at small
  have split := card_le_card_sdiff_add_card (s:=mersenneLeaves n) (t:=interiorFactors n)
  have slots := card_sdiff_add_card_eq_card subF
  rw [cf,card_range] at slots
  have factor := odd_multiplier_registered hn.1 hn.2.1 hn.2.2.1
    (show padicValNat 2 n=1*p^k by simpa using form) op.pow
  rw [ArithmeticFunction.cardFactors_apply_prime_pow pp] at factor
  change (mersenneLeaves n).card ≤ L.card + (interiorFactors n).card at split
  omega

/-- Both the odd prime bigger than three and the height can vary. -/
theorem third_order_exponent_bound (M : ℕ) :
    ∃ A : ℕ, ∀ n p k, RegisteredNumber n → p.Prime → 3<p → padicValNat 2 n=p^k →
    (interiorFactors n).card ≤ M → (∀ i<k, p^i*(p-1)≤3*evenOrder p i) → padicValNat 2 n≤A := by
  classical
  let T := startCut (2*(M+(2^1+1 : ℕ).primeFactors.card)+43)
  have all (p : ℕ) : ∃ H : ℕ, ∀ n k, RegisteredNumber n → p.Prime → 3<p →
      padicValNat 2 n=p^k → (interiorFactors n).card ≤ M →
      (∀ i<k, p^i*(p-1)≤3*evenOrder p i) → k≤H := by
    by_cases good : p.Prime ∧ 3<p
    · obtain ⟨H,spec⟩ := third_order_height M good.1 good.2
      exact ⟨H,fun n k hn _ _ => spec n k hn⟩
    · exact ⟨0,fun _ _ _ pp big => False.elim (good ⟨pp,big⟩)⟩
  choose H cap using all
  refine ⟨max T ((range T).sup fun p => p^(H p)),?_⟩
  intro n p k hn pp big form mi near
  have op := pp.odd_of_ne_two (by omega)
  have sub : interiorWindow n T ⊆ interiorFactors n := by
    intro s h
    obtain ⟨m,_,no⟩ := mem_filter.mp h
    exact mem_interiorFactors.mpr ⟨m,no⟩
  have limited := (card_le_card sub).trans mi
  rcases terminal_factor_alternative hn.1 hn.2.1 hn.2.2.1
    (show padicValNat 2 n=1*p^k by simpa using form) op.pow limited with stop|⟨r,rp,div,lt⟩
  · exact stop.le.trans (le_max_left _ _)
  · have eq := (Nat.prime_dvd_prime_iff_eq rp pp).mp (rp.dvd_of_dvd_pow div)
    rw [eq] at lt
    rw [form]
    exact (Nat.pow_le_pow_right pp.pos (cap p n k hn pp big form mi near)).trans
      ((le_sup (f:=fun p => p^(H p)) (mem_range.mpr lt)).trans (le_max_right _ _))

end Erdos1052SeedBudget
