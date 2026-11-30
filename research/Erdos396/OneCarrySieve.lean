module

public import AffineCutoff

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- Numbers with h digits all strictly below the forcing threshold. -/
def lowDigitResidues (p h : ℕ) : Finset ℕ :=
  (range (p^h)).filter (fun n => largePositions p h n=∅)

private theorem lowDigitResidues_zero (p : ℕ) : lowDigitResidues p 0={0} := by
  ext n
  simp [lowDigitResidues,largePositions]

private theorem lowDigitResidues_card (p h : ℕ) (hp : 0<p) :
    (lowDigitResidues p h).card=((p+1)/2)^h := by
  induction h with
  | zero => simp [lowDigitResidues_zero]
  | succ h ih =>
    let b := (p+1)/2
    let P := p^h
    let f (x : ℕ×ℕ) := P*x.1+x.2
    have Ppos : 0<P := pow_pos hp _
    have small (n : ℕ) (hn : n∈lowDigitResidues p h) : n<P :=
      Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have dec (j n : ℕ) (hn : n<P) : (f (j,n))/P=j := by
      dsimp [f]
      rw [Nat.mul_add_div Ppos,Nat.div_eq_of_lt hn,Nat.add_zero]
    have rem (j n : ℕ) (hn : n<P) : (f (j,n))%P=n := by
      dsimp [f]
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hn]
    have image : ((range b) ×ˢ lowDigitResidues p h).image f=lowDigitResidues p (h+1) := by
      have positions (j n : ℕ) (hj : j<p) (hn : n<P) :
          largePositions p (h+1) (f (j,n)) =
            if p≤2*j then insert h (largePositions p h n) else largePositions p h n := by
        have mod : f (j,n) ≡ n [MOD p^h] := by
          change f (j,n)%P=n%P
          rw [rem j n hn,Nat.mod_eq_of_lt hn]
        have top : digit p h (f (j,n))=j := by
          unfold digit
          rw [dec j n hn,Nat.mod_eq_of_lt hj]
        have eq : largePositions p (h+1) (f (j,n)) =
          if p≤2*j then insert h (largePositions p h (f (j,n)))
          else largePositions p h (f (j,n)) := by
          simp only [largePositions,Finset.range_add_one,Finset.filter_insert,top]
        rw [eq,positions_eq_of_mod mod]
      ext q
      constructor
      · intro mem
        obtain ⟨⟨j,n⟩,inProd,rfl⟩ := Finset.mem_image.mp mem
        obtain ⟨hj,hn⟩ := Finset.mem_product.mp inProd
        have jb := Finset.mem_range.mp hj
        have np := small n hn
        have jp : j<p := by dsimp [b] at jb; omega
        have no : ¬p≤2*j := by dsimp [b] at jb; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩
        · change P*j+n<P*p
          have big := Nat.mul_le_mul_left P (show j+1≤p by omega)
          rw [Nat.mul_add,Nat.mul_one] at big
          omega
        · rw [positions j n jp np,if_neg no]
          exact (Finset.mem_filter.mp hn).2
      · intro mem
        obtain ⟨hq,clear⟩ := Finset.mem_filter.mp mem
        have big : q<P*p := by simpa only [P,pow_succ] using Finset.mem_range.mp hq
        let j := q/P
        let n := q%P
        have jp : j<p := (Nat.div_lt_iff_lt_mul Ppos).mpr (by simpa [Nat.mul_comm] using big)
        have np : n<P := Nat.mod_lt _ Ppos
        have eq : f (j,n)=q := by
          dsimp [f,j,n]
          exact Nat.div_add_mod _ _
        rw [←eq,positions j n jp np] at clear
        have no : ¬p≤2*j := by
          intro h'
          rw [if_pos h'] at clear
          have hit : h∈insert h (largePositions p h n) := Finset.mem_insert_self _ _
          rw [clear] at hit
          exact Finset.notMem_empty _ hit
        have jb : j<b := by dsimp [b]; omega
        exact Finset.mem_image.mpr ⟨(j,n),Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr jb,Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr np,by rwa [if_neg no] at clear⟩⟩,eq⟩
    rw [←image,Finset.card_image_of_injOn,Finset.card_product,Finset.card_range,ih,pow_succ,Nat.mul_comm]
    intro x hx y hy same
    have xp := small x.2 (Finset.mem_product.mp hx).2
    have yp := small y.2 (Finset.mem_product.mp hy).2
    exact Prod.ext (by simpa only [dec x.1 x.2 xp,dec y.1 y.2 yp] using congrArg (· / P) same)
      (by simpa only [rem x.1 x.2 xp,rem y.1 y.2 yp] using congrArg (· % P) same)

/-- Rejected residues for a simple divisor: the first digit is zero and
the next h digits never force an outgoing carry. -/
def oneCarryReject (p h : ℕ) : Finset ℕ :=
  (lowDigitResidues p h).image (p*·)

theorem oneCarryReject_card (p h : ℕ) (hp : 0<p) :
    (oneCarryReject p h).card=((p+1)/2)^h := by
  rw [oneCarryReject,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  exact lowDigitResidues_card p h hp

theorem mem_oneCarryReject {p n h : ℕ} (hp : p.Prime) (hit : p∣n)
    (none : n.centralBinom.factorization p=0) :
    n%p^(h+1) ∈ oneCarryReject p h := by
  let q := (n/p)%p^h
  have shifted : q ≡ n/p [MOD p^h] := Nat.mod_modEq _ _
  have zero : largePositions p h q=∅ := by
    rw [positions_eq_of_mod shifted]
    apply Finset.card_eq_zero.mp
    have c := Nat.eq_zero_of_le_zero (none ▸ block_carries hp n 1 h)
    simpa only [pow_one] using c
  refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),zero⟩,?_⟩
  dsimp [q]
  rw [pow_succ',Nat.mod_mul,Nat.mod_eq_zero_of_dvd hit,Nat.zero_add]

private theorem relative_one_carry_cost {N p h : ℕ} (hp : 3≤p) (hn : p^(h+1)≤N) :
    (((N/p^(h+1)+1)*1*((p+1)/2)^h:ℕ):ℝ) ≤
      2*(N:ℝ)*1*(1/(p:ℝ))*(2/3:ℝ)^h := by
  have rate : (((p+1)/2:ℕ):ℝ) ≤ (2/3:ℝ)*(p:ℝ)^1 := by
    have h : 3*((p+1)/2)≤2*p := by omega
    have hr : (3:ℝ)*(((p+1)/2:ℕ):ℝ)≤2*(p:ℝ) := by exact_mod_cast h
    rw [pow_one]
    linarith
  simpa only [one_mul,Nat.cast_one] using relative_parameter_cost_with_mass
    (R:=1) (h:=h) (b:=1) (by omega : 0<p) (by simpa only [one_mul] using hn) rate

/-- A digit depth for a single carry. Two digits reduce the excluded
mass by more than one half. -/
def oneCarryDepth (L : ℕ) : ℕ := 2*(Nat.log 2 (64*(L+1))+1)

private theorem oneCarryDepth_decay (L : ℕ) :
    (2/3:ℝ)^(oneCarryDepth L)<1/(32*((L:ℝ)+1)*((1:ℝ)+1)) := by
  let K := 64*(L+1)
  let i := Nat.log 2 K+1
  have rise : K<2^i := Nat.lt_pow_succ_log_self (by decide) K
  have realRise : (K:ℝ)<(2:ℝ)^i := by exact_mod_cast rise
  have pos : (0:ℝ)<K := by dsimp [K]; positivity
  calc
    (2/3:ℝ)^(oneCarryDepth L) = ((2/3:ℝ)^2)^i := by
      change (2/3:ℝ)^(2*i)=_
      rw [pow_mul]
    _ ≤ (1/2:ℝ)^i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ < 1/(32*((L:ℝ)+1)*((1:ℝ)+1)) := by
      have eq : (1/2:ℝ)^i=1/(2:ℝ)^i := by simp only [one_div,inv_pow]
      have castK : (K:ℝ)=32*((L:ℝ)+1)*((1:ℝ)+1) := by
        dsimp [K]
        push_cast
        ring
      rw [eq,←castK]
      exact one_div_lt_one_div_of_lt pos realRise

/-- On the same affine progression, a short digit sieve gives one carry
at every visiting prime below the given cutoff and avoids any prescribed
exceptional set of at most half the parameters. -/
theorem affine_one_carry_avoiding (U V L J A N : ℕ) (Z : Finset ℕ)
    (avoid : 2*Z.card≤N) (fit : (2^(2^J))^(oneCarryDepth L+1)≤N)
    (positive : ∀ t∈Ico A (A+N), L<U+V*t) :
    ∃ t∈Ico A (A+N), t∉Z ∧ ∀ s : ℕ, 0<s → s≤L →
      ∀ p : ℕ, p.Prime → p≠2 → L<p → p<2^(2^J) → ¬p∣V → p∣U+V*t-s →
        0<(U+V*t-s).centralBinom.factorization p := by
  classical
  have fit' : (2^(2^J))^(1*oneCarryDepth L+1)≤N := by simpa using fit
  have relative (p h : ℕ) (hp : 3≤p) (hn : p^(1*h+1)≤N) :
      (((N/p^(1*h+1)+1)*1*((p+1)/2)^h:ℕ):ℝ) ≤
        2*(N:ℝ)*(↑(1:ℕ):ℝ)*(1/(p:ℝ))*(2/3:ℝ)^h := by
    simpa only [one_mul,Nat.cast_one] using
      relative_one_carry_cost (N:=N) (h:=h) hp (by simpa only [one_mul] using hn)
  obtain ⟨P,depth,primes,contains,margin⟩ := parameter_cutoff_budget_with_mass 1 L J N
    (oneCarryDepth L) 1 (fun p => (p+1)/2) (2/3) (by norm_num)
    relative fit' (by simpa only [Nat.cast_one] using oneCarryDepth_decay L)
  let S := P.filter (fun p => ¬p∣V)
  let z (p : ℕ) := p^(depth p+1)
  let cost (p : ℕ) := (N/z p+1)*1*((p+1)/2)^(depth p)
  let residues (s p : ℕ) := (oneCarryReject p (depth p)).image (fun r => (s+r)%z p)
  let fail (s p : ℕ) := (Ico A (A+N)).filter (fun t => (U+V*t)%z p∈residues s p)
  let excluded := (range L).biUnion (fun i => S.biUnion (fun p => fail (i+1) p))
  have site (i p : ℕ) (mem : p∈S) : (fail (i+1) p).card≤cost p := by
    obtain ⟨pin,unit⟩ := Finset.mem_filter.mp mem
    have prime := (primes p pin).1
    have co : (z p).Coprime V := (prime.coprime_iff_not_dvd.mpr unit).pow_left _
    have card := (Finset.card_image_le : (residues (i+1) p).card≤(oneCarryReject p (depth p)).card)
    rw [oneCarryReject_card _ _ prime.pos] at card
    exact (affine_residues_card (A:=A) (N:=N) (a:=U) (pow_pos prime.pos _) co _).trans
      (by
        change (N/z p+1)*(residues (i+1) p).card≤cost p
        dsimp only [cost]
        rw [Nat.mul_one]
        exact Nat.mul_le_mul_left (N/z p+1) card)
  have sum : (∑ p∈S, cost p)≤∑ p∈P, cost p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros;omega)
  have total : excluded.card≤L*(∑ p∈P,cost p) := calc
    _ ≤ ∑ i∈range L, (S.biUnion (fun p => fail (i+1) p)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈range L, ∑ p∈S, cost p :=
      Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le.trans (Finset.sum_le_sum (site i)))
    _ = L*(∑ p∈S, cost p) := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ sum
  simp only [one_mul] at margin
  change 2*(L*∑ p∈P,cost p)<N at margin
  have gap : (excluded∪Z).card<(Ico A (A+N)).card := by
    have cover := Finset.card_union_le excluded Z
    simp
    omega
  obtain ⟨t,ht,out⟩ := Finset.exists_mem_notMem_of_card_lt_card gap
  rw [Finset.mem_union,not_or] at out
  refine ⟨t,ht,out.2,?_⟩
  intro s hs hsL p hp odd big cap unit hit
  have mem : p∈S := Finset.mem_filter.mpr ⟨contains p hp odd big cap,unit⟩
  by_contra! no
  have zero : (U+V*t-s).centralBinom.factorization p=0 := by omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply out.1
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),Finset.mem_biUnion.mpr
    ⟨p,mem,Finset.mem_filter.mpr ⟨ht,Finset.mem_image.mpr ⟨(U+V*t-(i+1))%z p,?_,?_⟩⟩⟩⟩
  · exact mem_oneCarryReject hp hit zero
  · rw [Nat.add_mod_mod, Nat.add_sub_of_le (by have := positive t ht; omega)]

end Erdos396.LocalCarries
