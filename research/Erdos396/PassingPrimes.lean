module

public import RepairedCutoff
public import FiniteMiddle

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

def passingPrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => m.factorization p≤m.centralBinom.factorization p)

def failingPrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => m.centralBinom.factorization p<m.factorization p)

theorem gains_prime {m n : ℕ} (before : m<n) (div : m∣n) (cop : m.Coprime (n/m)) :
    m.primeFactors.card<n.primeFactors.card := by
  have np : 0<n := by omega
  have eq := Nat.mul_div_cancel' div
  have big : 1<n/m := by
    by_contra! low
    have short := Nat.mul_le_mul_left m low
    rw [eq,Nat.mul_one] at short
    omega
  let p := (n/m).minFac
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have seen : p∣n/m := Nat.minFac_dvd _
  have visit : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime,
    (eq ▸ seen.trans (dvd_mul_left _ m)),np.ne'⟩
  have old : p∉m.primeFactors := by
    intro pm
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,Nat.dvd_of_mem_primeFactors pm,seen⟩) cop
  have subset := Finset.insert_subset visit (Nat.primeFactors_mono div np.ne')
  have card := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem old] at card
  exact card

theorem old_primes_pass {m n : ℕ} (hm : 0<m) (hn : 0<n) (div : m∣n)
    (pass : m∣n.centralBinom) (cop : m.Coprime (n/m)) : m.primeFactors⊆passingPrimes n := by
  intro p seen
  have prime := Nat.prime_of_mem_primeFactors seen
  have pm := Nat.dvd_of_mem_primeFactors seen
  have no : ¬p∣n/m := fun hit => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,pm,hit⟩) cop
  have quot := Nat.div_pos (Nat.le_of_dvd hn div) hm
  have val : n.factorization p=m.factorization p := by
    have eq := congrArg (fun x : ℕ => x.factorization p) (Nat.mul_div_cancel' div)
    rw [Nat.factorization_mul hm.ne' quot.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,
      Nat.add_zero] at eq
    exact eq.symm
  refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono div hn.ne' seen,?_⟩
  rw [val]
  exact (Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero _)).mpr pass p

theorem failing_count_lt {m X C : ℕ} (hm : 0<m) (mx : m≤X) (cp : 0<C)
    (local' : ∀ p : ℕ, p.Prime → p^C≤X → m.factorization p≤m.centralBinom.factorization p) :
    (failingPrimes m).card<C := by
  have sub : failingPrimes m⊆middleFactors m X C := by
    intro p visit
    obtain ⟨inside,no⟩ := Finset.mem_filter.mp visit
    exact Finset.mem_filter.mpr ⟨inside,Nat.lt_of_not_ge (fun below =>
      no.not_ge (local' p (Nat.prime_of_mem_primeFactors inside) below))⟩
  have count : (middleFactors m X C).card≤∑ p∈middleFactors m X C, m.factorization p := calc
    _ = ∑ _∈middleFactors m X C, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun p mem => by
      have visit := (Finset.mem_filter.mp mem).1
      exact ((Nat.prime_of_mem_primeFactors visit).dvd_iff_one_le_factorization hm.ne').mp
        (Nat.dvd_of_mem_primeFactors visit))
  exact ((Finset.card_le_card sub).trans count).trans_lt (middle_multiplicity_lt hm mx cp)

/-- Simultaneously across every site: arbitrarily many distinct prime
divisors pass, while fewer than C fail, with C fixed independently of
the desired number that pass. The complete power-smoothness is retained. -/
theorem arbitrarily_many_passing_primes (L w B T Q : ℕ) (hq : 0<Q) :
    ∃ C : ℕ, 0<C ∧ ∀ K A : ℕ, ∃ X>A, L<X ∧ Q∣X ∧ ∀ s : ℕ, 0<s → s≤L →
      K≤(passingPrimes (X-s)).card ∧ (failingPrimes (X-s)).card<C ∧
      (∀ p : ℕ, p.Prime → p^C≤X → (X-s).factorization p≤(X-s).centralBinom.factorization p) ∧
      ∀ p : ℕ, p.Prime →
        (p≤B → (X-s).factorization p+T≤(X-s).centralBinom.factorization p) ∧
        (L<p → p∣X-s → (p^((X-s).factorization p))^w≤X-s) := by
  have ap : 0<binomialAlignment L := pow_pos (Nat.factorial_pos _) _
  obtain ⟨D,R,dp,rp,all⟩ := simultaneous_primary_windows L w B T (Q*binomialAlignment L) (Nat.mul_pos hq ap)
  let F (t : ℕ) := D*(R*t)^R
  have form (t u : ℕ) : F (t*u)=F t*u^R := by
    dsimp only [F]
    rw [←Nat.mul_assoc R t u,mul_pow,Nat.mul_assoc]
  have lx (t : ℕ) (tp : 0<t) : L<F t := (all _ (Nat.mul_pos rp tp)).1
  have rx (t : ℕ) : R∣F t := (dvd_mul_right R t).trans
    ((dvd_pow_self (R*t) rp.ne').trans (dvd_mul_left _ D))
  have align (t : ℕ) (tp : 0<t) : binomialAlignment L∣F t :=
    (dvd_mul_left _ Q).trans (all _ (Nat.mul_pos rp tp)).2.1
  have many (K : ℕ) : ∃ t>0, ∀ s : ℕ, 0<s → s≤L → K≤(F t-s).primeFactors.card := by
    induction K with
    | zero => exact ⟨1,by decide,fun _ _ _ => Nat.zero_le _⟩
    | succ K ih =>
      obtain ⟨t,tp,old⟩ := ih
      obtain ⟨u,up,pass⟩ := aligned_primary_extension (lx t tp) (rx t) (align t tp) 1
      refine ⟨t*u,Nat.mul_pos tp (by omega),?_⟩
      intro s hs hsL
      obtain ⟨div,_,co⟩ := pass s hs hsL
      have more : F t<F t*u^R := by
        simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow rp.ne' up)
          (Nat.zero_lt_of_lt (lx t tp))
      have hx := lx t tp
      rw [form]
      exact Nat.succ_le_of_lt ((old s hs hsL).trans_lt (gains_prime (by omega : F t-s<F t*u^R-s) div co))
  let C := logRepairDepth L R R
  have cp : 0<C := by dsimp only [C,logRepairDepth];omega
  refine ⟨C,cp,?_⟩
  intro K A
  obtain ⟨t,tp,previous⟩ := many K
  obtain ⟨u,large,hold⟩ := repaired_logarithmic_window (lx t tp) rp (rx t) (align t tp) A
  have up : 0<u := by omega
  have bigger : u≤F t*u^R := (Nat.le_self_pow rp.ne' u).trans
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (lx t tp)))
  have xx := (lx t tp).trans_le (Nat.le_mul_of_pos_right (F t) (pow_pos up R))
  have data := all _ (Nat.mul_pos rp (Nat.mul_pos tp up))
  refine ⟨F t*u^R,large.trans_le bigger,xx,?_,?_⟩
  · rw [←form]
    exact (dvd_mul_right Q _).trans data.2.1
  · intro s hs hsL
    obtain ⟨div,passed,co,local'⟩ := hold s hs hsL
    have hx := lx t tp
    have mpos : 0<F t-s := by omega
    have npos : 0<F t*u^R-s := by omega
    refine ⟨(previous s hs hsL).trans (Finset.card_le_card (old_primes_pass mpos npos div passed co)),
      failing_count_lt npos (Nat.sub_le _ _) cp local',local',?_⟩
    rw [←form]
    exact data.2.2 s hs hsL

end Erdos396.LocalCarries
