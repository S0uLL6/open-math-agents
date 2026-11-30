import SeedBudget.PrefixTail
import SeedBudget.CubicLayer
import SeedBudget.FermatHeight
import SeedBudget.MixedSquarePrimes

namespace Erdos1052SeedBudget
open Finset

/-- Factor witnesses are indexed by height and then by the odd prime.
The tag selects the linear, successor, or Mersenne condition. -/
private def factorData : ℕ → List (ℕ × ℕ × ℕ)
  | 20 => [(7, 2, 13715231989757446479963830927), (13, 2, 7524581929), (37, 0, 317), (43, 0, 11), (67, 1, 11113), (73, 0, 139), (97, 2, 67333259927), (103, 0, 7)]
  | 24 => [(7, 0, 3907), (13, 0, 7), (37, 0, 131), (43, 0, 67), (67, 0, 17), (73, 1, 3517), (97, 0, 7), (103, 0, 13)]
  | 33 => [(5, 0, 13), (11, 0, 19), (29, 0, 37), (41, 0, 7), (59, 0, 11), (71, 0, 188171), (89, 0, 31), (101, 0, 109)]
  | 34 => [(7, 0, 379), (13, 0, 11), (37, 0, 21067), (43, 0, 271), (67, 0, 2837), (73, 0, 7), (97, 0, 125429), (103, 0, 23)]
  | 35 => [(5, 0, 7), (11, 0, 13), (29, 0, 25247), (41, 0, 29), (71, 0, 59), (89, 0, 7), (101, 0, 107)]
  | 41 => [(5, 0, 7), (11, 0, 3943), (29, 0, 55849), (41, 0, 13), (59, 0, 17), (71, 0, 11), (89, 0, 7), (101, 0, 281)]
  | 44 => [(7, 0, 8803), (13, 0, 11), (37, 0, 79), (43, 0, 47), (67, 1, 34849), (97, 0, 19), (103, 0, 7)]
  | 45 => [(5, 0, 13), (11, 0, 23), (29, 0, 157), (41, 0, 7), (59, 0, 43), (71, 0, 1223), (89, 0, 11), (101, 2, 4093772061279782017)]
  | 46 => [(7, 0, 1329241), (13, 0, 17), (37, 0, 22641323), (43, 0, 317), (67, 0, 19), (73, 0, 7), (97, 0, 139), (103, 0, 523)]
  | 47 => [(5, 0, 7), (11, 0, 13), (29, 0, 121171), (41, 0, 2089), (59, 0, 732299), (71, 0, 397237), (89, 0, 7), (101, 1, 1021)]
  | 49 => [(5, 0, 23), (11, 0, 137), (29, 0, 31), (41, 0, 47), (59, 0, 7), (71, 0, 13), (89, 0, 605879), (101, 0, 7)]
  | 50 => [(7, 1, 107), (13, 0, 61), (37, 0, 23), (43, 0, 11), (67, 0, 14387), (73, 0, 1891391), (97, 0, 14014937), (103, 0, 7)]
  | 51 => [(5, 0, 11), (11, 0, 19), (29, 0, 63839), (41, 0, 7), (59, 0, 19213), (71, 0, 11), (89, 0, 2530457), (101, 0, 449)]
  | 53 => [(5, 0, 7), (11, 0, 821), (29, 0, 47), (41, 0, 13), (59, 0, 11), (71, 0, 73), (89, 0, 7), (101, 0, 877)]
  | 54 => [(7, 0, 1061), (13, 0, 7), (37, 0, 19), (43, 0, 59), (67, 0, 23), (73, 0, 83), (97, 0, 7), (103, 0, 139)]
  | 56 => [(7, 0, 14765501), (13, 0, 739), (37, 0, 45823), (43, 0, 53), (67, 0, 17), (73, 0, 179), (97, 0, 742507), (103, 0, 7)]
  | 57 => [(5, 0, 13), (11, 0, 360397031), (41, 0, 7), (59, 0, 17), (71, 1, 179), (89, 0, 3944581), (101, 0, 29)]
  | 59 => [(71, 2, 6437186188255226593699423), (5, 0, 7), (11, 0, 13), (29, 0, 31), (41, 0, 524113), (59, 0, 37), (89, 0, 7), (101, 0, 545087)]
  | 60 => [(7, 0, 113), (13, 0, 7), (37, 0, 297533), (43, 0, 11), (67, 0, 29), (73, 1, 661), (97, 0, 7), (103, 0, 13)]
  | _ => []

private def checkedPower (k c d : ℕ) : Bool :=
  decide (1<d ∧ d<2^100 ∧ 101≤k ∧ k<2^80) &&
    (HalfForest.powResidue 2 d 80 k == c%d)

private theorem checked_power_not_prime {k c d : ℕ} (small : c≤31)
    (cert : checkedPower k c d=true) : ¬ (2^k-c).Prime := by
  unfold checkedPower at cert
  simp only [Bool.and_eq_true] at cert
  obtain ⟨bounds,eq⟩ := cert
  obtain ⟨d1,dl,kl,ku⟩ := of_decide_eq_true bounds
  have power := Nat.pow_le_pow_right (by decide : 0<2) kl
  have low : c≤2^k := by omega
  have mod : c ≡ 2^k [MOD d] := by
    show c%d=2^k%d
    have h := eq_of_beq eq
    rw [HalfForest.powResidue_eq _ _ _ _ ku] at h
    exact h.symm
  have dv := (Nat.modEq_iff_dvd' low).mp mod
  intro prime
  have upper : d<2^k-c := by omega
  rcases (Nat.dvd_prime prime).mp dv with same|same <;> omega

private def checkedFactor (u : ℕ) : ℕ × ℕ → Bool
  | (0,d) => decide (1<d ∧ d<u+1 ∧ d∣u+1)
  | (1,d) => checkedPower (u+2) 3 d
  | (_,d) => checkedPower (u+1) 1 d

private theorem checked_factor_impossible {u : ℕ} {row : ℕ × ℕ}
    (pr : (u+1).Prime ∧ (2^(u+1)-1).Prime ∧ (2^(u+2)-3).Prime)
    (cert : checkedFactor u row=true) : False := by
  obtain ⟨tag,d⟩ := row
  cases tag with
  | zero =>
    obtain ⟨dl,du,dv⟩ := of_decide_eq_true cert
    have hit := (Nat.dvd_prime pr.1).mp dv
    omega
  | succ k =>
    cases k with
    | zero => exact checked_power_not_prime (by decide) cert pr.2.2
    | succ k => exact checked_power_not_prime (by decide) cert pr.2.1

private def ruledOut (e p : ℕ) : Bool :=
  let u := 2^e*p
  decide (u%3=2 ∨ u%5=4 ∨ u%10=6) ||
    (factorData e).any (fun row => row.1 == p && checkedFactor u row.2)

private theorem ruled_out_impossible {n e v p : ℕ} (hn : RegisteredNumber n)
    (high : 3≤e) (ov : Odd v) (form : padicValNat 2 n=2^e*v)
    (pp : p.Prime) (square : p^2∣v) (h : ruledOut e p=true) : False := by
  have op := ov.of_dvd_nat ((dvd_pow_self p (by decide : 2≠0)).trans square)
  dsimp only [ruledOut] at h
  simp only [Bool.or_eq_true] at h
  rcases h with bad|hit
  · exact obstruction_at_layer hn high ov form pp op (i:=1) (by decide)
      (by simpa only [pow_one] using of_decide_eq_true bad) square
  · obtain ⟨row,_,cert⟩ := List.any_eq_true.mp hit
    simp only [Bool.and_eq_true] at cert
    exact checked_factor_impossible (mixed_square_required_primes hn high ov form pp square) cert.2

/-- The small-prime mixed squares under the existing height bound leave three
specific height-prime pairs after checked factor and residue exclusions. -/
theorem mixed_square_small_prime_shortlist {n e v p : ℕ} (hn : RegisteredNumber n)
    (high : 3≤e) (bound : e≤66) (ov : Odd v) (form : padicValNat 2 n=2^e*v)
    (pp : p.Prime) (small : p≤113) (square : p^2∣v) :
    (e,p) ∈ ({(35,59),(44,73),(57,29)} : Finset (ℕ × ℕ)) := by
  let keep : Finset (ℕ × ℕ) := {(35,59),(44,73),(57,29)}
  have op := ov.of_dvd_nat ((dvd_pow_self p (by decide : 2≠0)).trans square)
  have p2 : p≠2 := by intro h; rw [h] at op; exact (by decide : ¬Odd (2:ℕ)) op
  have p3 : p≠3 := by
    intro h
    subst p
    exact registered_nine_excluded hn (form.symm ▸ square.trans (dvd_mul_left v (2^e)))
  have part := dyadic_height_shortlist hn ov form (by omega) bound
  have finite : (e,p)∈keep ∨ ruledOut e p=true := by
    simp only [mem_insert,mem_singleton] at part
    rcases part with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · omega
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (20,q.val)∈keep ∨ ruledOut 20 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (24,q.val)∈keep ∨ ruledOut 24 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (33,q.val)∈keep ∨ ruledOut 33 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (34,q.val)∈keep ∨ ruledOut 34 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (35,q.val)∈keep ∨ ruledOut 35 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (41,q.val)∈keep ∨ ruledOut 41 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (44,q.val)∈keep ∨ ruledOut 44 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (45,q.val)∈keep ∨ ruledOut 45 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (46,q.val)∈keep ∨ ruledOut 46 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (47,q.val)∈keep ∨ ruledOut 47 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (49,q.val)∈keep ∨ ruledOut 49 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (50,q.val)∈keep ∨ ruledOut 50 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (51,q.val)∈keep ∨ ruledOut 51 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (53,q.val)∈keep ∨ ruledOut 53 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (54,q.val)∈keep ∨ ruledOut 54 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (56,q.val)∈keep ∨ ruledOut 56 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (57,q.val)∈keep ∨ ruledOut 57 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (59,q.val)∈keep ∨ ruledOut 59 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
    · subst e
      exact (show ∀ q : Fin 114, q.val.Prime → q.val≠2 → q.val≠3 →
        (60,q.val)∈keep ∨ ruledOut 60 q.val=true by
          dsimp only [keep]; decide +kernel) ⟨p,by omega⟩ pp p2 p3
  exact finite.resolve_right (ruled_out_impossible hn high ov form pp square)


theorem mixed_square_small_prime_shortlist_of_table
    (tableClosed : SevenWindow.searchClosed 57 4 ∅=true) {n e v p : ℕ}
    (hn : RegisteredNumber n) (high : 3≤e) (ov : Odd v)
    (form : padicValNat 2 n=2^e*v) (pp : p.Prime) (small : p≤113)
    (square : p^2∣v) :
    (e,p) ∈ ({(35,59),(44,73),(57,29)} : Finset (ℕ × ℕ)) := by
  have vmin : 2≤v := pp.two_le.trans ((Nat.le_self_pow (by decide : 2≠0) p).trans
    (Nat.le_of_dvd ov.pos square))
  exact mixed_square_small_prime_shortlist hn high
    (mixed_even_height_of_table tableClosed hn ov vmin form) ov form pp small square

private theorem exclusions_from_prefix {n e v p j d : ℕ} (hn : RegisteredNumber n)
    (high : 3≤e) (ov : Odd v) (form : padicValNat 2 n=2^e*v)
    (pp : p.Prime) (square : p^2∣v) (jmax : j≤4)
    (D : Fin 5 → ℕ)
    (offsets : ∀ i : Fin 5, 1 < D i ∧ D i < 2^e*p+3+2*i.val ∧ D i ∣ 2^e*p+3+2*i.val)
    (bad : checkedPower (2^e*p+(j+1)) (2^(j+1)-1) d=true) : False := by
  let h := 2^e
  let u := h*p
  have big : 8≤h := Nat.pow_le_pow_right (by decide : 0<2) high
  have op := ov.of_dvd_nat ((dvd_pow_self p (by decide : 2≠0)).trans square)
  have pmin : 3≤p := by obtain ⟨b,hb⟩ := op; have := pp.two_le; omega
  have ularge : 8≤u := big.trans (Nat.le_mul_of_pos_right _ pp.pos)
  have large : 6≤u := by omega
  obtain ⟨b,hb⟩ := square
  have ob : Odd b := ov.of_dvd_nat (hb ▸ dvd_mul_left b (p^2))
  have top : 2^(u*p)+1 ∣ 2^(padicValNat 2 n)+1 := by
    apply seed_div ob
    rw [form,hb]
    change h*(p^2*b)=h*p*p*b
    ring
  obtain ⟨c,hc⟩ := seed_div (b:=u) op (show u*p=u*p from rfl)
  have both := (dvd_of_eq hc.symm).trans top
  have cd := (dvd_mul_left c _).trans both
  have base := (dvd_mul_right _ c).trans both
  obtain ⟨w,hw⟩ := seed_div (b:=h) op (show h*p=h*p from rfl)
  have wd := (dvd_mul_left w _).trans ((dvd_of_eq hw.symm).trans base)
  have paid := dyadic_layer_positive hn high pp.two_le hw.symm wd
  have full := (layer_costs hn (by omega : 5≤h) pp.pos hw.symm base).resolve_left paid.ne'
  change componentCost n (2^u+1)=14 at full
  have add := componentCost_mul hn both
  have cap := componentCost_le hn both
  have free : componentCost n c=0 := by omega
  have gap (t : ℕ) (lo : u+1<t) (hi : t<u+13) (odd : Odd t) : ¬t.Prime := by
    have ueven : Even u := (even_two.pow_of_ne_zero (by omega : e≠0)).mul_right p
    obtain ⟨r,hr⟩ := ueven
    obtain ⟨s,hs⟩ := odd
    let i : Fin 5 := ⟨(t-u-3)/2,by omega⟩
    have eq : u+3+2*i.val=t := by dsimp [i]; omega
    obtain ⟨a,b,c⟩ := offsets i
    change D i < u+3+2*i.val at b
    change D i ∣ u+3+2*i.val at c
    rw [eq] at b c
    intro prime
    rcases (Nat.dvd_prime prime).mp c with h|h <;> omega
  have inside := pure_layer_five_vertices hn large pmin hc.symm cd free gap j jmax
  have primes := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1
  have vertex := primes _ (mem_filter.mp inside).1
  have eq : runVertex u j=2^(u+(j+1))-(2^(j+1)-1) := by
    unfold runVertex
    rw [pow_add _ u (j+1),mul_comm (2^u) (2^(j+1)),Nat.mul_sub,mul_one]
    have h : 2^(j+1)≤2^(j+1)*2^u := Nat.le_mul_of_pos_right _ (by positivity)
    have h' : 1≤2^(j+1) := Nat.one_le_two_pow
    omega
  rw [eq] at vertex
  have small : 2^(j+1)-1≤31 := by
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤5 by omega)
    norm_num at pow
    omega
  exact checked_power_not_prime small bad vertex

/-- The bounded higher even branch has no squared odd prime at most 113. -/
theorem mixed_square_no_small_prime {n e v p : ℕ} (hn : RegisteredNumber n)
    (high : 3≤e) (height : e≤66) (ov : Odd v) (form : padicValNat 2 n=2^e*v)
    (pp : p.Prime) (small : p≤113) (square : p^2∣v) : False := by
  have h := mixed_square_small_prime_shortlist hn high height ov form pp small square
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclusions_from_prefix hn high ov form pp square (j:=4) (d:=13) (by decide)
      ![5,3,73,7,3] (by decide +kernel) (by decide +kernel)
  · exact exclusions_from_prefix hn high ov form pp square (j:=2) (d:=3329) (by decide)
      ![83,3,5,7,3] (by decide +kernel) (by decide +kernel)
  · exact exclusions_from_prefix hn high ov form pp square (j:=2) (d:=163) (by decide)
      ![128452043,3,5,139,3] (by decide +kernel) (by decide +kernel)

theorem mixed_square_no_small_prime_of_table
    (tableClosed : SevenWindow.searchClosed 57 4 ∅=true) {n e v p : ℕ}
    (hn : RegisteredNumber n) (high : 3≤e) (ov : Odd v)
    (form : padicValNat 2 n=2^e*v) (pp : p.Prime) (small : p≤113)
    (square : p^2∣v) : False := by
  have vmin : 2≤v := pp.two_le.trans ((Nat.le_self_pow (by decide : 2≠0) p).trans
    (Nat.le_of_dvd ov.pos square))
  exact mixed_square_no_small_prime hn high
    (mixed_even_height_of_table tableClosed hn ov vmin form) ov form pp small square

end Erdos1052SeedBudget
