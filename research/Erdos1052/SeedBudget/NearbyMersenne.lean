import SeedBudget.PrefixTail
import SeedBudget.TableShapes

namespace Erdos1052SeedBudget

open Finset

private theorem seventh_vertex_factor {u : ℕ} (phase : u%8=4) :
    17∣runVertex u 6 := by
  have exp : u=8*(u/8)+4 := by omega
  have pow : (2:ZMod 17)^u=-1 := by
    rw [exp,pow_add,pow_mul,show (2:ZMod 17)^8=1 by decide,one_pow]
    decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  unfold runVertex
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [pow]
  decide

/-- In a free layer whose base exponent is four modulo eight, another
actual Mersenne leaf has exponent just two, four, or six above the first. -/
theorem pure_layer_nearby_mersenne {n u k w : ℕ} (hn : RegisteredNumber n)
    (umin : 9≤u) (kmin : 3≤k) (phase : u%8=4)
    (eqn : (2^u+1)*w=2^(u*k)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0) :
    ∃ t, (t=u+3 ∨ t=u+5 ∨ t=u+7) ∧ 2^t-1∈seedComponent n w := by
  by_contra! no
  have gap (t : ℕ) (lo : u+1<t) (hi : t<u+9) (odd : Odd t) :
      2^t-1∉seedComponent n w := by
    have decomp := Nat.mod_add_div u 8
    obtain ⟨j,hj⟩ := odd
    exact no t (by omega)
  have inside := pure_layer_seven_vertices hn umin kmin eqn div free gap 6 le_rfl
  have pp := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 _ (mem_filter.mp inside).1
  have hit := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) pp).mp (seventh_vertex_factor phase)
  have pow := Nat.pow_le_pow_right (by decide : 0<2) umin
  change 512≤2^u at pow
  unfold runVertex at hit
  norm_num at hit
  omega

/-- A prime exponent at least six cannot be a proper multiple of three or five. -/
private theorem no_small_divisor {t d : ℕ} (tp : t.Prime) (dp : d.Prime)
    (small : d<t) (hit : d∣t) : False :=
  small.ne ((Nat.prime_dvd_prime_iff_eq dp tp).mp hit)

/-- The unbounded height-two square branch would force a pair of
Mersenne-prime exponents with gap two or six in the same free cell. -/
theorem four_square_nearby_mersenne_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n p : ℕ} (hn : RegisteredNumber n) (pp : p.Prime) (op : Odd p)
    (large : 63260≤p) (form : padicValNat 2 n=4*p^2) :
    (2^(4*p+1)-1).Prime ∧
      ((p%30=7 ∧ (2^(4*p+3)-1).Prime) ∨ (p%30=13 ∧ (2^(4*p+7)-1).Prime)) := by
  have ov : Odd (p^2) := op.pow
  obtain ⟨w,eq,div,free⟩ := four_large_prime_layer_free closed hn ov form pp large
    (i:=1) (by decide) (by simp)
  rw [pow_one] at eq
  have min : 9≤4*p := by omega
  have pmin : 3≤p := by omega
  have phase : (4*p)%8=4 := by obtain ⟨k,hk⟩ := op; omega
  have first := (pure_layer_info hn (by omega : 3≤4*p) pp.two_le eq div free).2.1
  obtain ⟨t,whereT,tm⟩ := pure_layer_nearby_mersenne hn min pmin phase eq div free
  have pr := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1
  have tp := pr _ (mem_filter.mp tm).1
  have ep := (Nat.prime_of_pow_sub_one_prime (by omega : t≠1) tp).2
  have r := (four_large_cofactor_exponents closed (k:=2) hn ov form pp large rfl).2 le_rfl
  refine ⟨pr _ (mem_filter.mp first).1,?_⟩
  rcases r with r|r
  · refine .inl ⟨r,?_⟩
    rcases whereT with rfl|rfl|rfl
    · exact tp
    · exact (no_small_divisor ep (by decide : Nat.Prime 3) (by omega) (by omega)).elim
    · exact (no_small_divisor ep (by decide : Nat.Prime 5) (by omega) (by omega)).elim
  · refine .inr ⟨r,?_⟩
    rcases whereT with rfl|rfl|rfl
    · exact (no_small_divisor ep (by decide : Nat.Prime 5) (by omega) (by omega)).elim
    · exact (no_small_divisor ep (by decide : Nat.Prime 3) (by omega) (by omega)).elim
    · exact tp

/-- Within the square branch of the exact criterion, the nearby
Mersenne-pair condition may be imposed as an additional hypothesis. -/
theorem exact_H3_iff_nearby_mersenne_shapes_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ B : ℕ, ∀ n, RegisteredNumber n → 2≤(seedRoots n).card →
        ((padicValNat 2 n).Prime ∨ (∃ e : ℕ, padicValNat 2 n=2^e) ∨
          (∃ p : ℕ, p.Prime ∧ Odd p ∧ 63260≤p ∧
            (padicValNat 2 n=4*p ∨
              (padicValNat 2 n=4*p^2 ∧ (2^(4*p+1)-1).Prime ∧
                ((p%30=7 ∧ (2^(4*p+3)-1).Prime) ∨ (p%30=13 ∧ (2^(4*p+7)-1).Prime)))))) →
        padicValNat 2 n≤B := by
  constructor
  · intro solved
    obtain ⟨B,all⟩ := exact_H3_iff_two_seed_roots.mp solved
    exact ⟨B,fun n hn roots _ => all n hn roots⟩
  · rintro ⟨B,all⟩
    apply (exact_H3_iff_large_shapes_of_table closed).mpr
    refine ⟨B,fun n hn roots shape => all n hn roots ?_⟩
    rcases shape with prime|dyadic|⟨p,k,pp,op,large,kind,form⟩
    · exact .inl prime
    · exact .inr (.inl dyadic)
    right; right
    refine ⟨p,pp,op,large,?_⟩
    rcases kind with one|⟨two,_⟩
    · exact .inl (by simpa [one] using form)
    · subst k
      exact .inr ⟨form,four_square_nearby_mersenne_of_table closed hn pp op large form⟩

end Erdos1052SeedBudget
