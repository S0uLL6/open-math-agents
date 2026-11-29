import SeedBudget.Fermat14Prime4

namespace Erdos1052SeedBudget
namespace Fermat14Arithmetic
open Finset
set_option maxRecDepth 16384

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^177)
    (rem : HalfForest.powResidue 2 q 177 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

private theorem seed14 : 116928085873074369829035993834596371340386703423373313 ∣ 2^(2^14)+1 :=
  root_dvd (q:=116928085873074369829035993834596371340386703423373313) (e:=14) (by decide) (by decide) (by decide +kernel)


theorem obstruction_certificate :
    ∃ q r s : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 2^(2^14)+1 ∧
      r.Prime ∧ 3 < r ∧ r ∣ q+1 ∧ s.Prime ∧ 3 < s ∧ s ∣ r+1 ∧ 5 ∣ s+1 := by
  exact ⟨116928085873074369829035993834596371340386703423373313, 77508526903108177, 38754263451554089,
    pr116928085873074369829035993834596371340386703423373313, by decide +kernel, seed14,
    pr77508526903108177, by decide +kernel, ⟨1508583513904783361952115309767216482,by decide +kernel⟩,
    pr38754263451554089, by decide +kernel, ⟨2,by decide +kernel⟩,
    ⟨7750852690310818,by decide +kernel⟩⟩

end Fermat14Arithmetic
end Erdos1052SeedBudget
