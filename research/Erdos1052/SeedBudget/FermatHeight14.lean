import SeedBudget.Fermat14Arithmetic
import SeedBudget.SmallFactor

namespace Erdos1052SeedBudget
namespace FermatHeight14
open Finset

private theorem exclude_chain {n u v : ℕ} (hn : RegisteredNumber n) (ov : Odd v)
    (form : padicValNat 2 n = u*v)
    (cert : ∃ q r s : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 2^u+1 ∧
      r.Prime ∧ 3 < r ∧ r ∣ q+1 ∧ s.Prime ∧ 3 < s ∧ s ∣ r+1 ∧ 5 ∣ s+1) : False := by
  obtain ⟨q,r,s,qp,ql,qd,rp,rl,rd,sp,sl,sd,fd⟩ := cert
  have hit := qd.trans (seed_div ov form)
  have qm := (seed_root_position hn (q:=q) (mem_erase.mpr ⟨by omega,
    Nat.mem_primeFactors.mpr ⟨qp,hit,by positivity⟩⟩)).1
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  have rm := edge r rp (by omega) (by omega) q qm rd
  have sm := edge s sp (by omega) (by omega) r rm sd
  exact abs 5 (edge 5 (by decide) (by decide) (by decide) s sm fd) (by decide)

/-- A divisor of the fourteenth Fermat number forces 5 into the residual support. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (ov : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({14}:Finset ℕ) := by
  intro member
  have he : e = 14 := mem_singleton.mp member
  exact exclude_chain hn ov (he ▸ form) Fermat14Arithmetic.obstruction_certificate

end FermatHeight14
end Erdos1052SeedBudget
