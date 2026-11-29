module
public import TrillionPrimes46
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr607312003 : Nat.Prime 607312003 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(11,1),(173,1),(53189,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr173 (.cons pr53189 .nil))))) (by decide +kernel)
theorem pr631849861 : Nat.Prime 631849861 :=
  certified_prime (a:=2) (f:=[(2,2),(3,2),(5,1),(3510277,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr3510277 .nil)))) (by decide +kernel)
theorem pr709822823 : Nat.Prime 709822823 :=
  certified_prime (a:=5) (f:=[(2,1),(354911411,1)]) (.cons pr2 (.cons pr354911411 .nil)) (by decide +kernel)
theorem pr825783977 : Nat.Prime 825783977 :=
  certified_prime (a:=3) (f:=[(2,3),(17,2),(251,1),(1423,1)]) (.cons pr2 (.cons pr17 (.cons pr251 (.cons pr1423 .nil)))) (by decide +kernel)
theorem pr848178119 : Nat.Prime 848178119 :=
  certified_prime (a:=23) (f:=[(2,1),(709,1),(598151,1)]) (.cons pr2 (.cons pr709 (.cons pr598151 .nil))) (by decide +kernel)
theorem pr857626547 : Nat.Prime 857626547 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(151,1),(405689,1)]) (.cons pr2 (.cons pr7 (.cons pr151 (.cons pr405689 .nil)))) (by decide +kernel)
theorem pr874104961 : Nat.Prime 874104961 :=
  certified_prime (a:=13) (f:=[(2,7),(3,1),(5,1),(455263,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr455263 .nil)))) (by decide +kernel)
theorem pr886492631 : Nat.Prime 886492631 :=
  certified_prime (a:=13) (f:=[(2,1),(5,1),(88649263,1)]) (.cons pr2 (.cons pr5 (.cons pr88649263 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
