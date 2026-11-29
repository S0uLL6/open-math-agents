module
public import TrillionPrimes13
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr212131 : Nat.Prime 212131 :=
  certified_prime (a:=2) (f:=[(2,1),(3,2),(5,1),(2357,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr2357 .nil)))) (by decide +kernel)
theorem pr215161 : Nat.Prime 215161 :=
  certified_prime (a:=26) (f:=[(2,3),(3,1),(5,1),(11,1),(163,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr163 .nil))))) (by decide +kernel)
theorem pr216263 : Nat.Prime 216263 :=
  certified_prime (a:=5) (f:=[(2,1),(108131,1)]) (.cons pr2 (.cons pr108131 .nil)) (by decide +kernel)
theorem pr216577 : Nat.Prime 216577 :=
  certified_prime (a:=5) (f:=[(2,9),(3,2),(47,1)]) (.cons pr2 (.cons pr3 (.cons pr47 .nil))) (by decide +kernel)
theorem pr219071 : Nat.Prime 219071 :=
  certified_prime (a:=13) (f:=[(2,1),(5,1),(19,1),(1153,1)]) (.cons pr2 (.cons pr5 (.cons pr19 (.cons pr1153 .nil)))) (by decide +kernel)
theorem pr222839 : Nat.Prime 222839 :=
  certified_prime (a:=7) (f:=[(2,1),(7,1),(11,1),(1447,1)]) (.cons pr2 (.cons pr7 (.cons pr11 (.cons pr1447 .nil)))) (by decide +kernel)
theorem pr228127 : Nat.Prime 228127 :=
  certified_prime (a:=5) (f:=[(2,1),(3,1),(193,1),(197,1)]) (.cons pr2 (.cons pr3 (.cons pr193 (.cons pr197 .nil)))) (by decide +kernel)
theorem pr228737 : Nat.Prime 228737 :=
  certified_prime (a:=3) (f:=[(2,7),(1787,1)]) (.cons pr2 (.cons pr1787 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
