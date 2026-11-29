module
public import TrillionPrimes11
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr166723 : Nat.Prime 166723 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(37,1),(751,1)]) (.cons pr2 (.cons pr3 (.cons pr37 (.cons pr751 .nil)))) (by decide +kernel)
theorem pr166739 : Nat.Prime 166739 :=
  certified_prime (a:=2) (f:=[(2,1),(11,2),(13,1),(53,1)]) (.cons pr2 (.cons pr11 (.cons pr13 (.cons pr53 .nil)))) (by decide +kernel)
theorem pr166741 : Nat.Prime 166741 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(5,1),(7,1),(397,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr397 .nil))))) (by decide +kernel)
theorem pr173933 : Nat.Prime 173933 :=
  certified_prime (a:=3) (f:=[(2,2),(11,1),(59,1),(67,1)]) (.cons pr2 (.cons pr11 (.cons pr59 (.cons pr67 .nil)))) (by decide +kernel)
theorem pr180371 : Nat.Prime 180371 :=
  certified_prime (a:=7) (f:=[(2,1),(5,1),(17,1),(1061,1)]) (.cons pr2 (.cons pr5 (.cons pr17 (.cons pr1061 .nil)))) (by decide +kernel)
theorem pr181183 : Nat.Prime 181183 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(30197,1)]) (.cons pr2 (.cons pr3 (.cons pr30197 .nil))) (by decide +kernel)
theorem pr187133 : Nat.Prime 187133 :=
  certified_prime (a:=3) (f:=[(2,2),(11,1),(4253,1)]) (.cons pr2 (.cons pr11 (.cons pr4253 .nil))) (by decide +kernel)
theorem pr188107 : Nat.Prime 188107 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(107,1),(293,1)]) (.cons pr2 (.cons pr3 (.cons pr107 (.cons pr293 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
