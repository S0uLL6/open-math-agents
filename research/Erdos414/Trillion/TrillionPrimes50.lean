module
public import TrillionPrimes49
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr1558956667 : Nat.Prime 1558956667 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(259826111,1)]) (.cons pr2 (.cons pr3 (.cons pr259826111 .nil))) (by decide +kernel)
theorem pr1563828407 : Nat.Prime 1563828407 :=
  certified_prime (a:=7) (f:=[(2,1),(7,1),(111702029,1)]) (.cons pr2 (.cons pr7 (.cons pr111702029 .nil))) (by decide +kernel)
theorem pr1762060177 : Nat.Prime 1762060177 :=
  certified_prime (a:=5) (f:=[(2,4),(3,3),(23,1),(37,1),(4793,1)]) (.cons pr2 (.cons pr3 (.cons pr23 (.cons pr37 (.cons pr4793 .nil))))) (by decide +kernel)
theorem pr1853426261 : Nat.Prime 1853426261 :=
  certified_prime (a:=3) (f:=[(2,2),(5,1),(7,1),(397,1),(33347,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr397 (.cons pr33347 .nil))))) (by decide +kernel)
theorem pr1902756997 : Nat.Prime 1902756997 :=
  certified_prime (a:=2) (f:=[(2,2),(3,2),(7,1),(317,1),(23819,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr317 (.cons pr23819 .nil))))) (by decide +kernel)
theorem pr1932143207 : Nat.Prime 1932143207 :=
  certified_prime (a:=5) (f:=[(2,1),(7,2),(3739,1),(5273,1)]) (.cons pr2 (.cons pr7 (.cons pr3739 (.cons pr5273 .nil)))) (by decide +kernel)
theorem pr1939632133 : Nat.Prime 1939632133 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(43,1),(139,1),(27043,1)]) (.cons pr2 (.cons pr3 (.cons pr43 (.cons pr139 (.cons pr27043 .nil))))) (by decide +kernel)
theorem pr2085104543 : Nat.Prime 2085104543 :=
  certified_prime (a:=5) (f:=[(2,1),(127,1),(269,1),(30517,1)]) (.cons pr2 (.cons pr127 (.cons pr269 (.cons pr30517 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
