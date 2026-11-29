module
public import TrillionPrimes53
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr13900696961 : Nat.Prime 13900696961 :=
  certified_prime (a:=3) (f:=[(2,7),(5,1),(457,1),(47527,1)]) (.cons pr2 (.cons pr5 (.cons pr457 (.cons pr47527 .nil)))) (by decide +kernel)
theorem pr14938062397 : Nat.Prime 14938062397 :=
  certified_prime (a:=6) (f:=[(2,2),(3,1),(103,1),(109,1),(110879,1)]) (.cons pr2 (.cons pr3 (.cons pr103 (.cons pr109 (.cons pr110879 .nil))))) (by decide +kernel)
theorem pr15886510799 : Nat.Prime 15886510799 :=
  certified_prime (a:=11) (f:=[(2,1),(937,1),(8477327,1)]) (.cons pr2 (.cons pr937 (.cons pr8477327 .nil))) (by decide +kernel)
theorem pr17872324667 : Nat.Prime 17872324667 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(151,1),(8454269,1)]) (.cons pr2 (.cons pr7 (.cons pr151 (.cons pr8454269 .nil)))) (by decide +kernel)
theorem pr19247118853 : Nat.Prime 19247118853 :=
  certified_prime (a:=11) (f:=[(2,2),(3,1),(13,1),(123378967,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr123378967 .nil)))) (by decide +kernel)
theorem pr20017003603 : Nat.Prime 20017003603 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(3336167267,1)]) (.cons pr2 (.cons pr3 (.cons pr3336167267 .nil))) (by decide +kernel)
theorem pr20017003609 : Nat.Prime 20017003609 :=
  certified_prime (a:=19) (f:=[(2,3),(3,3),(7,1),(397,1),(33347,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr397 (.cons pr33347 .nil))))) (by decide +kernel)
theorem pr20017003619 : Nat.Prime 20017003619 :=
  certified_prime (a:=2) (f:=[(2,1),(47,1),(212946847,1)]) (.cons pr2 (.cons pr47 (.cons pr212946847 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
