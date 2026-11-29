module
public import TrillionPrimes39
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr67551983 : Nat.Prime 67551983 :=
  certified_prime (a:=5) (f:=[(2,1),(17,1),(1986823,1)]) (.cons pr2 (.cons pr17 (.cons pr1986823 .nil))) (by decide +kernel)
theorem pr67716521 : Nat.Prime 67716521 :=
  certified_prime (a:=3) (f:=[(2,3),(5,1),(131,1),(12923,1)]) (.cons pr2 (.cons pr5 (.cons pr131 (.cons pr12923 .nil)))) (by decide +kernel)
theorem pr81171953 : Nat.Prime 81171953 :=
  certified_prime (a:=3) (f:=[(2,4),(19,1),(137,1),(1949,1)]) (.cons pr2 (.cons pr19 (.cons pr137 (.cons pr1949 .nil)))) (by decide +kernel)
theorem pr82783307 : Nat.Prime 82783307 :=
  certified_prime (a:=2) (f:=[(2,1),(41391653,1)]) (.cons pr2 (.cons pr41391653 .nil)) (by decide +kernel)
theorem pr86474009 : Nat.Prime 86474009 :=
  certified_prime (a:=3) (f:=[(2,3),(367,1),(29453,1)]) (.cons pr2 (.cons pr367 (.cons pr29453 .nil))) (by decide +kernel)
theorem pr88649263 : Nat.Prime 88649263 :=
  certified_prime (a:=3) (f:=[(2,1),(3,3),(13,1),(37,1),(3413,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr37 (.cons pr3413 .nil))))) (by decide +kernel)
theorem pr91127213 : Nat.Prime 91127213 :=
  certified_prime (a:=2) (f:=[(2,2),(11,1),(2071073,1)]) (.cons pr2 (.cons pr11 (.cons pr2071073 .nil))) (by decide +kernel)
theorem pr91652947 : Nat.Prime 91652947 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(7,1),(11,1),(283,1),(701,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr11 (.cons pr283 (.cons pr701 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
