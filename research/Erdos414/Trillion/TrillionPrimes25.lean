module
public import TrillionPrimes24
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr1582577 : Nat.Prime 1582577 :=
  certified_prime (a:=3) (f:=[(2,4),(98911,1)]) (.cons pr2 (.cons pr98911 .nil)) (by decide +kernel)
theorem pr1583749 : Nat.Prime 1583749 :=
  certified_prime (a:=10) (f:=[(2,2),(3,2),(29,1),(37,1),(41,1)]) (.cons pr2 (.cons pr3 (.cons pr29 (.cons pr37 (.cons pr41 .nil))))) (by decide +kernel)
theorem pr1649309 : Nat.Prime 1649309 :=
  certified_prime (a:=2) (f:=[(2,2),(43,2),(223,1)]) (.cons pr2 (.cons pr43 (.cons pr223 .nil))) (by decide +kernel)
theorem pr1671359 : Nat.Prime 1671359 :=
  certified_prime (a:=7) (f:=[(2,1),(13,1),(64283,1)]) (.cons pr2 (.cons pr13 (.cons pr64283 .nil))) (by decide +kernel)
theorem pr1699877 : Nat.Prime 1699877 :=
  certified_prime (a:=2) (f:=[(2,2),(43,1),(9883,1)]) (.cons pr2 (.cons pr43 (.cons pr9883 .nil))) (by decide +kernel)
theorem pr1726199 : Nat.Prime 1726199 :=
  certified_prime (a:=13) (f:=[(2,1),(37,1),(23327,1)]) (.cons pr2 (.cons pr37 (.cons pr23327 .nil))) (by decide +kernel)
theorem pr1824917 : Nat.Prime 1824917 :=
  certified_prime (a:=2) (f:=[(2,2),(17,1),(47,1),(571,1)]) (.cons pr2 (.cons pr17 (.cons pr47 (.cons pr571 .nil)))) (by decide +kernel)
theorem pr1830029 : Nat.Prime 1830029 :=
  certified_prime (a:=2) (f:=[(2,2),(457507,1)]) (.cons pr2 (.cons pr457507 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
