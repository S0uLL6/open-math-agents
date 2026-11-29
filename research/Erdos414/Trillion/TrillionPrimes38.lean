module
public import TrillionPrimes37
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr40696547 : Nat.Prime 40696547 :=
  certified_prime (a:=2) (f:=[(2,1),(11,1),(1849843,1)]) (.cons pr2 (.cons pr11 (.cons pr1849843 .nil))) (by decide +kernel)
theorem pr41391653 : Nat.Prime 41391653 :=
  certified_prime (a:=2) (f:=[(2,2),(19,1),(544627,1)]) (.cons pr2 (.cons pr19 (.cons pr544627 .nil))) (by decide +kernel)
theorem pr42079049 : Nat.Prime 42079049 :=
  certified_prime (a:=3) (f:=[(2,3),(11,1),(478171,1)]) (.cons pr2 (.cons pr11 (.cons pr478171 .nil))) (by decide +kernel)
theorem pr45046817 : Nat.Prime 45046817 :=
  certified_prime (a:=3) (f:=[(2,5),(89,1),(15817,1)]) (.cons pr2 (.cons pr89 (.cons pr15817 .nil))) (by decide +kernel)
theorem pr45771983 : Nat.Prime 45771983 :=
  certified_prime (a:=5) (f:=[(2,1),(22885991,1)]) (.cons pr2 (.cons pr22885991 .nil)) (by decide +kernel)
theorem pr48312907 : Nat.Prime 48312907 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(2503,1),(3217,1)]) (.cons pr2 (.cons pr3 (.cons pr2503 (.cons pr3217 .nil)))) (by decide +kernel)
theorem pr48907847 : Nat.Prime 48907847 :=
  certified_prime (a:=5) (f:=[(2,1),(13,1),(1881071,1)]) (.cons pr2 (.cons pr13 (.cons pr1881071 .nil))) (by decide +kernel)
theorem pr50900177 : Nat.Prime 50900177 :=
  certified_prime (a:=3) (f:=[(2,4),(17,1),(187133,1)]) (.cons pr2 (.cons pr17 (.cons pr187133 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
