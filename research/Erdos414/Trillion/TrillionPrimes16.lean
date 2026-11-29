module
public import TrillionPrimes15
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr269441 : Nat.Prime 269441 :=
  certified_prime (a:=3) (f:=[(2,7),(5,1),(421,1)]) (.cons pr2 (.cons pr5 (.cons pr421 .nil))) (by decide +kernel)
theorem pr279137 : Nat.Prime 279137 :=
  certified_prime (a:=3) (f:=[(2,5),(11,1),(13,1),(61,1)]) (.cons pr2 (.cons pr11 (.cons pr13 (.cons pr61 .nil)))) (by decide +kernel)
theorem pr282493 : Nat.Prime 282493 :=
  certified_prime (a:=2) (f:=[(2,2),(3,2),(7,1),(19,1),(59,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr19 (.cons pr59 .nil))))) (by decide +kernel)
theorem pr316067 : Nat.Prime 316067 :=
  certified_prime (a:=2) (f:=[(2,1),(23,1),(6871,1)]) (.cons pr2 (.cons pr23 (.cons pr6871 .nil))) (by decide +kernel)
theorem pr319441 : Nat.Prime 319441 :=
  certified_prime (a:=7) (f:=[(2,4),(3,1),(5,1),(11,3)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 .nil)))) (by decide +kernel)
theorem pr323789 : Nat.Prime 323789 :=
  certified_prime (a:=2) (f:=[(2,2),(61,1),(1327,1)]) (.cons pr2 (.cons pr61 (.cons pr1327 .nil))) (by decide +kernel)
theorem pr329267 : Nat.Prime 329267 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(29,1),(811,1)]) (.cons pr2 (.cons pr7 (.cons pr29 (.cons pr811 .nil)))) (by decide +kernel)
theorem pr333479 : Nat.Prime 333479 :=
  certified_prime (a:=11) (f:=[(2,1),(166739,1)]) (.cons pr2 (.cons pr166739 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
