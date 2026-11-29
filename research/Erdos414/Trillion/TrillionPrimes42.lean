module
public import TrillionPrimes41
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr118471849 : Nat.Prime 118471849 :=
  certified_prime (a:=7) (f:=[(2,3),(3,1),(11,1),(281,1),(1597,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr281 (.cons pr1597 .nil))))) (by decide +kernel)
theorem pr123378967 : Nat.Prime 123378967 :=
  certified_prime (a:=6) (f:=[(2,1),(3,2),(61,1),(313,1),(359,1)]) (.cons pr2 (.cons pr3 (.cons pr61 (.cons pr313 (.cons pr359 .nil))))) (by decide +kernel)
theorem pr128809547 : Nat.Prime 128809547 :=
  certified_prime (a:=2) (f:=[(2,1),(797,1),(80809,1)]) (.cons pr2 (.cons pr797 (.cons pr80809 .nil))) (by decide +kernel)
theorem pr132492743 : Nat.Prime 132492743 :=
  certified_prime (a:=5) (f:=[(2,1),(23,1),(173,1),(16649,1)]) (.cons pr2 (.cons pr23 (.cons pr173 (.cons pr16649 .nil)))) (by decide +kernel)
theorem pr138430177 : Nat.Prime 138430177 :=
  certified_prime (a:=5) (f:=[(2,5),(3,1),(1441981,1)]) (.cons pr2 (.cons pr3 (.cons pr1441981 .nil))) (by decide +kernel)
theorem pr140667629 : Nat.Prime 140667629 :=
  certified_prime (a:=2) (f:=[(2,2),(3907,1),(9001,1)]) (.cons pr2 (.cons pr3907 (.cons pr9001 .nil))) (by decide +kernel)
theorem pr144048673 : Nat.Prime 144048673 :=
  certified_prime (a:=10) (f:=[(2,5),(3,3),(166723,1)]) (.cons pr2 (.cons pr3 (.cons pr166723 .nil))) (by decide +kernel)
theorem pr144381157 : Nat.Prime 144381157 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(83,1),(144961,1)]) (.cons pr2 (.cons pr3 (.cons pr83 (.cons pr144961 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
