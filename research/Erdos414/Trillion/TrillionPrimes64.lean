module
public import TrillionPrimes63
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr1000850180467 : Nat.Prime 1000850180467 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(166808363411,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363411 .nil))) (by decide +kernel)
theorem pr1000850180573 : Nat.Prime 1000850180573 :=
  certified_prime (a:=2) (f:=[(2,2),(11,1),(113,1),(1999,1),(100699,1)]) (.cons pr2 (.cons pr11 (.cons pr113 (.cons pr1999 (.cons pr100699 .nil))))) (by decide +kernel)
theorem pr1000850180623 : Nat.Prime 1000850180623 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(1259,1),(132492743,1)]) (.cons pr2 (.cons pr3 (.cons pr1259 (.cons pr132492743 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
