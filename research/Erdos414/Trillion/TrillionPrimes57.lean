module
public import TrillionPrimes56
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr45493190021 : Nat.Prime 45493190021 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(349,1),(6517649,1)]) (.cons pr2 (.cons pr5 (.cons pr349 (.cons pr6517649 .nil)))) (by decide +kernel)
theorem pr45493190033 : Nat.Prime 45493190033 :=
  certified_prime (a:=3) (f:=[(2,4),(23,1),(73,1),(433,1),(3911,1)]) (.cons pr2 (.cons pr23 (.cons pr73 (.cons pr433 (.cons pr3911 .nil))))) (by decide +kernel)
theorem pr45493190069 : Nat.Prime 45493190069 :=
  certified_prime (a:=2) (f:=[(2,2),(17,1),(29,1),(2663,1),(8663,1)]) (.cons pr2 (.cons pr17 (.cons pr29 (.cons pr2663 (.cons pr8663 .nil))))) (by decide +kernel)
theorem pr45493190077 : Nat.Prime 45493190077 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(71,2),(752053,1)]) (.cons pr2 (.cons pr3 (.cons pr71 (.cons pr752053 .nil)))) (by decide +kernel)
theorem pr50042509009 : Nat.Prime 50042509009 :=
  certified_prime (a:=19) (f:=[(2,4),(3,1),(127,1),(269,1),(30517,1)]) (.cons pr2 (.cons pr3 (.cons pr127 (.cons pr269 (.cons pr30517 .nil))))) (by decide +kernel)
theorem pr52676325283 : Nat.Prime 52676325283 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(7,1),(1254198221,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr1254198221 .nil)))) (by decide +kernel)
theorem pr55602787783 : Nat.Prime 55602787783 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(46829,1),(197893,1)]) (.cons pr2 (.cons pr3 (.cons pr46829 (.cons pr197893 .nil)))) (by decide +kernel)
theorem pr55602787853 : Nat.Prime 55602787853 :=
  certified_prime (a:=2) (f:=[(2,2),(67,1),(101,1),(2054189,1)]) (.cons pr2 (.cons pr67 (.cons pr101 (.cons pr2054189 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
