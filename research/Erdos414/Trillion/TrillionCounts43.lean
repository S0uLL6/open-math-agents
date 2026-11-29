module
public import TrillionCounts42
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180539 : (Nat.divisors 1000850180539).card = 16 :=
  certified_count (f:=[(11,1),(29,1),(1571,1),(1997111,1)]) (.cons pr11 (.cons pr29 (.cons pr1571 (.cons pr1997111 .nil)))) (by decide +kernel)
theorem count1000850180541 : (Nat.divisors 1000850180541).card = 32 :=
  certified_count (f:=[(3,1),(127,1),(151,1),(521,1),(33391,1)]) (.cons pr3 (.cons pr127 (.cons pr151 (.cons pr521 (.cons pr33391 .nil))))) (by decide +kernel)
theorem count1000850180552 : (Nat.divisors 1000850180552).card = 8 :=
  certified_count (f:=[(2,3),(125106272569,1)]) (.cons pr2 (.cons pr125106272569 .nil)) (by decide +kernel)
theorem count1000850180555 : (Nat.divisors 1000850180555).card = 4 :=
  certified_count (f:=[(5,1),(200170036111,1)]) (.cons pr5 (.cons pr200170036111 .nil)) (by decide +kernel)
theorem count1000850180559 : (Nat.divisors 1000850180559).card = 16 :=
  certified_count (f:=[(3,1),(3643,1),(5441,1),(16831,1)]) (.cons pr3 (.cons pr3643 (.cons pr5441 (.cons pr16831 .nil)))) (by decide +kernel)
theorem count1000850180560 : (Nat.divisors 1000850180560).card = 40 :=
  certified_count (f:=[(2,4),(5,1),(37,1),(338125061,1)]) (.cons pr2 (.cons pr5 (.cons pr37 (.cons pr338125061 .nil)))) (by decide +kernel)
theorem count1000850180573 : (Nat.divisors 1000850180573).card = 2 :=
  certified_count (f:=[(1000850180573,1)]) (.cons pr1000850180573 .nil) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
