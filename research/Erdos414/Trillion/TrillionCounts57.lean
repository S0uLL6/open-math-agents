module
public import TrillionCounts56
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850181458 : (Nat.divisors 1000850181458).card = 16 :=
  certified_count (f:=[(2,1),(281,1),(14177,1),(125617,1)]) (.cons pr2 (.cons pr281 (.cons pr14177 (.cons pr125617 .nil)))) (by decide +kernel)
theorem count1000850181474 : (Nat.divisors 1000850181474).card = 128 :=
  certified_count (f:=[(2,1),(3,1),(11,1),(13,1),(263,1),(1283,1),(3457,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr13 (.cons pr263 (.cons pr1283 (.cons pr3457 .nil))))))) (by decide +kernel)
theorem count1000850181486 : (Nat.divisors 1000850181486).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(23,1),(1597,1),(4541351,1)]) (.cons pr2 (.cons pr3 (.cons pr23 (.cons pr1597 (.cons pr4541351 .nil))))) (by decide +kernel)
theorem count1000850181518 : (Nat.divisors 1000850181518).card = 8 :=
  certified_count (f:=[(2,1),(11,1),(45493190069,1)]) (.cons pr2 (.cons pr11 (.cons pr45493190069 .nil))) (by decide +kernel)
theorem count1000850181526 : (Nat.divisors 1000850181526).card = 32 :=
  certified_count (f:=[(2,1),(13,1),(83,1),(359,1),(1291883,1)]) (.cons pr2 (.cons pr13 (.cons pr83 (.cons pr359 (.cons pr1291883 .nil))))) (by decide +kernel)
theorem count1000850181546 : (Nat.divisors 1000850181546).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363591,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363591 .nil))) (by decide +kernel)
theorem count1000850181554 : (Nat.divisors 1000850181554).card = 16 :=
  certified_count (f:=[(2,1),(29,1),(26647,1),(647579,1)]) (.cons pr2 (.cons pr29 (.cons pr26647 (.cons pr647579 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
