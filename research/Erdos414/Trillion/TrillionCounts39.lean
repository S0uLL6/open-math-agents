module
public import TrillionCounts38
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180467 : (Nat.divisors 1000850180467).card = 2 :=
  certified_count (f:=[(1000850180467,1)]) (.cons pr1000850180467 .nil) (by decide +kernel)
theorem count1000850180469 : (Nat.divisors 1000850180469).card = 8 :=
  certified_count (f:=[(3,1),(1979,1),(168578437,1)]) (.cons pr3 (.cons pr1979 (.cons pr168578437 .nil))) (by decide +kernel)
theorem count1000850180470 : (Nat.divisors 1000850180470).card = 32 :=
  certified_count (f:=[(2,1),(5,1),(7,1),(8669,1),(1649309,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr8669 (.cons pr1649309 .nil))))) (by decide +kernel)
theorem count1000850180474 : (Nat.divisors 1000850180474).card = 16 :=
  certified_count (f:=[(2,1),(23,1),(811,1),(26828129,1)]) (.cons pr2 (.cons pr23 (.cons pr811 (.cons pr26828129 .nil)))) (by decide +kernel)
theorem count1000850180477 : (Nat.divisors 1000850180477).card = 16 :=
  certified_count (f:=[(7,1),(47,1),(9239,1),(329267,1)]) (.cons pr7 (.cons pr47 (.cons pr9239 (.cons pr329267 .nil)))) (by decide +kernel)
theorem count1000850180478 : (Nat.divisors 1000850180478).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363413,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363413 .nil))) (by decide +kernel)
theorem count1000850180480 : (Nat.divisors 1000850180480).card = 32 :=
  certified_count (f:=[(2,7),(5,1),(1563828407,1)]) (.cons pr2 (.cons pr5 (.cons pr1563828407 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
