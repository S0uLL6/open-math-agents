module
public import TrillionCounts28
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180390 : (Nat.divisors 1000850180390).card = 128 :=
  certified_count (f:=[(2,1),(5,1),(31,1),(139,1),(151,1),(193,1),(797,1)]) (.cons pr2 (.cons pr5 (.cons pr31 (.cons pr139 (.cons pr151 (.cons pr193 (.cons pr797 .nil))))))) (by decide +kernel)
theorem count1000850180391 : (Nat.divisors 1000850180391).card = 12 :=
  certified_count (f:=[(3,2),(17,1),(6541504447,1)]) (.cons pr3 (.cons pr17 (.cons pr6541504447 .nil))) (by decide +kernel)
theorem count1000850180392 : (Nat.divisors 1000850180392).card = 8 :=
  certified_count (f:=[(2,3),(125106272549,1)]) (.cons pr2 (.cons pr125106272549 .nil)) (by decide +kernel)
theorem count1000850180393 : (Nat.divisors 1000850180393).card = 4 :=
  certified_count (f:=[(7,1),(142978597199,1)]) (.cons pr7 (.cons pr142978597199 .nil)) (by decide +kernel)
theorem count1000850180394 : (Nat.divisors 1000850180394).card = 64 :=
  certified_count (f:=[(2,1),(3,1),(29,1),(71,1),(1439,1),(56299,1)]) (.cons pr2 (.cons pr3 (.cons pr29 (.cons pr71 (.cons pr1439 (.cons pr56299 .nil)))))) (by decide +kernel)
theorem count1000850180395 : (Nat.divisors 1000850180395).card = 16 :=
  certified_count (f:=[(5,1),(13,1),(2389,1),(6445247,1)]) (.cons pr5 (.cons pr13 (.cons pr2389 (.cons pr6445247 .nil)))) (by decide +kernel)
theorem count1000850180396 : (Nat.divisors 1000850180396).card = 48 :=
  certified_count (f:=[(2,2),(11,1),(19,1),(347,1),(3450113,1)]) (.cons pr2 (.cons pr11 (.cons pr19 (.cons pr347 (.cons pr3450113 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
