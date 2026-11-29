module
public import TrillionCounts19
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180327 : (Nat.divisors 1000850180327).card = 4 :=
  certified_count (f:=[(43,1),(23275585589,1)]) (.cons pr43 (.cons pr23275585589 .nil)) (by decide +kernel)
theorem count1000850180328 : (Nat.divisors 1000850180328).card = 96 :=
  certified_count (f:=[(2,3),(3,2),(31,1),(41,1),(10936819,1)]) (.cons pr2 (.cons pr3 (.cons pr31 (.cons pr41 (.cons pr10936819 .nil))))) (by decide +kernel)
theorem count1000850180329 : (Nat.divisors 1000850180329).card = 2 :=
  certified_count (f:=[(1000850180329,1)]) (.cons pr1000850180329 .nil) (by decide +kernel)
theorem count1000850180330 : (Nat.divisors 1000850180330).card = 128 :=
  certified_count (f:=[(2,1),(5,1),(7,1),(11,1),(13,1),(313,1),(319441,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr11 (.cons pr13 (.cons pr313 (.cons pr319441 .nil))))))) (by decide +kernel)
theorem count1000850180331 : (Nat.divisors 1000850180331).card = 16 :=
  certified_count (f:=[(3,1),(67,1),(4993,1),(997267,1)]) (.cons pr3 (.cons pr67 (.cons pr4993 (.cons pr997267 .nil)))) (by decide +kernel)
theorem count1000850180332 : (Nat.divisors 1000850180332).card = 12 :=
  certified_count (f:=[(2,2),(14321,1),(17471723,1)]) (.cons pr2 (.cons pr14321 (.cons pr17471723 .nil))) (by decide +kernel)
theorem count1000850180333 : (Nat.divisors 1000850180333).card = 2 :=
  certified_count (f:=[(1000850180333,1)]) (.cons pr1000850180333 .nil) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
