module
public import TrillionCounts46
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180736 : (Nat.divisors 1000850180736).card = 128 :=
  certified_count (f:=[(2,7),(3,1),(7,1),(10193,1),(36529,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr10193 (.cons pr36529 .nil))))) (by decide +kernel)
theorem count1000850180738 : (Nat.divisors 1000850180738).card = 64 :=
  certified_count (f:=[(2,1),(19,1),(41,1),(103,1),(389,1),(16033,1)]) (.cons pr2 (.cons pr19 (.cons pr41 (.cons pr103 (.cons pr389 (.cons pr16033 .nil)))))) (by decide +kernel)
theorem count1000850180748 : (Nat.divisors 1000850180748).card = 48 :=
  certified_count (f:=[(2,2),(3,1),(11,1),(17,1),(446011667,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr17 (.cons pr446011667 .nil))))) (by decide +kernel)
theorem count1000850180750 : (Nat.divisors 1000850180750).card = 128 :=
  certified_count (f:=[(2,1),(5,3),(7,1),(23,1),(109,1),(228127,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr23 (.cons pr109 (.cons pr228127 .nil)))))) (by decide +kernel)
theorem count1000850180796 : (Nat.divisors 1000850180796).card = 144 :=
  certified_count (f:=[(2,2),(3,2),(23,1),(131,1),(277,1),(33311,1)]) (.cons pr2 (.cons pr3 (.cons pr23 (.cons pr131 (.cons pr277 (.cons pr33311 .nil)))))) (by decide +kernel)
theorem count1000850180802 : (Nat.divisors 1000850180802).card = 16 :=
  certified_count (f:=[(2,1),(3,1),(353,1),(472544939,1)]) (.cons pr2 (.cons pr3 (.cons pr353 (.cons pr472544939 .nil)))) (by decide +kernel)
theorem count1000850180818 : (Nat.divisors 1000850180818).card = 8 :=
  certified_count (f:=[(2,1),(15091,1),(33160499,1)]) (.cons pr2 (.cons pr15091 (.cons pr33160499 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
