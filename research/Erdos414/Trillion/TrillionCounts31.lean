module
public import TrillionCounts30
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180404 : (Nat.divisors 1000850180404).card = 24 :=
  certified_count (f:=[(2,2),(53,1),(1867,1),(2528651,1)]) (.cons pr2 (.cons pr53 (.cons pr1867 (.cons pr2528651 .nil)))) (by decide +kernel)
theorem count1000850180405 : (Nat.divisors 1000850180405).card = 16 :=
  certified_count (f:=[(5,1),(23,1),(89,1),(97787023,1)]) (.cons pr5 (.cons pr23 (.cons pr89 (.cons pr97787023 .nil)))) (by decide +kernel)
theorem count1000850180406 : (Nat.divisors 1000850180406).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363401,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363401 .nil))) (by decide +kernel)
theorem count1000850180407 : (Nat.divisors 1000850180407).card = 16 :=
  certified_count (f:=[(7,1),(11,1),(587,1),(22143193,1)]) (.cons pr7 (.cons pr11 (.cons pr587 (.cons pr22143193 .nil)))) (by decide +kernel)
theorem count1000850180408 : (Nat.divisors 1000850180408).card = 32 :=
  certified_count (f:=[(2,3),(13,1),(17,1),(566091731,1)]) (.cons pr2 (.cons pr13 (.cons pr17 (.cons pr566091731 .nil)))) (by decide +kernel)
theorem count1000850180409 : (Nat.divisors 1000850180409).card = 12 :=
  certified_count (f:=[(3,2),(97,1),(1146449233,1)]) (.cons pr3 (.cons pr97 (.cons pr1146449233 .nil))) (by decide +kernel)
theorem count1000850180410 : (Nat.divisors 1000850180410).card = 32 :=
  certified_count (f:=[(2,1),(5,1),(41,1),(179,1),(13637419,1)]) (.cons pr2 (.cons pr5 (.cons pr41 (.cons pr179 (.cons pr13637419 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
