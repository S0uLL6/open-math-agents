module
public import TrillionCounts50
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850181028 : (Nat.divisors 1000850181028).card = 24 :=
  certified_count (f:=[(2,2),(83,1),(89,1),(33872011,1)]) (.cons pr2 (.cons pr83 (.cons pr89 (.cons pr33872011 .nil)))) (by decide +kernel)
theorem count1000850181036 : (Nat.divisors 1000850181036).card = 12 :=
  certified_count (f:=[(2,2),(3,1),(83404181753,1)]) (.cons pr2 (.cons pr3 (.cons pr83404181753 .nil))) (by decide +kernel)
theorem count1000850181040 : (Nat.divisors 1000850181040).card = 40 :=
  certified_count (f:=[(2,4),(5,1),(53,1),(236049571,1)]) (.cons pr2 (.cons pr5 (.cons pr53 (.cons pr236049571 .nil)))) (by decide +kernel)
theorem count1000850181048 : (Nat.divisors 1000850181048).card = 64 :=
  certified_count (f:=[(2,3),(3,3),(37313,1),(124181,1)]) (.cons pr2 (.cons pr3 (.cons pr37313 (.cons pr124181 .nil)))) (by decide +kernel)
theorem count1000850181052 : (Nat.divisors 1000850181052).card = 6 :=
  certified_count (f:=[(2,2),(250212545263,1)]) (.cons pr2 (.cons pr250212545263 .nil)) (by decide +kernel)
theorem count1000850181058 : (Nat.divisors 1000850181058).card = 128 :=
  certified_count (f:=[(2,1),(7,1),(13,1),(43,1),(131,1),(641,1),(1523,1)]) (.cons pr2 (.cons pr7 (.cons pr13 (.cons pr43 (.cons pr131 (.cons pr641 (.cons pr1523 .nil))))))) (by decide +kernel)
theorem count1000850181080 : (Nat.divisors 1000850181080).card = 128 :=
  certified_count (f:=[(2,3),(5,1),(19,1),(163,1),(2309,1),(3499,1)]) (.cons pr2 (.cons pr5 (.cons pr19 (.cons pr163 (.cons pr2309 (.cons pr3499 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
