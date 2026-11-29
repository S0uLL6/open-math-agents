module
public import TrillionCounts02
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850179960 : (Nat.divisors 1000850179960).card = 128 :=
  certified_count (f:=[(2,3),(5,1),(47,1),(89,1),(389,1),(15377,1)]) (.cons pr2 (.cons pr5 (.cons pr47 (.cons pr89 (.cons pr389 (.cons pr15377 .nil)))))) (by decide +kernel)
theorem count1000850179968 : (Nat.divisors 1000850179968).card = 512 :=
  certified_count (f:=[(2,7),(3,3),(23,1),(37,1),(71,1),(4793,1)]) (.cons pr2 (.cons pr3 (.cons pr23 (.cons pr37 (.cons pr71 (.cons pr4793 .nil)))))) (by decide +kernel)
theorem count1000850179980 : (Nat.divisors 1000850179980).card = 192 :=
  certified_count (f:=[(2,2),(3,1),(5,1),(7,1),(53,1),(79,1),(569137,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr53 (.cons pr79 (.cons pr569137 .nil))))))) (by decide +kernel)
theorem count1000850179992 : (Nat.divisors 1000850179992).card = 32 :=
  certified_count (f:=[(2,3),(3,1),(13,1),(3207853141,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr3207853141 .nil)))) (by decide +kernel)
theorem count1000850180000 : (Nat.divisors 1000850180000).card = 960 :=
  certified_count (f:=[(2,5),(5,4),(11,1),(17,1),(41,1),(61,1),(107,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr17 (.cons pr41 (.cons pr61 (.cons pr107 .nil))))))) (by decide +kernel)
theorem count1000850180004 : (Nat.divisors 1000850180004).card = 36 :=
  certified_count (f:=[(2,2),(3,2),(193,1),(144048673,1)]) (.cons pr2 (.cons pr3 (.cons pr193 (.cons pr144048673 .nil)))) (by decide +kernel)
theorem count1000850180008 : (Nat.divisors 1000850180008).card = 32 :=
  certified_count (f:=[(2,3),(7,1),(719,1),(24857197,1)]) (.cons pr2 (.cons pr7 (.cons pr719 (.cons pr24857197 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
