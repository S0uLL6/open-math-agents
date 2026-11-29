module
public import TrillionCounts55
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850181414 : (Nat.divisors 1000850181414).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363569,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363569 .nil))) (by decide +kernel)
theorem count1000850181422 : (Nat.divisors 1000850181422).card = 64 :=
  certified_count (f:=[(2,1),(7,1),(13,1),(19,1),(251,1),(1153109,1)]) (.cons pr2 (.cons pr7 (.cons pr13 (.cons pr19 (.cons pr251 (.cons pr1153109 .nil)))))) (by decide +kernel)
theorem count1000850181424 : (Nat.divisors 1000850181424).card = 10 :=
  certified_count (f:=[(2,4),(62553136339,1)]) (.cons pr2 (.cons pr62553136339 .nil)) (by decide +kernel)
theorem count1000850181426 : (Nat.divisors 1000850181426).card = 32 :=
  certified_count (f:=[(2,1),(3,3),(2851,1),(6500969,1)]) (.cons pr2 (.cons pr3 (.cons pr2851 (.cons pr6500969 .nil)))) (by decide +kernel)
theorem count1000850181434 : (Nat.divisors 1000850181434).card = 8 :=
  certified_count (f:=[(2,1),(73,1),(6855138229,1)]) (.cons pr2 (.cons pr73 (.cons pr6855138229 .nil))) (by decide +kernel)
theorem count1000850181442 : (Nat.divisors 1000850181442).card = 8 :=
  certified_count (f:=[(2,1),(8893,1),(56271797,1)]) (.cons pr2 (.cons pr8893 (.cons pr56271797 .nil))) (by decide +kernel)
theorem count1000850181450 : (Nat.divisors 1000850181450).card = 96 :=
  certified_count (f:=[(2,1),(3,1),(5,2),(7,1),(20731,1),(45979,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr20731 (.cons pr45979 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
