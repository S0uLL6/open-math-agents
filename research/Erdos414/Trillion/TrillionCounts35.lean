module
public import TrillionCounts34
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180432 : (Nat.divisors 1000850180432).card = 10 :=
  certified_count (f:=[(2,4),(62553136277,1)]) (.cons pr2 (.cons pr62553136277 .nil)) (by decide +kernel)
theorem count1000850180433 : (Nat.divisors 1000850180433).card = 8 :=
  certified_count (f:=[(3,1),(241,1),(1384301771,1)]) (.cons pr3 (.cons pr241 (.cons pr1384301771 .nil))) (by decide +kernel)
theorem count1000850180434 : (Nat.divisors 1000850180434).card = 32 :=
  certified_count (f:=[(2,1),(13,1),(19,1),(90001,1),(22511,1)]) (.cons pr2 (.cons pr13 (.cons pr19 (.cons pr90001 (.cons pr22511 .nil))))) (by decide +kernel)
theorem count1000850180435 : (Nat.divisors 1000850180435).card = 8 :=
  certified_count (f:=[(5,1),(7,1),(28595719441,1)]) (.cons pr5 (.cons pr7 (.cons pr28595719441 .nil))) (by decide +kernel)
theorem count1000850180436 : (Nat.divisors 1000850180436).card = 18 :=
  certified_count (f:=[(2,2),(3,2),(27801393901,1)]) (.cons pr2 (.cons pr3 (.cons pr27801393901 .nil))) (by decide +kernel)
theorem count1000850180437 : (Nat.divisors 1000850180437).card = 4 :=
  certified_count (f:=[(653,1),(1532695529,1)]) (.cons pr653 (.cons pr1532695529 .nil)) (by decide +kernel)
theorem count1000850180438 : (Nat.divisors 1000850180438).card = 4 :=
  certified_count (f:=[(2,1),(500425090219,1)]) (.cons pr2 (.cons pr500425090219 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
