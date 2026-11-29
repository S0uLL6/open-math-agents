module
public import TrillionCounts43
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180574 : (Nat.divisors 1000850180574).card = 64 :=
  certified_count (f:=[(2,1),(3,1),(41,1),(229,1),(1637,1),(10853,1)]) (.cons pr2 (.cons pr3 (.cons pr41 (.cons pr229 (.cons pr1637 (.cons pr10853 .nil)))))) (by decide +kernel)
theorem count1000850180575 : (Nat.divisors 1000850180575).card = 24 :=
  certified_count (f:=[(5,2),(7,1),(6329,1),(903641,1)]) (.cons pr5 (.cons pr7 (.cons pr6329 (.cons pr903641 .nil)))) (by decide +kernel)
theorem count1000850180599 : (Nat.divisors 1000850180599).card = 4 :=
  certified_count (f:=[(67,1),(14938062397,1)]) (.cons pr67 (.cons pr14938062397 .nil)) (by decide +kernel)
theorem count1000850180600 : (Nat.divisors 1000850180600).card = 48 :=
  certified_count (f:=[(2,3),(5,2),(50021,1),(100043,1)]) (.cons pr2 (.cons pr5 (.cons pr50021 (.cons pr100043 .nil)))) (by decide +kernel)
theorem count1000850180602 : (Nat.divisors 1000850180602).card = 8 :=
  certified_count (f:=[(2,1),(1657,1),(302006693,1)]) (.cons pr2 (.cons pr1657 (.cons pr302006693 .nil))) (by decide +kernel)
theorem count1000850180603 : (Nat.divisors 1000850180603).card = 16 :=
  certified_count (f:=[(7,1),(13,1),(97,1),(113385089,1)]) (.cons pr7 (.cons pr13 (.cons pr97 (.cons pr113385089 .nil)))) (by decide +kernel)
theorem count1000850180610 : (Nat.divisors 1000850180610).card = 192 :=
  certified_count (f:=[(2,1),(3,1),(5,1),(7,2),(61,1),(659,1),(16937,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr61 (.cons pr659 (.cons pr16937 .nil))))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
