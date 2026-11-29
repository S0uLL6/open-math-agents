module
public import TrillionCounts53
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850181240 : (Nat.divisors 1000850181240).card = 128 :=
  certified_count (f:=[(2,3),(3,1),(5,1),(7,1),(13,1),(91652947,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr13 (.cons pr91652947 .nil)))))) (by decide +kernel)
theorem count1000850181242 : (Nat.divisors 1000850181242).card = 8 :=
  certified_count (f:=[(2,1),(2761987,1),(181183,1)]) (.cons pr2 (.cons pr2761987 (.cons pr181183 .nil))) (by decide +kernel)
theorem count1000850181250 : (Nat.divisors 1000850181250).card = 72 :=
  certified_count (f:=[(2,1),(5,5),(113,2),(12541,1)]) (.cons pr2 (.cons pr5 (.cons pr113 (.cons pr12541 .nil)))) (by decide +kernel)
theorem count1000850181272 : (Nat.divisors 1000850181272).card = 16 :=
  certified_count (f:=[(2,3),(829,1),(150912271,1)]) (.cons pr2 (.cons pr829 (.cons pr150912271 .nil))) (by decide +kernel)
theorem count1000850181288 : (Nat.divisors 1000850181288).card = 64 :=
  certified_count (f:=[(2,3),(3,1),(73,1),(461,1),(1239179,1)]) (.cons pr2 (.cons pr3 (.cons pr73 (.cons pr461 (.cons pr1239179 .nil))))) (by decide +kernel)
theorem count1000850181322 : (Nat.divisors 1000850181322).card = 32 :=
  certified_count (f:=[(2,1),(29,1),(409,1),(601,1),(70201,1)]) (.cons pr2 (.cons pr29 (.cons pr409 (.cons pr601 (.cons pr70201 .nil))))) (by decide +kernel)
theorem count1000850181352 : (Nat.divisors 1000850181352).card = 16 :=
  certified_count (f:=[(2,3),(7,1),(17872324667,1)]) (.cons pr2 (.cons pr7 (.cons pr17872324667 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
