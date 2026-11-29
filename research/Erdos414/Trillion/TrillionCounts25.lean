module
public import TrillionCounts24
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180362 : (Nat.divisors 1000850180362).card = 8 :=
  certified_count (f:=[(2,1),(18899,1),(26478919,1)]) (.cons pr2 (.cons pr18899 (.cons pr26478919 .nil))) (by decide +kernel)
theorem count1000850180363 : (Nat.divisors 1000850180363).card = 8 :=
  certified_count (f:=[(11,1),(3313,1),(27463441,1)]) (.cons pr11 (.cons pr3313 (.cons pr27463441 .nil))) (by decide +kernel)
theorem count1000850180364 : (Nat.divisors 1000850180364).card = 72 :=
  certified_count (f:=[(2,2),(3,2),(83,1),(7883,1),(42491,1)]) (.cons pr2 (.cons pr3 (.cons pr83 (.cons pr7883 (.cons pr42491 .nil))))) (by decide +kernel)
theorem count1000850180365 : (Nat.divisors 1000850180365).card = 32 :=
  certified_count (f:=[(5,1),(7,3),(29,1),(20123659,1)]) (.cons pr5 (.cons pr7 (.cons pr29 (.cons pr20123659 .nil)))) (by decide +kernel)
theorem count1000850180366 : (Nat.divisors 1000850180366).card = 32 :=
  certified_count (f:=[(2,1),(61,1),(461,1),(1459,1),(12197,1)]) (.cons pr2 (.cons pr61 (.cons pr461 (.cons pr1459 (.cons pr12197 .nil))))) (by decide +kernel)
theorem count1000850180367 : (Nat.divisors 1000850180367).card = 16 :=
  certified_count (f:=[(3,1),(331,1),(6577,1),(153247,1)]) (.cons pr3 (.cons pr331 (.cons pr6577 (.cons pr153247 .nil)))) (by decide +kernel)
theorem count1000850180368 : (Nat.divisors 1000850180368).card = 20 :=
  certified_count (f:=[(2,4),(22697,1),(2756009,1)]) (.cons pr2 (.cons pr22697 (.cons pr2756009 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
