module
public import TrillionCounts11
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180239 : (Nat.divisors 1000850180239).card = 32 :=
  certified_count (f:=[(7,1),(13,1),(151,1),(13441,1),(5419,1)]) (.cons pr7 (.cons pr13 (.cons pr151 (.cons pr13441 (.cons pr5419 .nil))))) (by decide +kernel)
theorem count1000850180240 : (Nat.divisors 1000850180240).card = 40 :=
  certified_count (f:=[(2,4),(5,1),(1277,1),(9796889,1)]) (.cons pr2 (.cons pr5 (.cons pr1277 (.cons pr9796889 .nil)))) (by decide +kernel)
theorem count1000850180242 : (Nat.divisors 1000850180242).card = 32 :=
  certified_count (f:=[(2,1),(11,1),(47,1),(277,1),(3494369,1)]) (.cons pr2 (.cons pr11 (.cons pr47 (.cons pr277 (.cons pr3494369 .nil))))) (by decide +kernel)
theorem count1000850180244 : (Nat.divisors 1000850180244).card = 96 :=
  certified_count (f:=[(2,2),(3,1),(19,1),(23,1),(61,1),(3128791,1)]) (.cons pr2 (.cons pr3 (.cons pr19 (.cons pr23 (.cons pr61 (.cons pr3128791 .nil)))))) (by decide +kernel)
theorem count1000850180246 : (Nat.divisors 1000850180246).card = 32 :=
  certified_count (f:=[(2,1),(7,1),(41,1),(257,1),(6784597,1)]) (.cons pr2 (.cons pr7 (.cons pr41 (.cons pr257 (.cons pr6784597 .nil))))) (by decide +kernel)
theorem count1000850180248 : (Nat.divisors 1000850180248).card = 16 :=
  certified_count (f:=[(2,3),(197233,1),(634307,1)]) (.cons pr2 (.cons pr197233 (.cons pr634307 .nil))) (by decide +kernel)
theorem count1000850180250 : (Nat.divisors 1000850180250).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(5,3),(1334466907,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr1334466907 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
