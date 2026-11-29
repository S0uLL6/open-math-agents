module
public import TrillionCounts21
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180341 : (Nat.divisors 1000850180341).card = 16 :=
  certified_count (f:=[(11,1),(157,1),(479,1),(1209877,1)]) (.cons pr11 (.cons pr157 (.cons pr479 (.cons pr1209877 .nil)))) (by decide +kernel)
theorem count1000850180342 : (Nat.divisors 1000850180342).card = 4 :=
  certified_count (f:=[(2,1),(500425090171,1)]) (.cons pr2 (.cons pr500425090171 .nil)) (by decide +kernel)
theorem count1000850180343 : (Nat.divisors 1000850180343).card = 16 :=
  certified_count (f:=[(3,1),(13,1),(1019,1),(25184323,1)]) (.cons pr3 (.cons pr13 (.cons pr1019 (.cons pr25184323 .nil)))) (by decide +kernel)
theorem count1000850180344 : (Nat.divisors 1000850180344).card = 32 :=
  certified_count (f:=[(2,3),(7,1),(1193,1),(14980993,1)]) (.cons pr2 (.cons pr7 (.cons pr1193 (.cons pr14980993 .nil)))) (by decide +kernel)
theorem count1000850180345 : (Nat.divisors 1000850180345).card = 8 :=
  certified_count (f:=[(5,1),(229,1),(874104961,1)]) (.cons pr5 (.cons pr229 (.cons pr874104961 .nil))) (by decide +kernel)
theorem count1000850180346 : (Nat.divisors 1000850180346).card = 96 :=
  certified_count (f:=[(2,1),(3,5),(113,1),(491,1),(37117,1)]) (.cons pr2 (.cons pr3 (.cons pr113 (.cons pr491 (.cons pr37117 .nil))))) (by decide +kernel)
theorem count1000850180347 : (Nat.divisors 1000850180347).card = 2 :=
  certified_count (f:=[(1000850180347,1)]) (.cons pr1000850180347 .nil) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
