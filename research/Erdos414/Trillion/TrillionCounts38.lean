module
public import TrillionCounts37
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180458 : (Nat.divisors 1000850180458).card = 16 :=
  certified_count (f:=[(2,1),(1217,1),(3889,1),(105733,1)]) (.cons pr2 (.cons pr1217 (.cons pr3889 (.cons pr105733 .nil)))) (by decide +kernel)
theorem count1000850180460 : (Nat.divisors 1000850180460).card = 48 :=
  certified_count (f:=[(2,2),(3,1),(5,1),(13,1),(1283141257,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr13 (.cons pr1283141257 .nil))))) (by decide +kernel)
theorem count1000850180461 : (Nat.divisors 1000850180461).card = 2 :=
  certified_count (f:=[(1000850180461,1)]) (.cons pr1000850180461 .nil) (by decide +kernel)
theorem count1000850180462 : (Nat.divisors 1000850180462).card = 8 :=
  certified_count (f:=[(2,1),(11,1),(45493190021,1)]) (.cons pr2 (.cons pr11 (.cons pr45493190021 .nil))) (by decide +kernel)
theorem count1000850180463 : (Nat.divisors 1000850180463).card = 36 :=
  certified_count (f:=[(3,2),(7,2),(269441,1),(8423,1)]) (.cons pr3 (.cons pr7 (.cons pr269441 (.cons pr8423 .nil)))) (by decide +kernel)
theorem count1000850180465 : (Nat.divisors 1000850180465).card = 16 :=
  certified_count (f:=[(5,1),(67,1),(71,1),(42079049,1)]) (.cons pr5 (.cons pr67 (.cons pr71 (.cons pr42079049 .nil)))) (by decide +kernel)
theorem count1000850180466 : (Nat.divisors 1000850180466).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363411,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363411 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
