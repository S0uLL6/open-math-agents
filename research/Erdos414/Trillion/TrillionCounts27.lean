module
public import TrillionCounts26
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180376 : (Nat.divisors 1000850180376).card = 16 :=
  certified_count (f:=[(2,3),(3,1),(41702090849,1)]) (.cons pr2 (.cons pr3 (.cons pr41702090849 .nil))) (by decide +kernel)
theorem count1000850180377 : (Nat.divisors 1000850180377).card = 4 :=
  certified_count (f:=[(19,1),(52676325283,1)]) (.cons pr19 (.cons pr52676325283 .nil)) (by decide +kernel)
theorem count1000850180378 : (Nat.divisors 1000850180378).card = 4 :=
  certified_count (f:=[(2,1),(500425090189,1)]) (.cons pr2 (.cons pr500425090189 .nil)) (by decide +kernel)
theorem count1000850180379 : (Nat.divisors 1000850180379).card = 16 :=
  certified_count (f:=[(3,1),(7,1),(523,1),(91127213,1)]) (.cons pr3 (.cons pr7 (.cons pr523 (.cons pr91127213 .nil)))) (by decide +kernel)
theorem count1000850180380 : (Nat.divisors 1000850180380).card = 24 :=
  certified_count (f:=[(2,2),(5,1),(739,1),(67716521,1)]) (.cons pr2 (.cons pr5 (.cons pr739 (.cons pr67716521 .nil)))) (by decide +kernel)
theorem count1000850180381 : (Nat.divisors 1000850180381).card = 8 :=
  certified_count (f:=[(1699,1),(2689,1),(219071,1)]) (.cons pr1699 (.cons pr2689 (.cons pr219071 .nil))) (by decide +kernel)
theorem count1000850180382 : (Nat.divisors 1000850180382).card = 96 :=
  certified_count (f:=[(2,1),(3,2),(13,1),(23,1),(1031,1),(180371,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr23 (.cons pr1031 (.cons pr180371 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
