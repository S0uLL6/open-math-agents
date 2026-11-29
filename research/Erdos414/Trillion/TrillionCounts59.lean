module
public import TrillionCounts58
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850181694 : (Nat.divisors 1000850181694).card = 8 :=
  certified_count (f:=[(2,1),(11,1),(45493190077,1)]) (.cons pr2 (.cons pr11 (.cons pr45493190077 .nil))) (by decide +kernel)
theorem count1000850181698 : (Nat.divisors 1000850181698).card = 4 :=
  certified_count (f:=[(2,1),(500425090849,1)]) (.cons pr2 (.cons pr500425090849 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
