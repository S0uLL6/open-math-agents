module
public import TrillionCounts09
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180206 : (Nat.divisors 1000850180206).card = 16 :=
  certified_count (f:=[(2,1),(19,1),(457,1),(57632741,1)]) (.cons pr2 (.cons pr19 (.cons pr457 (.cons pr57632741 .nil)))) (by decide +kernel)
theorem count1000850180208 : (Nat.divisors 1000850180208).card = 20 :=
  certified_count (f:=[(2,4),(3,1),(20851045421,1)]) (.cons pr2 (.cons pr3 (.cons pr20851045421 .nil))) (by decide +kernel)
theorem count1000850180210 : (Nat.divisors 1000850180210).card = 8 :=
  certified_count (f:=[(2,1),(5,1),(100085018021,1)]) (.cons pr2 (.cons pr5 (.cons pr100085018021 .nil))) (by decide +kernel)
theorem count1000850180211 : (Nat.divisors 1000850180211).card = 16 :=
  certified_count (f:=[(3,3),(7,1),(5295503599,1)]) (.cons pr3 (.cons pr7 (.cons pr5295503599 .nil))) (by decide +kernel)
theorem count1000850180214 : (Nat.divisors 1000850180214).card = 16 :=
  certified_count (f:=[(2,1),(3,1),(107,1),(1558956667,1)]) (.cons pr2 (.cons pr3 (.cons pr107 (.cons pr1558956667 .nil)))) (by decide +kernel)
theorem count1000850180216 : (Nat.divisors 1000850180216).card = 32 :=
  certified_count (f:=[(2,3),(137,1),(499,1),(1830029,1)]) (.cons pr2 (.cons pr137 (.cons pr499 (.cons pr1830029 .nil)))) (by decide +kernel)
theorem count1000850180220 : (Nat.divisors 1000850180220).card = 144 :=
  certified_count (f:=[(2,2),(3,2),(5,1),(11,1),(29,1),(17430341,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr29 (.cons pr17430341 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
