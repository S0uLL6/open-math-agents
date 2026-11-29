module
public import TrillionCounts45
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180656 : (Nat.divisors 1000850180656).card = 80 :=
  certified_count (f:=[(2,4),(41,1),(59,1),(1033,1),(25033,1)]) (.cons pr2 (.cons pr41 (.cons pr59 (.cons pr1033 (.cons pr25033 .nil))))) (by decide +kernel)
theorem count1000850180670 : (Nat.divisors 1000850180670).card = 80 :=
  certified_count (f:=[(2,1),(3,4),(5,1),(126743,1),(9749,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr126743 (.cons pr9749 .nil))))) (by decide +kernel)
theorem count1000850180702 : (Nat.divisors 1000850180702).card = 16 :=
  certified_count (f:=[(2,1),(997,1),(9629,1),(52127,1)]) (.cons pr2 (.cons pr997 (.cons pr9629 (.cons pr52127 .nil)))) (by decide +kernel)
theorem count1000850180718 : (Nat.divisors 1000850180718).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363453,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363453 .nil))) (by decide +kernel)
theorem count1000850180724 : (Nat.divisors 1000850180724).card = 24 :=
  certified_count (f:=[(2,2),(3,3),(9267131303,1)]) (.cons pr2 (.cons pr3 (.cons pr9267131303 .nil))) (by decide +kernel)
theorem count1000850180726 : (Nat.divisors 1000850180726).card = 8 :=
  certified_count (f:=[(2,1),(11,1),(45493190033,1)]) (.cons pr2 (.cons pr11 (.cons pr45493190033 .nil))) (by decide +kernel)
theorem count1000850180734 : (Nat.divisors 1000850180734).card = 4 :=
  certified_count (f:=[(2,1),(500425090367,1)]) (.cons pr2 (.cons pr500425090367 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
