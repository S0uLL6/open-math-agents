module
public import TrillionCounts48
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180886 : (Nat.divisors 1000850180886).card = 64 :=
  certified_count (f:=[(2,1),(3,3),(31,1),(43,1),(13904173,1)]) (.cons pr2 (.cons pr3 (.cons pr31 (.cons pr43 (.cons pr13904173 .nil))))) (by decide +kernel)
theorem count1000850180900 : (Nat.divisors 1000850180900).card = 36 :=
  certified_count (f:=[(2,2),(5,2),(47,1),(212946847,1)]) (.cons pr2 (.cons pr5 (.cons pr47 (.cons pr212946847 .nil)))) (by decide +kernel)
theorem count1000850180936 : (Nat.divisors 1000850180936).card = 8 :=
  certified_count (f:=[(2,3),(125106272617,1)]) (.cons pr2 (.cons pr125106272617 .nil)) (by decide +kernel)
theorem count1000850180940 : (Nat.divisors 1000850180940).card = 48 :=
  certified_count (f:=[(2,2),(3,3),(5,1),(1853426261,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr1853426261 .nil)))) (by decide +kernel)
theorem count1000850180944 : (Nat.divisors 1000850180944).card = 20 :=
  certified_count (f:=[(2,4),(103,1),(607312003,1)]) (.cons pr2 (.cons pr103 (.cons pr607312003 .nil))) (by decide +kernel)
theorem count1000850180950 : (Nat.divisors 1000850180950).card = 12 :=
  certified_count (f:=[(2,1),(5,2),(20017003619,1)]) (.cons pr2 (.cons pr5 (.cons pr20017003619 .nil))) (by decide +kernel)
theorem count1000850180960 : (Nat.divisors 1000850180960).card = 48 :=
  certified_count (f:=[(2,5),(5,1),(7,1),(893616233,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr893616233 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
