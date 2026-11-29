module
public import TrillionCounts01
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850179896 : (Nat.divisors 1000850179896).card = 192 :=
  certified_count (f:=[(2,3),(3,2),(7,1),(263,1),(317,1),(23819,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr263 (.cons pr317 (.cons pr23819 .nil)))))) (by decide +kernel)
theorem count1000850179920 : (Nat.divisors 1000850179920).card = 80 :=
  certified_count (f:=[(2,4),(3,1),(5,1),(26951,1),(154733,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr26951 (.cons pr154733 .nil))))) (by decide +kernel)
theorem count1000850179932 : (Nat.divisors 1000850179932).card = 72 :=
  certified_count (f:=[(2,2),(3,2),(17,1),(1093,1),(1496227,1)]) (.cons pr2 (.cons pr3 (.cons pr17 (.cons pr1093 (.cons pr1496227 .nil))))) (by decide +kernel)
theorem count1000850179938 : (Nat.divisors 1000850179938).card = 16 :=
  certified_count (f:=[(2,1),(3,1),(7,1),(23829766189,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr23829766189 .nil)))) (by decide +kernel)
theorem count1000850179944 : (Nat.divisors 1000850179944).card = 16 :=
  certified_count (f:=[(2,3),(3,1),(41702090831,1)]) (.cons pr2 (.cons pr3 (.cons pr41702090831 .nil))) (by decide +kernel)
theorem count1000850179950 : (Nat.divisors 1000850179950).card = 72 :=
  certified_count (f:=[(2,1),(3,2),(5,2),(167,1),(13318033,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr167 (.cons pr13318033 .nil))))) (by decide +kernel)
theorem count1000850179956 : (Nat.divisors 1000850179956).card = 96 :=
  certified_count (f:=[(2,2),(3,1),(11,1),(31,1),(1153,1),(212131,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr31 (.cons pr1153 (.cons pr212131 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
