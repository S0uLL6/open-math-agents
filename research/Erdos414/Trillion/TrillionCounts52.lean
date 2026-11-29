module
public import TrillionCounts51
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850181112 : (Nat.divisors 1000850181112).card = 16 :=
  certified_count (f:=[(2,3),(727,1),(172085657,1)]) (.cons pr2 (.cons pr727 (.cons pr172085657 .nil))) (by decide +kernel)
theorem count1000850181128 : (Nat.divisors 1000850181128).card = 32 :=
  certified_count (f:=[(2,3),(7,1),(59,1),(302920757,1)]) (.cons pr2 (.cons pr7 (.cons pr59 (.cons pr302920757 .nil)))) (by decide +kernel)
theorem count1000850181154 : (Nat.divisors 1000850181154).card = 8 :=
  certified_count (f:=[(2,1),(108677,1),(4604701,1)]) (.cons pr2 (.cons pr108677 (.cons pr4604701 .nil))) (by decide +kernel)
theorem count1000850181160 : (Nat.divisors 1000850181160).card = 32 :=
  certified_count (f:=[(2,3),(5,1),(839,1),(29822711,1)]) (.cons pr2 (.cons pr5 (.cons pr839 (.cons pr29822711 .nil)))) (by decide +kernel)
theorem count1000850181162 : (Nat.divisors 1000850181162).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(13,1),(193,1),(66484003,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr193 (.cons pr66484003 .nil))))) (by decide +kernel)
theorem count1000850181186 : (Nat.divisors 1000850181186).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(109,1),(967,1),(1582577,1)]) (.cons pr2 (.cons pr3 (.cons pr109 (.cons pr967 (.cons pr1582577 .nil))))) (by decide +kernel)
theorem count1000850181192 : (Nat.divisors 1000850181192).card = 24 :=
  certified_count (f:=[(2,3),(3,2),(13900696961,1)]) (.cons pr2 (.cons pr3 (.cons pr13900696961 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
