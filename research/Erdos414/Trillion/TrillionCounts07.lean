module
public import TrillionCounts06
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180140 : (Nat.divisors 1000850180140).card = 24 :=
  certified_count (f:=[(2,2),(5,1),(42157,1),(1187051,1)]) (.cons pr2 (.cons pr5 (.cons pr42157 (.cons pr1187051 .nil)))) (by decide +kernel)
theorem count1000850180144 : (Nat.divisors 1000850180144).card = 40 :=
  certified_count (f:=[(2,4),(827,1),(2557,1),(29581,1)]) (.cons pr2 (.cons pr827 (.cons pr2557 (.cons pr29581 .nil)))) (by decide +kernel)
theorem count1000850180148 : (Nat.divisors 1000850180148).card = 144 :=
  certified_count (f:=[(2,2),(3,2),(7,1),(13,1),(47,1),(6500209,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr13 (.cons pr47 (.cons pr6500209 .nil)))))) (by decide +kernel)
theorem count1000850180150 : (Nat.divisors 1000850180150).card = 12 :=
  certified_count (f:=[(2,1),(5,2),(20017003603,1)]) (.cons pr2 (.cons pr5 (.cons pr20017003603 .nil))) (by decide +kernel)
theorem count1000850180154 : (Nat.divisors 1000850180154).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(11,1),(189961,1),(79829,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr189961 (.cons pr79829 .nil))))) (by decide +kernel)
theorem count1000850180160 : (Nat.divisors 1000850180160).card = 224 :=
  certified_count (f:=[(2,6),(3,1),(5,1),(127,1),(269,1),(30517,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr127 (.cons pr269 (.cons pr30517 .nil)))))) (by decide +kernel)
theorem count1000850180166 : (Nat.divisors 1000850180166).card = 24 :=
  certified_count (f:=[(2,1),(3,2),(643,1),(86474009,1)]) (.cons pr2 (.cons pr3 (.cons pr643 (.cons pr86474009 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
