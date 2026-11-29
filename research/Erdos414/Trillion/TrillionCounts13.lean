module
public import TrillionCounts12
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180252 : (Nat.divisors 1000850180252).card = 24 :=
  certified_count (f:=[(2,2),(13,1),(71,1),(271086181,1)]) (.cons pr2 (.cons pr13 (.cons pr71 (.cons pr271086181 .nil)))) (by decide +kernel)
theorem count1000850180253 : (Nat.divisors 1000850180253).card = 24 :=
  certified_count (f:=[(3,1),(7,1),(11,2),(393880433,1)]) (.cons pr3 (.cons pr7 (.cons pr11 (.cons pr393880433 .nil)))) (by decide +kernel)
theorem count1000850180255 : (Nat.divisors 1000850180255).card = 8 :=
  certified_count (f:=[(5,1),(17,1),(11774708003,1)]) (.cons pr5 (.cons pr17 (.cons pr11774708003 .nil))) (by decide +kernel)
theorem count1000850180256 : (Nat.divisors 1000850180256).card = 72 :=
  certified_count (f:=[(2,5),(3,2),(9227,1),(376631,1)]) (.cons pr2 (.cons pr3 (.cons pr9227 (.cons pr376631 .nil)))) (by decide +kernel)
theorem count1000850180260 : (Nat.divisors 1000850180260).card = 48 :=
  certified_count (f:=[(2,2),(5,1),(7,1),(58321,1),(122579,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr58321 (.cons pr122579 .nil))))) (by decide +kernel)
theorem count1000850180262 : (Nat.divisors 1000850180262).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(239,1),(1187,1),(587989,1)]) (.cons pr2 (.cons pr3 (.cons pr239 (.cons pr1187 (.cons pr587989 .nil))))) (by decide +kernel)
theorem count1000850180264 : (Nat.divisors 1000850180264).card = 128 :=
  certified_count (f:=[(2,3),(11,1),(37,1),(67,1),(1229,1),(3733,1)]) (.cons pr2 (.cons pr11 (.cons pr37 (.cons pr67 (.cons pr1229 (.cons pr3733 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
