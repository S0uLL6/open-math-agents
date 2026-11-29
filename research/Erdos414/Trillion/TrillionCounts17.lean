module
public import TrillionCounts16
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180298 : (Nat.divisors 1000850180298).card = 64 :=
  certified_count (f:=[(2,1),(3,1),(53,1),(443,1),(877,1),(8101,1)]) (.cons pr2 (.cons pr3 (.cons pr53 (.cons pr443 (.cons pr877 (.cons pr8101 .nil)))))) (by decide +kernel)
theorem count1000850180300 : (Nat.divisors 1000850180300).card = 72 :=
  certified_count (f:=[(2,2),(5,2),(191,1),(6997,1),(7489,1)]) (.cons pr2 (.cons pr5 (.cons pr191 (.cons pr6997 (.cons pr7489 .nil))))) (by decide +kernel)
theorem count1000850180301 : (Nat.divisors 1000850180301).card = 48 :=
  certified_count (f:=[(3,2),(19,1),(37,1),(9013,1),(17551,1)]) (.cons pr3 (.cons pr19 (.cons pr37 (.cons pr9013 (.cons pr17551 .nil))))) (by decide +kernel)
theorem count1000850180302 : (Nat.divisors 1000850180302).card = 32 :=
  certified_count (f:=[(2,1),(7,1),(59,1),(32573,1),(37199,1)]) (.cons pr2 (.cons pr7 (.cons pr59 (.cons pr32573 (.cons pr37199 .nil))))) (by decide +kernel)
theorem count1000850180304 : (Nat.divisors 1000850180304).card = 60 :=
  certified_count (f:=[(2,4),(3,1),(13,2),(123378967,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr123378967 .nil)))) (by decide +kernel)
theorem count1000850180306 : (Nat.divisors 1000850180306).card = 16 :=
  certified_count (f:=[(2,1),(17,1),(17317,1),(1699877,1)]) (.cons pr2 (.cons pr17 (.cons pr17317 (.cons pr1699877 .nil)))) (by decide +kernel)
theorem count1000850180307 : (Nat.divisors 1000850180307).card = 8 :=
  certified_count (f:=[(3,1),(29,1),(11504025061,1)]) (.cons pr3 (.cons pr29 (.cons pr11504025061 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
