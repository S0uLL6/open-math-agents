module
public import TrillionCounts05
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180106 : (Nat.divisors 1000850180106).card = 48 :=
  certified_count (f:=[(2,1),(3,1),(7,1),(23,2),(45046817,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr23 (.cons pr45046817 .nil))))) (by decide +kernel)
theorem count1000850180112 : (Nat.divisors 1000850180112).card = 180 :=
  certified_count (f:=[(2,4),(3,2),(43,2),(139,1),(27043,1)]) (.cons pr2 (.cons pr3 (.cons pr43 (.cons pr139 (.cons pr27043 .nil))))) (by decide +kernel)
theorem count1000850180120 : (Nat.divisors 1000850180120).card = 384 :=
  certified_count (f:=[(2,3),(5,1),(7,2),(73,1),(103,1),(113,1),(601,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr73 (.cons pr103 (.cons pr113 (.cons pr601 .nil))))))) (by decide +kernel)
theorem count1000850180124 : (Nat.divisors 1000850180124).card = 24 :=
  certified_count (f:=[(2,2),(3,1),(101,1),(825783977,1)]) (.cons pr2 (.cons pr3 (.cons pr101 (.cons pr825783977 .nil)))) (by decide +kernel)
theorem count1000850180128 : (Nat.divisors 1000850180128).card = 24 :=
  certified_count (f:=[(2,5),(463,1),(67551983,1)]) (.cons pr2 (.cons pr463 (.cons pr67551983 .nil))) (by decide +kernel)
theorem count1000850180130 : (Nat.divisors 1000850180130).card = 128 :=
  certified_count (f:=[(2,1),(3,3),(5,1),(19,1),(67,1),(2911903,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr19 (.cons pr67 (.cons pr2911903 .nil)))))) (by decide +kernel)
theorem count1000850180136 : (Nat.divisors 1000850180136).card = 64 :=
  certified_count (f:=[(2,3),(3,1),(17,1),(401,1),(6117367,1)]) (.cons pr2 (.cons pr3 (.cons pr17 (.cons pr401 (.cons pr6117367 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
