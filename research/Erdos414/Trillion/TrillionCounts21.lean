module
public import TrillionCounts20
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180334 : (Nat.divisors 1000850180334).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(173,1),(281,1),(3431353,1)]) (.cons pr2 (.cons pr3 (.cons pr173 (.cons pr281 (.cons pr3431353 .nil))))) (by decide +kernel)
theorem count1000850180335 : (Nat.divisors 1000850180335).card = 8 :=
  certified_count (f:=[(5,1),(1423,1),(140667629,1)]) (.cons pr5 (.cons pr1423 (.cons pr140667629 .nil))) (by decide +kernel)
theorem count1000850180336 : (Nat.divisors 1000850180336).card = 160 :=
  certified_count (f:=[(2,4),(23,1),(29,1),(47,1),(367,1),(5437,1)]) (.cons pr2 (.cons pr23 (.cons pr29 (.cons pr47 (.cons pr367 (.cons pr5437 .nil)))))) (by decide +kernel)
theorem count1000850180337 : (Nat.divisors 1000850180337).card = 12 :=
  certified_count (f:=[(3,2),(7,1),(15886510799,1)]) (.cons pr3 (.cons pr7 (.cons pr15886510799 .nil))) (by decide +kernel)
theorem count1000850180338 : (Nat.divisors 1000850180338).card = 16 :=
  certified_count (f:=[(2,1),(37,1),(773,1),(17496769,1)]) (.cons pr2 (.cons pr37 (.cons pr773 (.cons pr17496769 .nil)))) (by decide +kernel)
theorem count1000850180339 : (Nat.divisors 1000850180339).card = 16 :=
  certified_count (f:=[(19,1),(73,1),(18539,1),(38923,1)]) (.cons pr19 (.cons pr73 (.cons pr18539 (.cons pr38923 .nil)))) (by decide +kernel)
theorem count1000850180340 : (Nat.divisors 1000850180340).card = 48 :=
  certified_count (f:=[(2,2),(3,1),(5,1),(17,1),(981225667,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr17 (.cons pr981225667 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
