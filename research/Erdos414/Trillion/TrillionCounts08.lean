module
public import TrillionCounts07
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180172 : (Nat.divisors 1000850180172).card = 12 :=
  certified_count (f:=[(2,2),(3,1),(83404181681,1)]) (.cons pr2 (.cons pr3 (.cons pr83404181681 .nil))) (by decide +kernel)
theorem count1000850180175 : (Nat.divisors 1000850180175).card = 72 :=
  certified_count (f:=[(3,2),(5,2),(23,1),(40639,1),(4759,1)]) (.cons pr3 (.cons pr5 (.cons pr23 (.cons pr40639 (.cons pr4759 .nil))))) (by decide +kernel)
theorem count1000850180176 : (Nat.divisors 1000850180176).card = 80 :=
  certified_count (f:=[(2,4),(7,1),(11,1),(13567,1),(59879,1)]) (.cons pr2 (.cons pr7 (.cons pr11 (.cons pr13567 (.cons pr59879 .nil))))) (by decide +kernel)
theorem count1000850180180 : (Nat.divisors 1000850180180).card = 12 :=
  certified_count (f:=[(2,2),(5,1),(50042509009,1)]) (.cons pr2 (.cons pr5 (.cons pr50042509009 .nil))) (by decide +kernel)
theorem count1000850180184 : (Nat.divisors 1000850180184).card = 160 :=
  certified_count (f:=[(2,3),(3,4),(59,1),(157,1),(166741,1)]) (.cons pr2 (.cons pr3 (.cons pr59 (.cons pr157 (.cons pr166741 .nil))))) (by decide +kernel)
theorem count1000850180187 : (Nat.divisors 1000850180187).card = 128 :=
  certified_count (f:=[(3,1),(11,1),(13,1),(17,1),(19,1),(1327,1),(5443,1)]) (.cons pr3 (.cons pr11 (.cons pr13 (.cons pr17 (.cons pr19 (.cons pr1327 (.cons pr5443 .nil))))))) (by decide +kernel)
theorem count1000850180190 : (Nat.divisors 1000850180190).card = 64 :=
  certified_count (f:=[(2,1),(3,1),(5,1),(7,1),(37,1),(128809547,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr37 (.cons pr128809547 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
