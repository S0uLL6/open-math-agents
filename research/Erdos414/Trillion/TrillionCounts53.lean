module
public import TrillionCounts52
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850181194 : (Nat.divisors 1000850181194).card = 32 :=
  certified_count (f:=[(2,1),(19,1),(83,1),(397,1),(799313,1)]) (.cons pr2 (.cons pr19 (.cons pr83 (.cons pr397 (.cons pr799313 .nil))))) (by decide +kernel)
theorem count1000850181208 : (Nat.divisors 1000850181208).card = 16 :=
  certified_count (f:=[(2,3),(577,1),(216821963,1)]) (.cons pr2 (.cons pr577 (.cons pr216821963 .nil))) (by decide +kernel)
theorem count1000850181216 : (Nat.divisors 1000850181216).card = 24 :=
  certified_count (f:=[(2,5),(3,1),(10425522721,1)]) (.cons pr2 (.cons pr3 (.cons pr10425522721 .nil))) (by decide +kernel)
theorem count1000850181218 : (Nat.divisors 1000850181218).card = 16 :=
  certified_count (f:=[(2,1),(239,1),(2939,1),(712429,1)]) (.cons pr2 (.cons pr239 (.cons pr2939 (.cons pr712429 .nil)))) (by decide +kernel)
theorem count1000850181224 : (Nat.divisors 1000850181224).card = 48 :=
  certified_count (f:=[(2,3),(17,2),(139,1),(3114343,1)]) (.cons pr2 (.cons pr17 (.cons pr139 (.cons pr3114343 .nil)))) (by decide +kernel)
theorem count1000850181226 : (Nat.divisors 1000850181226).card = 16 :=
  certified_count (f:=[(2,1),(7,1),(37,1),(1932143207,1)]) (.cons pr2 (.cons pr7 (.cons pr37 (.cons pr1932143207 .nil)))) (by decide +kernel)
theorem count1000850181234 : (Nat.divisors 1000850181234).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363539,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363539 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
