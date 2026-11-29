module
public import TrillionCounts18
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180320 : (Nat.divisors 1000850180320).card = 48 :=
  certified_count (f:=[(2,5),(5,1),(19,1),(329227033,1)]) (.cons pr2 (.cons pr5 (.cons pr19 (.cons pr329227033 .nil)))) (by decide +kernel)
theorem count1000850180321 : (Nat.divisors 1000850180321).card = 16 :=
  certified_count (f:=[(107,1),(431,1),(839,1),(25867,1)]) (.cons pr107 (.cons pr431 (.cons pr839 (.cons pr25867 .nil)))) (by decide +kernel)
theorem count1000850180322 : (Nat.divisors 1000850180322).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363387,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363387 .nil))) (by decide +kernel)
theorem count1000850180323 : (Nat.divisors 1000850180323).card = 16 :=
  certified_count (f:=[(7,1),(17,1),(71,1),(118457827,1)]) (.cons pr7 (.cons pr17 (.cons pr71 (.cons pr118457827 .nil)))) (by decide +kernel)
theorem count1000850180324 : (Nat.divisors 1000850180324).card = 12 :=
  certified_count (f:=[(2,2),(1733,1),(144381157,1)]) (.cons pr2 (.cons pr1733 (.cons pr144381157 .nil))) (by decide +kernel)
theorem count1000850180325 : (Nat.divisors 1000850180325).card = 12 :=
  certified_count (f:=[(3,1),(5,2),(13344669071,1)]) (.cons pr3 (.cons pr5 (.cons pr13344669071 .nil))) (by decide +kernel)
theorem count1000850180326 : (Nat.divisors 1000850180326).card = 32 :=
  certified_count (f:=[(2,1),(101,1),(103,1),(2143,1),(22447,1)]) (.cons pr2 (.cons pr101 (.cons pr103 (.cons pr2143 (.cons pr22447 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
