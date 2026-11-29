module
public import TrillionCounts10
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180224 : (Nat.divisors 1000850180224).card = 16 :=
  certified_count (f:=[(2,7),(7819142033,1)]) (.cons pr2 (.cons pr7819142033 .nil)) (by decide +kernel)
theorem count1000850180225 : (Nat.divisors 1000850180225).card = 96 :=
  certified_count (f:=[(5,2),(7,1),(19,1),(101,1),(283,1),(10531,1)]) (.cons pr5 (.cons pr7 (.cons pr19 (.cons pr101 (.cons pr283 (.cons pr10531 .nil)))))) (by decide +kernel)
theorem count1000850180226 : (Nat.divisors 1000850180226).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(13,1),(6317,1),(2031251,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr6317 (.cons pr2031251 .nil))))) (by decide +kernel)
theorem count1000850180230 : (Nat.divisors 1000850180230).card = 8 :=
  certified_count (f:=[(2,1),(5,1),(100085018023,1)]) (.cons pr2 (.cons pr5 (.cons pr100085018023 .nil))) (by decide +kernel)
theorem count1000850180232 : (Nat.divisors 1000850180232).card = 64 :=
  certified_count (f:=[(2,3),(3,1),(7,1),(1087,1),(5480627,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr1087 (.cons pr5480627 .nil))))) (by decide +kernel)
theorem count1000850180235 : (Nat.divisors 1000850180235).card = 32 :=
  certified_count (f:=[(3,1),(5,1),(31,1),(761,1),(2828339,1)]) (.cons pr3 (.cons pr5 (.cons pr31 (.cons pr761 (.cons pr2828339 .nil))))) (by decide +kernel)
theorem count1000850180238 : (Nat.divisors 1000850180238).card = 32 :=
  certified_count (f:=[(2,1),(3,3),(17,1),(1090250741,1)]) (.cons pr2 (.cons pr3 (.cons pr17 (.cons pr1090250741 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
