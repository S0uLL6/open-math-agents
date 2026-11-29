module
public import TrillionCounts08
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180192 : (Nat.divisors 1000850180192).card = 48 :=
  certified_count (f:=[(2,5),(53,1),(241,1),(2448647,1)]) (.cons pr2 (.cons pr53 (.cons pr241 (.cons pr2448647 .nil)))) (by decide +kernel)
theorem count1000850180196 : (Nat.divisors 1000850180196).card = 12 :=
  certified_count (f:=[(2,2),(3,1),(83404181683,1)]) (.cons pr2 (.cons pr3 (.cons pr83404181683 .nil))) (by decide +kernel)
theorem count1000850180198 : (Nat.divisors 1000850180198).card = 64 :=
  certified_count (f:=[(2,1),(11,1),(23,1),(43,1),(83,1),(554207,1)]) (.cons pr2 (.cons pr11 (.cons pr23 (.cons pr43 (.cons pr83 (.cons pr554207 .nil)))))) (by decide +kernel)
theorem count1000850180200 : (Nat.divisors 1000850180200).card = 96 :=
  certified_count (f:=[(2,3),(5,2),(13,1),(223,1),(1726199,1)]) (.cons pr2 (.cons pr5 (.cons pr13 (.cons pr223 (.cons pr1726199 .nil))))) (by decide +kernel)
theorem count1000850180202 : (Nat.divisors 1000850180202).card = 24 :=
  certified_count (f:=[(2,1),(3,2),(311,1),(178787099,1)]) (.cons pr2 (.cons pr3 (.cons pr311 (.cons pr178787099 .nil)))) (by decide +kernel)
theorem count1000850180204 : (Nat.divisors 1000850180204).card = 96 :=
  certified_count (f:=[(2,2),(7,1),(17,1),(31,1),(1693,1),(40063,1)]) (.cons pr2 (.cons pr7 (.cons pr17 (.cons pr31 (.cons pr1693 (.cons pr40063 .nil)))))) (by decide +kernel)
theorem count1000850180205 : (Nat.divisors 1000850180205).card = 32 :=
  certified_count (f:=[(3,1),(5,1),(41,1),(109,1),(14930263,1)]) (.cons pr3 (.cons pr5 (.cons pr41 (.cons pr109 (.cons pr14930263 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
