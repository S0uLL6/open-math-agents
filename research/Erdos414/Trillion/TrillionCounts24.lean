module
public import TrillionCounts23
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180355 : (Nat.divisors 1000850180355).card = 12 :=
  certified_count (f:=[(3,2),(5,1),(22241115119,1)]) (.cons pr3 (.cons pr5 (.cons pr22241115119 .nil))) (by decide +kernel)
theorem count1000850180356 : (Nat.divisors 1000850180356).card = 12 :=
  certified_count (f:=[(2,2),(13,1),(19247118853,1)]) (.cons pr2 (.cons pr13 (.cons pr19247118853 .nil))) (by decide +kernel)
theorem count1000850180357 : (Nat.divisors 1000850180357).card = 6 :=
  certified_count (f:=[(17,2),(3463149413,1)]) (.cons pr17 (.cons pr3463149413 .nil)) (by decide +kernel)
theorem count1000850180358 : (Nat.divisors 1000850180358).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(7,1),(19,1),(1254198221,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr19 (.cons pr1254198221 .nil))))) (by decide +kernel)
theorem count1000850180359 : (Nat.divisors 1000850180359).card = 16 :=
  certified_count (f:=[(23,1),(31,1),(9293,1),(151051,1)]) (.cons pr23 (.cons pr31 (.cons pr9293 (.cons pr151051 .nil)))) (by decide +kernel)
theorem count1000850180360 : (Nat.divisors 1000850180360).card = 64 :=
  certified_count (f:=[(2,3),(5,1),(677,1),(4447,1),(8311,1)]) (.cons pr2 (.cons pr5 (.cons pr677 (.cons pr4447 (.cons pr8311 .nil))))) (by decide +kernel)
theorem count1000850180361 : (Nat.divisors 1000850180361).card = 16 :=
  certified_count (f:=[(3,1),(59,1),(853,1),(6628981,1)]) (.cons pr3 (.cons pr59 (.cons pr853 (.cons pr6628981 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
