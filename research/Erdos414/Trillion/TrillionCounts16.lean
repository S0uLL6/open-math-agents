module
public import TrillionCounts15
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180286 : (Nat.divisors 1000850180286).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(11,1),(73141,1),(207331,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr73141 (.cons pr207331 .nil))))) (by decide +kernel)
theorem count1000850180288 : (Nat.divisors 1000850180288).card = 56 :=
  certified_count (f:=[(2,6),(7,1),(233,1),(9588157,1)]) (.cons pr2 (.cons pr7 (.cons pr233 (.cons pr9588157 .nil)))) (by decide +kernel)
theorem count1000850180289 : (Nat.divisors 1000850180289).card = 16 :=
  certified_count (f:=[(3,1),(17,1),(47,1),(417542837,1)]) (.cons pr3 (.cons pr17 (.cons pr47 (.cons pr417542837 .nil)))) (by decide +kernel)
theorem count1000850180290 : (Nat.divisors 1000850180290).card = 32 :=
  certified_count (f:=[(2,1),(5,1),(23,1),(569,1),(7647667,1)]) (.cons pr2 (.cons pr5 (.cons pr23 (.cons pr569 (.cons pr7647667 .nil))))) (by decide +kernel)
theorem count1000850180292 : (Nat.divisors 1000850180292).card = 48 :=
  certified_count (f:=[(2,2),(3,3),(1117,1),(8296447,1)]) (.cons pr2 (.cons pr3 (.cons pr1117 (.cons pr8296447 .nil)))) (by decide +kernel)
theorem count1000850180295 : (Nat.divisors 1000850180295).card = 16 :=
  certified_count (f:=[(3,1),(5,1),(7,1),(9531906479,1)]) (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr9531906479 .nil)))) (by decide +kernel)
theorem count1000850180296 : (Nat.divisors 1000850180296).card = 64 :=
  certified_count (f:=[(2,3),(79,1),(149,1),(197,1),(53951,1)]) (.cons pr2 (.cons pr79 (.cons pr149 (.cons pr197 (.cons pr53951 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
