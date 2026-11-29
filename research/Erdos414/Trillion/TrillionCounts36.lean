module
public import TrillionCounts35
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180439 : (Nat.divisors 1000850180439).card = 16 :=
  certified_count (f:=[(3,1),(293,1),(2861,1),(397981,1)]) (.cons pr3 (.cons pr293 (.cons pr2861 (.cons pr397981 .nil)))) (by decide +kernel)
theorem count1000850180440 : (Nat.divisors 1000850180440).card = 64 :=
  certified_count (f:=[(2,3),(5,1),(11,1),(349,1),(6517649,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr349 (.cons pr6517649 .nil))))) (by decide +kernel)
theorem count1000850180441 : (Nat.divisors 1000850180441).card = 2 :=
  certified_count (f:=[(1000850180441,1)]) (.cons pr1000850180441 .nil) (by decide +kernel)
theorem count1000850180442 : (Nat.divisors 1000850180442).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(7,1),(17,1),(1401750953,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr17 (.cons pr1401750953 .nil))))) (by decide +kernel)
theorem count1000850180443 : (Nat.divisors 1000850180443).card = 4 :=
  certified_count (f:=[(829,1),(1207298167,1)]) (.cons pr829 (.cons pr1207298167 .nil)) (by decide +kernel)
theorem count1000850180444 : (Nat.divisors 1000850180444).card = 6 :=
  certified_count (f:=[(2,2),(250212545111,1)]) (.cons pr2 (.cons pr250212545111 .nil)) (by decide +kernel)
theorem count1000850180445 : (Nat.divisors 1000850180445).card = 24 :=
  certified_count (f:=[(3,2),(5,1),(149,1),(149269229,1)]) (.cons pr3 (.cons pr5 (.cons pr149 (.cons pr149269229 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
