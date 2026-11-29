module
public import TrillionCounts47
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180826 : (Nat.divisors 1000850180826).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363471,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363471 .nil))) (by decide +kernel)
theorem count1000850180834 : (Nat.divisors 1000850180834).card = 8 :=
  certified_count (f:=[(2,1),(7,1),(71489298631,1)]) (.cons pr2 (.cons pr7 (.cons pr71489298631 .nil))) (by decide +kernel)
theorem count1000850180842 : (Nat.divisors 1000850180842).card = 8 :=
  certified_count (f:=[(2,1),(23,1),(21757612627,1)]) (.cons pr2 (.cons pr23 (.cons pr21757612627 .nil))) (by decide +kernel)
theorem count1000850180850 : (Nat.divisors 1000850180850).card = 576 :=
  certified_count (f:=[(2,1),(3,2),(5,2),(13,1),(17,1),(73,1),(89,1),(1549,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr13 (.cons pr17 (.cons pr73 (.cons pr89 (.cons pr1549 .nil)))))))) (by decide +kernel)
theorem count1000850180864 : (Nat.divisors 1000850180864).card = 36 :=
  certified_count (f:=[(2,8),(1039,1),(3762821,1)]) (.cons pr2 (.cons pr1039 (.cons pr3762821 .nil))) (by decide +kernel)
theorem count1000850180878 : (Nat.divisors 1000850180878).card = 8 :=
  certified_count (f:=[(2,1),(77369,1),(6468031,1)]) (.cons pr2 (.cons pr77369 (.cons pr6468031 .nil))) (by decide +kernel)
theorem count1000850180880 : (Nat.divisors 1000850180880).card = 160 :=
  certified_count (f:=[(2,4),(3,1),(5,1),(11,1),(911,1),(416147,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr911 (.cons pr416147 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
