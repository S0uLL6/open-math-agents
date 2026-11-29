module
public import TrillionCounts36
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180447 : (Nat.divisors 1000850180447).card = 8 :=
  certified_count (f:=[(13,1),(83,1),(927571993,1)]) (.cons pr13 (.cons pr83 (.cons pr927571993 .nil))) (by decide +kernel)
theorem count1000850180449 : (Nat.divisors 1000850180449).card = 32 :=
  certified_count (f:=[(7,1),(37,1),(353,1),(359,1),(30493,1)]) (.cons pr7 (.cons pr37 (.cons pr353 (.cons pr359 (.cons pr30493 .nil))))) (by decide +kernel)
theorem count1000850180450 : (Nat.divisors 1000850180450).card = 12 :=
  certified_count (f:=[(2,1),(5,2),(20017003609,1)]) (.cons pr2 (.cons pr5 (.cons pr20017003609 .nil))) (by decide +kernel)
theorem count1000850180453 : (Nat.divisors 1000850180453).card = 12 :=
  certified_count (f:=[(19,2),(57179,1),(48487,1)]) (.cons pr19 (.cons pr57179 (.cons pr48487 .nil))) (by decide +kernel)
theorem count1000850180454 : (Nat.divisors 1000850180454).card = 32 :=
  certified_count (f:=[(2,1),(3,3),(79,1),(234610919,1)]) (.cons pr2 (.cons pr3 (.cons pr79 (.cons pr234610919 .nil)))) (by decide +kernel)
theorem count1000850180455 : (Nat.divisors 1000850180455).card = 8 :=
  certified_count (f:=[(5,1),(3209,1),(62377699,1)]) (.cons pr5 (.cons pr3209 (.cons pr62377699 .nil))) (by decide +kernel)
theorem count1000850180456 : (Nat.divisors 1000850180456).card = 64 :=
  certified_count (f:=[(2,3),(7,1),(43,1),(35729,1),(11633,1)]) (.cons pr2 (.cons pr7 (.cons pr43 (.cons pr35729 (.cons pr11633 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
