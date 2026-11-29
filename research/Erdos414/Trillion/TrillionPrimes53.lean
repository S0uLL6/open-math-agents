module
public import TrillionPrimes52
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr7819142033 : Nat.Prime 7819142033 :=
  certified_prime (a:=3) (f:=[(2,4),(13,1),(109,1),(353,1),(977,1)]) (.cons pr2 (.cons pr13 (.cons pr109 (.cons pr353 (.cons pr977 .nil))))) (by decide +kernel)
theorem pr9267131303 : Nat.Prime 9267131303 :=
  certified_prime (a:=5) (f:=[(2,1),(11,2),(13,1),(53,1),(55579,1)]) (.cons pr2 (.cons pr11 (.cons pr13 (.cons pr53 (.cons pr55579 .nil))))) (by decide +kernel)
theorem pr9531906479 : Nat.Prime 9531906479 :=
  certified_prime (a:=7) (f:=[(2,1),(37,1),(128809547,1)]) (.cons pr2 (.cons pr37 (.cons pr128809547 .nil))) (by decide +kernel)
theorem pr10425522721 : Nat.Prime 10425522721 :=
  certified_prime (a:=7) (f:=[(2,5),(3,1),(5,1),(457,1),(47527,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr457 (.cons pr47527 .nil))))) (by decide +kernel)
theorem pr11120557559 : Nat.Prime 11120557559 :=
  certified_prime (a:=11) (f:=[(2,1),(11,1),(29,1),(17430341,1)]) (.cons pr2 (.cons pr11 (.cons pr29 (.cons pr17430341 .nil)))) (by decide +kernel)
theorem pr11504025061 : Nat.Prime 11504025061 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(5,1),(11,1),(17430341,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr17430341 .nil))))) (by decide +kernel)
theorem pr11774708003 : Nat.Prime 11774708003 :=
  certified_prime (a:=2) (f:=[(2,1),(17011,1),(346091,1)]) (.cons pr2 (.cons pr17011 (.cons pr346091 .nil))) (by decide +kernel)
theorem pr13344669071 : Nat.Prime 13344669071 :=
  certified_prime (a:=13) (f:=[(2,1),(5,1),(1334466907,1)]) (.cons pr2 (.cons pr5 (.cons pr1334466907 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
