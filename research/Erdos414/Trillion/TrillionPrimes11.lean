module
public import TrillionPrimes10
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr142973 : Nat.Prime 142973 :=
  certified_prime (a:=2) (f:=[(2,2),(31,1),(1153,1)]) (.cons pr2 (.cons pr31 (.cons pr1153 .nil))) (by decide +kernel)
theorem pr144311 : Nat.Prime 144311 :=
  certified_prime (a:=13) (f:=[(2,1),(5,1),(14431,1)]) (.cons pr2 (.cons pr5 (.cons pr14431 .nil))) (by decide +kernel)
theorem pr144961 : Nat.Prime 144961 :=
  certified_prime (a:=7) (f:=[(2,6),(3,1),(5,1),(151,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr151 .nil)))) (by decide +kernel)
theorem pr151051 : Nat.Prime 151051 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(5,2),(19,1),(53,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr19 (.cons pr53 .nil))))) (by decide +kernel)
theorem pr153247 : Nat.Prime 153247 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(25541,1)]) (.cons pr2 (.cons pr3 (.cons pr25541 .nil))) (by decide +kernel)
theorem pr154733 : Nat.Prime 154733 :=
  certified_prime (a:=2) (f:=[(2,2),(101,1),(383,1)]) (.cons pr2 (.cons pr101 (.cons pr383 .nil))) (by decide +kernel)
theorem pr154897 : Nat.Prime 154897 :=
  certified_prime (a:=11) (f:=[(2,4),(3,1),(7,1),(461,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr461 .nil)))) (by decide +kernel)
theorem pr165559 : Nat.Prime 165559 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(41,1),(673,1)]) (.cons pr2 (.cons pr3 (.cons pr41 (.cons pr673 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
