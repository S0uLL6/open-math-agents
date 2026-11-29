module
public import TrillionPrimes40
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr92261263 : Nat.Prime 92261263 :=
  certified_prime (a:=5) (f:=[(2,1),(3,1),(15376877,1)]) (.cons pr2 (.cons pr3 (.cons pr15376877 .nil))) (by decide +kernel)
theorem pr97787023 : Nat.Prime 97787023 :=
  certified_prime (a:=5) (f:=[(2,1),(3,1),(71,1),(229547,1)]) (.cons pr2 (.cons pr3 (.cons pr71 (.cons pr229547 .nil)))) (by decide +kernel)
theorem pr99616819 : Nat.Prime 99616819 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(7,1),(23,1),(103123,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr23 (.cons pr103123 .nil))))) (by decide +kernel)
theorem pr106962721 : Nat.Prime 106962721 :=
  certified_prime (a:=13) (f:=[(2,5),(3,1),(5,1),(222839,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr222839 .nil)))) (by decide +kernel)
theorem pr111702029 : Nat.Prime 111702029 :=
  certified_prime (a:=2) (f:=[(2,2),(71,1),(251,1),(1567,1)]) (.cons pr2 (.cons pr71 (.cons pr251 (.cons pr1567 .nil)))) (by decide +kernel)
theorem pr113385089 : Nat.Prime 113385089 :=
  certified_prime (a:=3) (f:=[(2,7),(885821,1)]) (.cons pr2 (.cons pr885821 .nil)) (by decide +kernel)
theorem pr118261867 : Nat.Prime 118261867 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(19710311,1)]) (.cons pr2 (.cons pr3 (.cons pr19710311 .nil))) (by decide +kernel)
theorem pr118457827 : Nat.Prime 118457827 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(827,1),(23873,1)]) (.cons pr2 (.cons pr3 (.cons pr827 (.cons pr23873 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
