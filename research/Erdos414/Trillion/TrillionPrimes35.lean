module
public import TrillionPrimes34
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr15865357 : Nat.Prime 15865357 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(13,1),(101701,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr101701 .nil)))) (by decide +kernel)
theorem pr17430341 : Nat.Prime 17430341 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(871517,1)]) (.cons pr2 (.cons pr5 (.cons pr871517 .nil))) (by decide +kernel)
theorem pr17471723 : Nat.Prime 17471723 :=
  certified_prime (a:=2) (f:=[(2,1),(8735861,1)]) (.cons pr2 (.cons pr8735861 .nil)) (by decide +kernel)
theorem pr17496769 : Nat.Prime 17496769 :=
  certified_prime (a:=14) (f:=[(2,6),(3,1),(91129,1)]) (.cons pr2 (.cons pr3 (.cons pr91129 .nil))) (by decide +kernel)
theorem pr19125013 : Nat.Prime 19125013 :=
  certified_prime (a:=5) (f:=[(2,2),(3,1),(271,1),(5881,1)]) (.cons pr2 (.cons pr3 (.cons pr271 (.cons pr5881 .nil)))) (by decide +kernel)
theorem pr19710311 : Nat.Prime 19710311 :=
  certified_prime (a:=11) (f:=[(2,1),(5,1),(17,1),(23,1),(71,2)]) (.cons pr2 (.cons pr5 (.cons pr17 (.cons pr23 (.cons pr71 .nil))))) (by decide +kernel)
theorem pr20123659 : Nat.Prime 20123659 :=
  certified_prime (a:=10) (f:=[(2,1),(3,2),(127,1),(8803,1)]) (.cons pr2 (.cons pr3 (.cons pr127 (.cons pr8803 .nil)))) (by decide +kernel)
theorem pr20138641 : Nat.Prime 20138641 :=
  certified_prime (a:=11) (f:=[(2,4),(3,1),(5,1),(83911,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr83911 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
