module
public import TrillionPrimes47
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr887278529 : Nat.Prime 887278529 :=
  certified_prime (a:=3) (f:=[(2,6),(31,1),(447217,1)]) (.cons pr2 (.cons pr31 (.cons pr447217 .nil))) (by decide +kernel)
theorem pr893616233 : Nat.Prime 893616233 :=
  certified_prime (a:=3) (f:=[(2,3),(111702029,1)]) (.cons pr2 (.cons pr111702029 .nil)) (by decide +kernel)
theorem pr927571993 : Nat.Prime 927571993 :=
  certified_prime (a:=5) (f:=[(2,3),(3,1),(38648833,1)]) (.cons pr2 (.cons pr3 (.cons pr38648833 .nil))) (by decide +kernel)
theorem pr981225667 : Nat.Prime 981225667 :=
  certified_prime (a:=3) (f:=[(2,1),(3,2),(54512537,1)]) (.cons pr2 (.cons pr3 (.cons pr54512537 .nil))) (by decide +kernel)
theorem pr1090250741 : Nat.Prime 1090250741 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(54512537,1)]) (.cons pr2 (.cons pr5 (.cons pr54512537 .nil))) (by decide +kernel)
theorem pr1146449233 : Nat.Prime 1146449233 :=
  certified_prime (a:=5) (f:=[(2,4),(3,2),(73,1),(191,1),(571,1)]) (.cons pr2 (.cons pr3 (.cons pr73 (.cons pr191 (.cons pr571 .nil))))) (by decide +kernel)
theorem pr1207298167 : Nat.Prime 1207298167 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(201216361,1)]) (.cons pr2 (.cons pr3 (.cons pr201216361 .nil))) (by decide +kernel)
theorem pr1254198221 : Nat.Prime 1254198221 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(11,1),(293,1),(19457,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr293 (.cons pr19457 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
