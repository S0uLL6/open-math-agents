module
public import TrillionCounts32
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180418 : (Nat.divisors 1000850180418).card = 48 :=
  certified_count (f:=[(2,1),(3,2),(11,1),(251,1),(20138641,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr251 (.cons pr20138641 .nil))))) (by decide +kernel)
theorem count1000850180419 : (Nat.divisors 1000850180419).card = 2 :=
  certified_count (f:=[(1000850180419,1)]) (.cons pr1000850180419 .nil) (by decide +kernel)
theorem count1000850180420 : (Nat.divisors 1000850180420).card = 24 :=
  certified_count (f:=[(2,2),(5,1),(59,1),(848178119,1)]) (.cons pr2 (.cons pr5 (.cons pr59 (.cons pr848178119 .nil)))) (by decide +kernel)
theorem count1000850180421 : (Nat.divisors 1000850180421).card = 32 :=
  certified_count (f:=[(3,1),(7,1),(13,1),(31,1),(118261867,1)]) (.cons pr3 (.cons pr7 (.cons pr13 (.cons pr31 (.cons pr118261867 .nil))))) (by decide +kernel)
theorem count1000850180422 : (Nat.divisors 1000850180422).card = 8 :=
  certified_count (f:=[(2,1),(263,1),(1902756997,1)]) (.cons pr2 (.cons pr263 (.cons pr1902756997 .nil))) (by decide +kernel)
theorem count1000850180423 : (Nat.divisors 1000850180423).card = 24 :=
  certified_count (f:=[(29,1),(109,1),(223,2),(6367,1)]) (.cons pr29 (.cons pr109 (.cons pr223 (.cons pr6367 .nil)))) (by decide +kernel)
theorem count1000850180424 : (Nat.divisors 1000850180424).card = 32 :=
  certified_count (f:=[(2,3),(3,1),(211,1),(197640241,1)]) (.cons pr2 (.cons pr3 (.cons pr211 (.cons pr197640241 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
