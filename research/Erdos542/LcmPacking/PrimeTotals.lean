module
public import PrimeBlock0
public import PrimeBlock1
public import PrimeBlock2
public import PrimeBlock3
public import PrimeBlock4

public section
namespace Erdos542Packing.PrimeSieve

private theorem combine (lo a b u v : ℕ) (first : accumulate lo a = u)
    (next : accumulate (lo+a) b = v) : accumulate lo (a+b)=u+v :=
  (add_blocks lo a b).trans (congrArg₂ Nat.add first next)

/-- The count and the integer lower approximations share a single radix-100000 check. -/
theorem checked_score : accumulate 1001 99000 = 506721309424 := by
  have h0 := block0
  have h1 : accumulate 1001 8000 = 273116400949 :=
    combine 1001 4000 4000 207082900501 66033500448 h0 block1
  have h2 : accumulate 1001 12000 = 312695601379 :=
    combine 1001 8000 4000 273116400949 39579200430 h1 block2
  have h3 : accumulate 1001 16000 = 340396201792 :=
    combine 1001 12000 4000 312695601379 27700600413 h2 block3
  have h4 : accumulate 1001 20000 = 361529502192 :=
    combine 1001 16000 4000 340396201792 21133300400 h3 block4
  have h5 : accumulate 1001 24000 = 379067502594 :=
    combine 1001 20000 4000 361529502192 17538000402 h4 block5
  have h6 : accumulate 1001 28000 = 393553402985 :=
    combine 1001 24000 4000 379067502594 14485900391 h5 block6
  have h7 : accumulate 1001 32000 = 405958703370 :=
    combine 1001 28000 4000 393553402985 12405300385 h6 block7
  have h8 : accumulate 1001 36000 = 416951503755 :=
    combine 1001 32000 4000 405958703370 10992800385 h7 block8
  have h9 : accumulate 1001 40000 = 426379604123 :=
    combine 1001 36000 4000 416951503755 9428100368 h8 block9
  have h10 : accumulate 1001 44000 = 435304004507 :=
    combine 1001 40000 4000 426379604123 8924400384 h9 block10
  have h11 : accumulate 1001 48000 = 442946204867 :=
    combine 1001 44000 4000 435304004507 7642200360 h10 block11
  have h12 : accumulate 1001 52000 = 450248505240 :=
    combine 1001 48000 4000 442946204867 7302300373 h11 block12
  have h13 : accumulate 1001 56000 = 457027405614 :=
    combine 1001 52000 4000 450248505240 6778900374 h12 block13
  have h14 : accumulate 1001 60000 = 463167005977 :=
    combine 1001 56000 4000 457027405614 6139600363 h13 block14
  have h15 : accumulate 1001 64000 = 468676306325 :=
    combine 1001 60000 4000 463167005977 5509300348 h14 block15
  have h16 : accumulate 1001 68000 = 474052006686 :=
    combine 1001 64000 4000 468676306325 5375700361 h15 block16
  have h17 : accumulate 1001 72000 = 479159307050 :=
    combine 1001 68000 4000 474052006686 5107300364 h16 block17
  have h18 : accumulate 1001 76000 = 483796007399 :=
    combine 1001 72000 4000 479159307050 4636700349 h17 block18
  have h19 : accumulate 1001 80000 = 488310607757 :=
    combine 1001 76000 4000 483796007399 4514600358 h18 block19
  have h20 : accumulate 1001 84000 = 492537408109 :=
    combine 1001 80000 4000 488310607757 4226800352 h19 block20
  have h21 : accumulate 1001 88000 = 496453508451 :=
    combine 1001 84000 4000 492537408109 3916100342 h20 block21
  have h22 : accumulate 1001 92000 = 500446808816 :=
    combine 1001 88000 4000 496453508451 3993300365 h21 block22
  have h23 : accumulate 1001 96000 = 504135209168 :=
    combine 1001 92000 4000 500446808816 3688400352 h22 block23
  have h24 : accumulate 1001 99000 = 506721309424 :=
    combine 1001 96000 3000 504135209168 2586100256 h23 block24
  exact h24

#print axioms checked_score

end Erdos542Packing.PrimeSieve
