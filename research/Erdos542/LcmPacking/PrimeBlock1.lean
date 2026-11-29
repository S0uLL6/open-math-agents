module
public import PrimeSieve

public section
namespace Erdos542Packing.PrimeSieve

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block5 : accumulate 21001 4000 = 17538000402 := by decide +kernel
theorem block6 : accumulate 25001 4000 = 14485900391 := by decide +kernel
theorem block7 : accumulate 29001 4000 = 12405300385 := by decide +kernel
theorem block8 : accumulate 33001 4000 = 10992800385 := by decide +kernel
theorem block9 : accumulate 37001 4000 = 9428100368 := by decide +kernel

end Erdos542Packing.PrimeSieve
