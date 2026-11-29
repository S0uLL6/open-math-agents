module
public import PrimeSieve

public section
namespace Erdos542Packing.PrimeSieve

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block20 : accumulate 81001 4000 = 4226800352 := by decide +kernel
theorem block21 : accumulate 85001 4000 = 3916100342 := by decide +kernel
theorem block22 : accumulate 89001 4000 = 3993300365 := by decide +kernel
theorem block23 : accumulate 93001 4000 = 3688400352 := by decide +kernel
theorem block24 : accumulate 97001 3000 = 2586100256 := by decide +kernel

end Erdos542Packing.PrimeSieve
