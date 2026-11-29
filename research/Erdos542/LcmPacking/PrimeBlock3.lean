module
public import PrimeSieve

public section
namespace Erdos542Packing.PrimeSieve

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block15 : accumulate 61001 4000 = 5509300348 := by decide +kernel
theorem block16 : accumulate 65001 4000 = 5375700361 := by decide +kernel
theorem block17 : accumulate 69001 4000 = 5107300364 := by decide +kernel
theorem block18 : accumulate 73001 4000 = 4636700349 := by decide +kernel
theorem block19 : accumulate 77001 4000 = 4514600358 := by decide +kernel

end Erdos542Packing.PrimeSieve
