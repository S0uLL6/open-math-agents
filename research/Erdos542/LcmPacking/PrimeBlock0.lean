module
public import PrimeSieve

public section
namespace Erdos542Packing.PrimeSieve

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block0 : accumulate 1001 4000 = 207082900501 := by decide +kernel
theorem block1 : accumulate 5001 4000 = 66033500448 := by decide +kernel
theorem block2 : accumulate 9001 4000 = 39579200430 := by decide +kernel
theorem block3 : accumulate 13001 4000 = 27700600413 := by decide +kernel
theorem block4 : accumulate 17001 4000 = 21133300400 := by decide +kernel

end Erdos542Packing.PrimeSieve
