module
public import PrimeSieve

public section
namespace Erdos542Packing.PrimeSieve

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block10 : accumulate 41001 4000 = 8924400384 := by decide +kernel
theorem block11 : accumulate 45001 4000 = 7642200360 := by decide +kernel
theorem block12 : accumulate 49001 4000 = 7302300373 := by decide +kernel
theorem block13 : accumulate 53001 4000 = 6778900374 := by decide +kernel
theorem block14 : accumulate 57001 4000 = 6139600363 := by decide +kernel

end Erdos542Packing.PrimeSieve
