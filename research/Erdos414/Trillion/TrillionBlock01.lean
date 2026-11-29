module
public import TrillionWindow
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block01 : scan 1000 = true := by decide +kernel
end Erdos414.OrbitWidth.Trillion
