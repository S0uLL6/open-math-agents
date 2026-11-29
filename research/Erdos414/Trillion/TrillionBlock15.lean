module
public import TrillionWindow
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15 : scan 15000 = true := by decide +kernel
end Erdos414.OrbitWidth.Trillion
