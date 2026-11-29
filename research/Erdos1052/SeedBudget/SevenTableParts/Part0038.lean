import SeedBudget.SevenTableParts.Part0037

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc828 : searchClosed 50 11 {47,71,127,283,383,751}=true := by decide +kernel

theorem hc829 : searchClosed 50 11 {47,71,127,283,383,751,1151}=true := by decide +kernel

theorem hc830 : searchClosed 50 11 {47,71,127,283,383,751,1523}=true := by decide +kernel

theorem hc831 : searchClosed 50 11 {47,71,127,283,383,751,1531}=true := by decide +kernel

theorem hc832 : searchClosed 50 11 {47,71,127,283,383,751,1697}=true := by decide +kernel

theorem hc833 : searchClosed 50 11 {47,71,127,283,383,751,1151,1523}=true := by decide +kernel

theorem hc834 : searchClosed 50 11 {47,71,127,283,383,751,1151,1531}=true := by decide +kernel

theorem hc835 : searchClosed 50 11 {47,71,127,283,383,751,1151,1697}=true := by decide +kernel

theorem hc836 : searchClosed 50 11 {47,71,127,283,383,751,1523,1531}=true := by decide +kernel

theorem hc837 : searchClosed 50 11 {47,71,127,283,383,751,1523,1697}=true := by decide +kernel

theorem hc838 : searchClosed 50 11 {47,71,127,283,383,751,1531,1697}=true := by decide +kernel

theorem hc839 : searchClosed 50 11 {47,71,127,283,383,751,1151,1523,1531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
