import SeedBudget.SevenTableParts.Part0410

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4656 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061,8191}=true := by decide +kernel

theorem hc4657 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061,5051,6121}=true := by decide +kernel

theorem hc4658 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061,5051,8191}=true := by decide +kernel

theorem hc4659 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061,6121,6143}=true := by decide +kernel

theorem hc4660 : searchClosed 47 14 {47,53,127,211,281,383,421,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4661 : searchClosed 47 14 {47,53,127,211,281,383,421,1531,3061,6121,8191,10103}=true := by decide +kernel

theorem hc4662 : searchClosed 47 14 {47,53,127,211,281,383,421,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc4663 : searchClosed 47 14 {47,53,127,211,281,383,421,1531,3061,6121,8191,13487}=true := by decide +kernel

theorem hc4664 : searchClosed 47 14 {47,53,127,211,281,383,421,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc4665 : searchClosed 47 14 {47,53,127,211,281,383,421,1531,3061,6121,8191,10103,12241}=true := by decide +kernel

theorem hc4666 : searchClosed 47 14 {47,53,127,211,281,383,421,1531,3061,6121,8191,10103,16381}=true := by decide +kernel

theorem hc4667 : searchClosed 47 14 {47,53,127,211,281,383,421,1531,3061,6121,8191,12241,13487}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
