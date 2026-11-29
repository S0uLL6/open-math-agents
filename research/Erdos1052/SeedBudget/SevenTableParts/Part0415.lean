import SeedBudget.SevenTableParts.Part0414

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4704 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061,8191}=true := by decide +kernel

theorem hc4705 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061,5051,6121}=true := by decide +kernel

theorem hc4706 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061,5051,8191}=true := by decide +kernel

theorem hc4707 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061,6121,6143}=true := by decide +kernel

theorem hc4708 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061,6121,6737}=true := by decide +kernel

theorem hc4709 : searchClosed 47 14 {47,53,127,211,281,383,421,1123,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4710 : searchClosed 47 14 {47,53,127,211,281,383,421,1123,1531,3061,6121,8191,10103}=true := by decide +kernel

theorem hc4711 : searchClosed 47 14 {47,53,127,211,281,383,421,1123,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc4712 : searchClosed 47 14 {47,53,127,211,281,383,421,1123,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc4713 : searchClosed 47 14 {47,53,127,211,281,383,421,1123,1531,3061,6121,8191,10103,12241}=true := by decide +kernel

theorem hc4714 : searchClosed 47 14 {47,53,127,211,281,383,421,1123,1531,3061,6121,8191,10103,16381}=true := by decide +kernel

theorem hc4715 : searchClosed 47 14 {47,53,127,211,281,383,421,1123,1531,3061,6121,8191,12241,16381}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
