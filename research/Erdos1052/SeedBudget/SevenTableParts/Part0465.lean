import SeedBudget.SevenTableParts.Part0464

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5304 : searchClosed 47 14 {47,53,127,191,211,421,751,1523,8191,16381}=true := by decide +kernel

theorem hc5305 : searchClosed 47 14 {47,53,127,191,211,421,751,1523,8191,9011,16381}=true := by decide +kernel

theorem hc5306 : searchClosed 47 14 {47,53,127,191,211,421,751,1523,8191,9137,16381}=true := by decide +kernel

theorem hc5307 : searchClosed 47 14 {47,53,127,191,211,421,751,1523,8191,10103,16381}=true := by decide +kernel

theorem hc5308 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,421,751,1523,8191}) [{47,53,127,191,211,421,751,1523,8191},{47,53,127,191,211,421,751,1523,8191,9011},{47,53,127,191,211,421,751,1523,8191,9137},{47,53,127,191,211,421,751,1523,8191,10103},{47,53,127,191,211,421,751,1523,8191,16381},{47,53,127,191,211,421,751,1523,8191,9011,16381},{47,53,127,191,211,421,751,1523,8191,9137,16381},{47,53,127,191,211,421,751,1523,8191,10103,16381}] (by decide +kernel) ⟨hc5300,hc5301,hc5302,hc5303,hc5304,hc5305,hc5306,hc5307,True.intro⟩

theorem hc5309 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,4583,6007}=true := by decide +kernel

theorem hc5310 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,4583,6091}=true := by decide +kernel

theorem hc5311 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,4583,8191}=true := by decide +kernel

theorem hc5312 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,5051,6007}=true := by decide +kernel

theorem hc5313 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,5051,6091}=true := by decide +kernel

theorem hc5314 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,5051,8191}=true := by decide +kernel

theorem hc5315 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6007,6091}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
