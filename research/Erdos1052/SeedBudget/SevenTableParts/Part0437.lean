import SeedBudget.SevenTableParts.Part0436

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5004 : searchClosed 48 13 {47,53,127,191,211,383,563,1531,2251,3061,6121}=true := by decide +kernel

theorem hc5005 : searchClosed 48 13 {47,53,127,191,211,383,563,1531,2251,3061,8191}=true := by decide +kernel

theorem hc5006 : searchClosed 47 14 {47,53,127,191,211,383,563,1531,2251,3061,6121,8191}=true := by decide +kernel

theorem hc5007 : searchClosed 47 14 {47,53,127,191,211,383,563,1531,2251,3061,6121,8191,12241}=true := by decide +kernel

theorem hc5008 : searchClosed 47 14 {47,53,127,191,211,383,563,1531,2251,3061,6121,8191,16381}=true := by decide +kernel

theorem hc5009 : searchClosed 47 14 {47,53,127,191,211,383,563,1531,2251,3061,6121,8191,12241,16381}=true := by decide +kernel

theorem hc5010 : searchClosed 48 13 {47,53,127,191,211,383,563,1531,2251,3061,6121,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,563,1531,2251,3061,6121,8191}) [{47,53,127,191,211,383,563,1531,2251,3061,6121,8191},{47,53,127,191,211,383,563,1531,2251,3061,6121,8191,12241},{47,53,127,191,211,383,563,1531,2251,3061,6121,8191,16381},{47,53,127,191,211,383,563,1531,2251,3061,6121,8191,12241,16381}] (by decide +kernel) ⟨hc5006,hc5007,hc5008,hc5009,True.intro⟩

theorem hc5011 : searchClosed 49 12 {47,53,127,191,211,383,563,1531,2251,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,563,1531,2251,3061}) [{47,53,127,191,211,383,563,1531,2251,3061},{47,53,127,191,211,383,563,1531,2251,3061,6121},{47,53,127,191,211,383,563,1531,2251,3061,8191},{47,53,127,191,211,383,563,1531,2251,3061,6121,8191}] (by decide +kernel) ⟨hc5003,hc5004,hc5005,hc5010,True.intro⟩

theorem hc5012 : searchClosed 50 11 {47,53,127,191,211,383,563,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,563,1531}) [{47,53,127,191,211,383,563,1531},{47,53,127,191,211,383,563,1531,2251},{47,53,127,191,211,383,563,1531,3061},{47,53,127,191,211,383,563,1531,2251,3061}] (by decide +kernel) ⟨hc4988,hc4989,hc5002,hc5011,True.intro⟩

theorem hc5013 : searchClosed 51 10 {47,53,127,191,211,383,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,383,563}) [{47,53,127,191,211,383,563},{47,53,127,191,211,383,563,1531}] (by decide +kernel) ⟨hc4985,hc5012,True.intro⟩

theorem hc5014 : searchClosed 48 13 {47,53,127,191,211,383,751}=true := by decide +kernel

theorem hc5015 : searchClosed 48 13 {47,53,127,191,211,383,751,4583}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
