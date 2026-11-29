import SeedBudget.SevenTableParts.Part0353

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3792 : searchClosed 48 13 {47,53,127,191,317,383,751,1531,3061,6121}=true := by decide +kernel

theorem hc3793 : searchClosed 48 13 {47,53,127,191,317,383,751,1531,3061,8191}=true := by decide +kernel

theorem hc3794 : searchClosed 48 13 {47,53,127,191,317,383,751,1531,3061,6007,6121}=true := by decide +kernel

theorem hc3795 : searchClosed 48 13 {47,53,127,191,317,383,751,1531,3061,6007,8191}=true := by decide +kernel

theorem hc3796 : searchClosed 48 13 {47,53,127,191,317,383,751,1531,3061,6121,8191}=true := by decide +kernel

theorem hc3797 : searchClosed 48 13 {47,53,127,191,317,383,751,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc3798 : searchClosed 49 12 {47,53,127,191,317,383,751,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,317,383,751,1531,3061}) [{47,53,127,191,317,383,751,1531,3061},{47,53,127,191,317,383,751,1531,3061,6007},{47,53,127,191,317,383,751,1531,3061,6121},{47,53,127,191,317,383,751,1531,3061,8191},{47,53,127,191,317,383,751,1531,3061,6007,6121},{47,53,127,191,317,383,751,1531,3061,6007,8191},{47,53,127,191,317,383,751,1531,3061,6121,8191},{47,53,127,191,317,383,751,1531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc3790,hc3791,hc3792,hc3793,hc3794,hc3795,hc3796,hc3797,True.intro⟩

theorem hc3799 : searchClosed 50 11 {47,53,127,191,317,383,751,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,317,383,751,1531}) [{47,53,127,191,317,383,751,1531},{47,53,127,191,317,383,751,1531,3061}] (by decide +kernel) ⟨hc3789,hc3798,True.intro⟩

theorem hc3800 : searchClosed 51 10 {47,53,127,191,317,383,751}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,317,383,751}) [{47,53,127,191,317,383,751},{47,53,127,191,317,383,751,1531}] (by decide +kernel) ⟨hc3788,hc3799,True.intro⟩

theorem hc3801 : searchClosed 52 9 {47,53,127,191,317,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,317,383}) [{47,53,127,191,317,383},{47,53,127,191,317,383,751}] (by decide +kernel) ⟨hc3787,hc3800,True.intro⟩

theorem hc3802 : searchClosed 53 8 {47,53,127,191}=true := close_split (k:=52) (L:=8) (P:={47,53,127,191}) [{47,53,127,191},{47,53,127,191,281},{47,53,127,191,317},{47,53,127,191,383},{47,53,127,191,281,317},{47,53,127,191,281,383},{47,53,127,191,317,383}] (by decide +kernel) ⟨hc3521,hc3534,hc3546,hc3744,hc3748,hc3782,hc3801,True.intro⟩

theorem hc3803 : searchClosed 50 11 {47,53,127,211}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
