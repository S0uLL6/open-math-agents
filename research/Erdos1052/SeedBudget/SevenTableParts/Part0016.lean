import SeedBudget.SevenTableParts.Part0015

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc336 : searchClosed 50 11 {47,71,191,281,283,383,1123,1697}=true := by decide +kernel

theorem hc337 : searchClosed 50 11 {47,71,191,281,283,383,1531,1697}=true := by decide +kernel

theorem hc338 : searchClosed 50 11 {47,71,191,281,283,383,1123,1531,1697}=true := by decide +kernel

theorem hc339 : searchClosed 51 10 {47,71,191,281,283,383}=true := close_split (k:=50) (L:=10) (P:={47,71,191,281,283,383}) [{47,71,191,281,283,383},{47,71,191,281,283,383,1123},{47,71,191,281,283,383,1531},{47,71,191,281,283,383,1697},{47,71,191,281,283,383,1123,1531},{47,71,191,281,283,383,1123,1697},{47,71,191,281,283,383,1531,1697},{47,71,191,281,283,383,1123,1531,1697}] (by decide +kernel) ⟨hc331,hc332,hc333,hc334,hc335,hc336,hc337,hc338,True.intro⟩

theorem hc340 : searchClosed 52 9 {47,71,191,281,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,191,281,283,383}) [{47,71,191,281,283,383}] (by decide +kernel) ⟨hc339,True.intro⟩

theorem hc341 : searchClosed 53 8 {47,71,191}=true := close_split (k:=52) (L:=8) (P:={47,71,191}) [{47,71,191},{47,71,191,281},{47,71,191,283},{47,71,191,383},{47,71,191,431},{47,71,191,281,283},{47,71,191,281,383},{47,71,191,283,383},{47,71,191,283,431},{47,71,191,281,283,383}] (by decide +kernel) ⟨hc309,hc311,hc317,hc321,hc322,hc324,hc325,hc329,hc330,hc340,True.intro⟩

theorem hc342 : searchClosed 54 7 {47,71}=true := close_split (k:=53) (L:=7) (P:={47,71}) [{47,71},{47,71,191}] (by decide +kernel) ⟨hc303,hc341,True.intro⟩

theorem hc343 : searchClosed 51 10 {47,107}=true := by decide +kernel

theorem hc344 : searchClosed 51 10 {47,107,563}=true := by decide +kernel

theorem hc345 : searchClosed 51 10 {47,107,641}=true := by decide +kernel

theorem hc346 : searchClosed 51 10 {47,107,751}=true := by decide +kernel

theorem hc347 : searchClosed 51 10 {47,107,863}=true := by decide +kernel

theorem hc348 : searchClosed 51 10 {47,107,563,641}=true := by decide +kernel

theorem hc349 : searchClosed 51 10 {47,107,641,751}=true := by decide +kernel

theorem hc350 : searchClosed 51 10 {47,107,751,863}=true := by decide +kernel

theorem hc351 : searchClosed 52 9 {47,107}=true := close_split (k:=51) (L:=9) (P:={47,107}) [{47,107},{47,107,563},{47,107,641},{47,107,751},{47,107,863},{47,107,563,641},{47,107,641,751},{47,107,751,863}] (by decide +kernel) ⟨hc343,hc344,hc345,hc346,hc347,hc348,hc349,hc350,True.intro⟩

theorem hc352 : searchClosed 52 9 {47,107,281}=true := by decide +kernel

theorem hc353 : searchClosed 52 9 {47,107,383}=true := by decide +kernel

theorem hc354 : searchClosed 52 9 {47,107,431}=true := by decide +kernel

theorem hc355 : searchClosed 52 9 {47,107,281,383}=true := by decide +kernel

theorem hc356 : searchClosed 53 8 {47,107}=true := close_split (k:=52) (L:=8) (P:={47,107}) [{47,107},{47,107,281},{47,107,383},{47,107,431},{47,107,281,383}] (by decide +kernel) ⟨hc351,hc352,hc353,hc354,hc355,True.intro⟩

theorem hc357 : searchClosed 51 10 {47,107,191}=true := by decide +kernel

theorem hc358 : searchClosed 51 10 {47,107,191,563}=true := by decide +kernel

theorem hc359 : searchClosed 51 10 {47,107,191,641}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
