import SeedBudget.HalfTableParts.Part013

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc336 : searchClosed 22 11 {47,127,191,281,383}=true := by decide +kernel

theorem hc337 : searchClosed 22 11 {47,127,191,281,383,1123}=true := by decide +kernel

theorem hc338 : searchClosed 22 11 {47,127,191,281,383,1151}=true := by decide +kernel

theorem hc339 : searchClosed 22 11 {47,127,191,281,383,1523}=true := by decide +kernel

theorem hc340 : searchClosed 22 11 {47,127,191,281,383,1531}=true := by decide +kernel

theorem hc341 : searchClosed 22 11 {47,127,191,281,383,1123,1151}=true := by decide +kernel

theorem hc342 : searchClosed 22 11 {47,127,191,281,383,1123,1523}=true := by decide +kernel

theorem hc343 : searchClosed 22 11 {47,127,191,281,383,1123,1531}=true := by decide +kernel

theorem hc344 : searchClosed 22 11 {47,127,191,281,383,1151,1531}=true := by decide +kernel

theorem hc345 : searchClosed 22 11 {47,127,191,281,383,1523,1531}=true := by decide +kernel

theorem hc346 : searchClosed 22 11 {47,127,191,281,383,1123,1151,1531}=true := by decide +kernel

theorem hc347 : searchClosed 22 11 {47,127,191,281,383,1123,1523,1531}=true := by decide +kernel

theorem hc348 : searchClosed 23 10 {47,127,191,281,383}=true := close_split (k:=22) (L:=10) (P:={47,127,191,281,383}) [{47,127,191,281,383},{47,127,191,281,383,1123},{47,127,191,281,383,1151},{47,127,191,281,383,1523},{47,127,191,281,383,1531},{47,127,191,281,383,1123,1151},{47,127,191,281,383,1123,1523},{47,127,191,281,383,1123,1531},{47,127,191,281,383,1151,1531},{47,127,191,281,383,1523,1531},{47,127,191,281,383,1123,1151,1531},{47,127,191,281,383,1123,1523,1531}] (by decide +kernel) ⟨hc336,hc337,hc338,hc339,hc340,hc341,hc342,hc343,hc344,hc345,hc346,hc347,True.intro⟩

theorem hc349 : searchClosed 23 10 {47,127,191,281,383,761}=true := by decide +kernel

theorem hc350 : searchClosed 24 9 {47,127,191,281,383}=true := close_split (k:=23) (L:=9) (P:={47,127,191,281,383}) [{47,127,191,281,383},{47,127,191,281,383,761}] (by decide +kernel) ⟨hc348,hc349,True.intro⟩

theorem hc351 : searchClosed 24 9 {47,127,191,281,431}=true := by decide +kernel

theorem hc352 : searchClosed 23 10 {47,127,191,383,431}=true := by decide +kernel

theorem hc353 : searchClosed 23 10 {47,127,191,383,431,751}=true := by decide +kernel

theorem hc354 : searchClosed 24 9 {47,127,191,383,431}=true := close_split (k:=23) (L:=9) (P:={47,127,191,383,431}) [{47,127,191,383,431},{47,127,191,383,431,751}] (by decide +kernel) ⟨hc352,hc353,True.intro⟩

theorem hc355 : searchClosed 25 8 {47,127,191}=true := close_split (k:=24) (L:=8) (P:={47,127,191}) [{47,127,191},{47,127,191,281},{47,127,191,383},{47,127,191,431},{47,127,191,281,383},{47,127,191,281,431},{47,127,191,383,431}] (by decide +kernel) ⟨hc297,hc307,hc329,hc335,hc350,hc351,hc354,True.intro⟩

theorem hc356 : searchClosed 26 7 {47,127}=true := close_split (k:=25) (L:=7) (P:={47,127}) [{47,127},{47,127,191}] (by decide +kernel) ⟨hc283,hc355,True.intro⟩

theorem hc357 : searchClosed 24 9 {47,71,107}=true := by decide +kernel

theorem hc358 : searchClosed 24 9 {47,71,107,283}=true := by decide +kernel

theorem hc359 : searchClosed 25 8 {47,71,107}=true := close_split (k:=24) (L:=8) (P:={47,71,107}) [{47,71,107},{47,71,107,283}] (by decide +kernel) ⟨hc357,hc358,True.intro⟩

end HalfForest
end Erdos1052SeedBudget
