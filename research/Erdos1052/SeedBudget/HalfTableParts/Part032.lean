import SeedBudget.HalfTableParts.Part031

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc624 : searchClosed 24 9 {47,71,127,191,283,383}=true := close_split (k:=23) (L:=9) (P:={47,71,127,191,283,383}) [{47,71,127,191,283,383},{47,71,127,191,283,383,563},{47,71,127,191,283,383,751},{47,71,127,191,283,383,761},{47,71,127,191,283,383,751,761}] (by decide +kernel) ⟨hc611,hc614,hc621,hc622,hc623,True.intro⟩

theorem hc625 : searchClosed 22 11 {47,71,127,191,281,283,383}=true := by decide +kernel

theorem hc626 : searchClosed 22 11 {47,71,127,191,281,283,383,1123}=true := by decide +kernel

theorem hc627 : searchClosed 21 12 {47,71,127,191,281,283,383,1531}=true := by decide +kernel

theorem hc628 : searchClosed 21 12 {47,71,127,191,281,283,383,1531,3061}=true := by decide +kernel

theorem hc629 : searchClosed 22 11 {47,71,127,191,281,283,383,1531}=true := close_split (k:=21) (L:=11) (P:={47,71,127,191,281,283,383,1531}) [{47,71,127,191,281,283,383,1531},{47,71,127,191,281,283,383,1531,3061}] (by decide +kernel) ⟨hc627,hc628,True.intro⟩

theorem hc630 : searchClosed 21 12 {47,71,127,191,281,283,383,1123,1531}=true := by decide +kernel

theorem hc631 : searchClosed 21 12 {47,71,127,191,281,283,383,1123,1531,3061}=true := by decide +kernel

theorem hc632 : searchClosed 22 11 {47,71,127,191,281,283,383,1123,1531}=true := close_split (k:=21) (L:=11) (P:={47,71,127,191,281,283,383,1123,1531}) [{47,71,127,191,281,283,383,1123,1531},{47,71,127,191,281,283,383,1123,1531,3061}] (by decide +kernel) ⟨hc630,hc631,True.intro⟩

theorem hc633 : searchClosed 23 10 {47,71,127,191,281,283,383}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,281,283,383}) [{47,71,127,191,281,283,383},{47,71,127,191,281,283,383,1123},{47,71,127,191,281,283,383,1531},{47,71,127,191,281,283,383,1123,1531}] (by decide +kernel) ⟨hc625,hc626,hc629,hc632,True.intro⟩

theorem hc634 : searchClosed 24 9 {47,71,127,191,281,283,383}=true := close_split (k:=23) (L:=9) (P:={47,71,127,191,281,283,383}) [{47,71,127,191,281,283,383}] (by decide +kernel) ⟨hc633,True.intro⟩

theorem hc635 : searchClosed 25 8 {47,71,127,191}=true := close_split (k:=24) (L:=8) (P:={47,71,127,191}) [{47,71,127,191},{47,71,127,191,281},{47,71,127,191,283},{47,71,127,191,383},{47,71,127,191,281,283},{47,71,127,191,281,383},{47,71,127,191,283,383},{47,71,127,191,281,283,383}] (by decide +kernel) ⟨hc546,hc553,hc573,hc589,hc598,hc604,hc624,hc634,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
