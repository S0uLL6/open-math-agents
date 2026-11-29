import SeedBudget.SevenTableParts.Part0013

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc312 : searchClosed 51 10 {47,71,191,283}=true := by decide +kernel

theorem hc313 : searchClosed 51 10 {47,71,191,283,563}=true := by decide +kernel

theorem hc314 : searchClosed 51 10 {47,71,191,283,751}=true := by decide +kernel

theorem hc315 : searchClosed 51 10 {47,71,191,283,863}=true := by decide +kernel

theorem hc316 : searchClosed 51 10 {47,71,191,283,751,863}=true := by decide +kernel

theorem hc317 : searchClosed 52 9 {47,71,191,283}=true := close_split (k:=51) (L:=9) (P:={47,71,191,283}) [{47,71,191,283},{47,71,191,283,563},{47,71,191,283,751},{47,71,191,283,863},{47,71,191,283,751,863}] (by decide +kernel) ⟨hc312,hc313,hc314,hc315,hc316,True.intro⟩

theorem hc318 : searchClosed 51 10 {47,71,191,383}=true := by decide +kernel

theorem hc319 : searchClosed 51 10 {47,71,191,383,563}=true := by decide +kernel

theorem hc320 : searchClosed 51 10 {47,71,191,383,751}=true := by decide +kernel

theorem hc321 : searchClosed 52 9 {47,71,191,383}=true := close_split (k:=51) (L:=9) (P:={47,71,191,383}) [{47,71,191,383},{47,71,191,383,563},{47,71,191,383,751}] (by decide +kernel) ⟨hc318,hc319,hc320,True.intro⟩

theorem hc322 : searchClosed 52 9 {47,71,191,431}=true := by decide +kernel

theorem hc323 : searchClosed 51 10 {47,71,191,281,283}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
