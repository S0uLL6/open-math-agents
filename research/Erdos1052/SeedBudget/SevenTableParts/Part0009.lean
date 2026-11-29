import SeedBudget.SevenTableParts.Part0008

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc192 : searchClosed 52 9 {47,191,431}=true := by decide +kernel

theorem hc193 : searchClosed 52 9 {47,191,281,383}=true := by decide +kernel

theorem hc194 : searchClosed 52 9 {47,191,281,431}=true := by decide +kernel

theorem hc195 : searchClosed 52 9 {47,191,383,431}=true := by decide +kernel

theorem hc196 : searchClosed 52 9 {47,191,281,383,431}=true := by decide +kernel

theorem hc197 : searchClosed 53 8 {47,191}=true := close_split (k:=52) (L:=8) (P:={47,191}) [{47,191},{47,191,281},{47,191,383},{47,191,431},{47,191,281,383},{47,191,281,431},{47,191,383,431},{47,191,281,383,431}] (by decide +kernel) ⟨hc181,hc182,hc191,hc192,hc193,hc194,hc195,hc196,True.intro⟩

theorem hc198 : searchClosed 54 7 {47}=true := close_split (k:=53) (L:=7) (P:={47}) [{47},{47,191}] (by decide +kernel) ⟨hc169,hc197,True.intro⟩

theorem hc199 : searchClosed 51 10 {47,71}=true := by decide +kernel

theorem hc200 : searchClosed 51 10 {47,71,563}=true := by decide +kernel

theorem hc201 : searchClosed 51 10 {47,71,647}=true := by decide +kernel

theorem hc202 : searchClosed 51 10 {47,71,751}=true := by decide +kernel

theorem hc203 : searchClosed 51 10 {47,71,863}=true := by decide +kernel

theorem hc204 : searchClosed 51 10 {47,71,563,863}=true := by decide +kernel

theorem hc205 : searchClosed 51 10 {47,71,647,751}=true := by decide +kernel

theorem hc206 : searchClosed 51 10 {47,71,751,863}=true := by decide +kernel

theorem hc207 : searchClosed 52 9 {47,71}=true := close_split (k:=51) (L:=9) (P:={47,71}) [{47,71},{47,71,563},{47,71,647},{47,71,751},{47,71,863},{47,71,563,863},{47,71,647,751},{47,71,751,863}] (by decide +kernel) ⟨hc199,hc200,hc201,hc202,hc203,hc204,hc205,hc206,True.intro⟩

theorem hc208 : searchClosed 51 10 {47,71,281}=true := by decide +kernel

theorem hc209 : searchClosed 51 10 {47,71,281,863}=true := by decide +kernel

theorem hc210 : searchClosed 52 9 {47,71,281}=true := close_split (k:=51) (L:=9) (P:={47,71,281}) [{47,71,281},{47,71,281,863}] (by decide +kernel) ⟨hc208,hc209,True.intro⟩

theorem hc211 : searchClosed 51 10 {47,71,283}=true := by decide +kernel

theorem hc212 : searchClosed 51 10 {47,71,283,563}=true := by decide +kernel

theorem hc213 : searchClosed 51 10 {47,71,283,647}=true := by decide +kernel

theorem hc214 : searchClosed 51 10 {47,71,283,751}=true := by decide +kernel

theorem hc215 : searchClosed 51 10 {47,71,283,863}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
