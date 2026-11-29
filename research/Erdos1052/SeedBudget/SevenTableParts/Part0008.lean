import SeedBudget.SevenTableParts.Part0007

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc168 : searchClosed 52 9 {47,281,383,431}=true := by decide +kernel

theorem hc169 : searchClosed 53 8 {47}=true := close_split (k:=52) (L:=8) (P:={47}) [{47},{47,281},{47,383},{47,431},{47,281,383},{47,281,431},{47,383,431},{47,281,383,431}] (by decide +kernel) ⟨hc150,hc151,hc163,hc164,hc165,hc166,hc167,hc168,True.intro⟩

theorem hc170 : searchClosed 51 10 {47,191}=true := by decide +kernel

theorem hc171 : searchClosed 51 10 {47,191,563}=true := by decide +kernel

theorem hc172 : searchClosed 51 10 {47,191,647}=true := by decide +kernel

theorem hc173 : searchClosed 51 10 {47,191,751}=true := by decide +kernel

theorem hc174 : searchClosed 51 10 {47,191,863}=true := by decide +kernel

theorem hc175 : searchClosed 51 10 {47,191,971}=true := by decide +kernel

theorem hc176 : searchClosed 51 10 {47,191,563,647}=true := by decide +kernel

theorem hc177 : searchClosed 51 10 {47,191,563,863}=true := by decide +kernel

theorem hc178 : searchClosed 51 10 {47,191,647,751}=true := by decide +kernel

theorem hc179 : searchClosed 51 10 {47,191,751,863}=true := by decide +kernel

theorem hc180 : searchClosed 51 10 {47,191,751,971}=true := by decide +kernel

theorem hc181 : searchClosed 52 9 {47,191}=true := close_split (k:=51) (L:=9) (P:={47,191}) [{47,191},{47,191,563},{47,191,647},{47,191,751},{47,191,863},{47,191,971},{47,191,563,647},{47,191,563,863},{47,191,647,751},{47,191,751,863},{47,191,751,971}] (by decide +kernel) ⟨hc170,hc171,hc172,hc173,hc174,hc175,hc176,hc177,hc178,hc179,hc180,True.intro⟩

theorem hc182 : searchClosed 52 9 {47,191,281}=true := by decide +kernel

theorem hc183 : searchClosed 51 10 {47,191,383}=true := by decide +kernel

theorem hc184 : searchClosed 51 10 {47,191,383,563}=true := by decide +kernel

theorem hc185 : searchClosed 51 10 {47,191,383,647}=true := by decide +kernel

theorem hc186 : searchClosed 51 10 {47,191,383,751}=true := by decide +kernel

theorem hc187 : searchClosed 51 10 {47,191,383,863}=true := by decide +kernel

theorem hc188 : searchClosed 51 10 {47,191,383,563,863}=true := by decide +kernel

theorem hc189 : searchClosed 51 10 {47,191,383,647,751}=true := by decide +kernel

theorem hc190 : searchClosed 51 10 {47,191,383,751,863}=true := by decide +kernel

theorem hc191 : searchClosed 52 9 {47,191,383}=true := close_split (k:=51) (L:=9) (P:={47,191,383}) [{47,191,383},{47,191,383,563},{47,191,383,647},{47,191,383,751},{47,191,383,863},{47,191,383,563,863},{47,191,383,647,751},{47,191,383,751,863}] (by decide +kernel) ⟨hc183,hc184,hc185,hc186,hc187,hc188,hc189,hc190,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
