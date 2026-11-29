import SeedBudget.SevenTableParts.Part0011

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc264 : searchClosed 51 10 {47,71,283,383}=true := close_split (k:=50) (L:=10) (P:={47,71,283,383}) [{47,71,283,383},{47,71,283,383,1151},{47,71,283,383,1531},{47,71,283,383,1697},{47,71,283,383,1151,1531},{47,71,283,383,1151,1697},{47,71,283,383,1531,1697},{47,71,283,383,1151,1531,1697}] (by decide +kernel) ⟨hc256,hc257,hc258,hc259,hc260,hc261,hc262,hc263,True.intro⟩

theorem hc265 : searchClosed 51 10 {47,71,283,383,563}=true := by decide +kernel

theorem hc266 : searchClosed 50 11 {47,71,283,383,751}=true := by decide +kernel

theorem hc267 : searchClosed 50 11 {47,71,283,383,751,1151}=true := by decide +kernel

theorem hc268 : searchClosed 50 11 {47,71,283,383,751,1531}=true := by decide +kernel

theorem hc269 : searchClosed 50 11 {47,71,283,383,751,1697}=true := by decide +kernel

theorem hc270 : searchClosed 50 11 {47,71,283,383,751,1151,1531}=true := by decide +kernel

theorem hc271 : searchClosed 50 11 {47,71,283,383,751,1151,1697}=true := by decide +kernel

theorem hc272 : searchClosed 50 11 {47,71,283,383,751,1531,1697}=true := by decide +kernel

theorem hc273 : searchClosed 50 11 {47,71,283,383,751,1151,1531,1697}=true := by decide +kernel

theorem hc274 : searchClosed 51 10 {47,71,283,383,751}=true := close_split (k:=50) (L:=10) (P:={47,71,283,383,751}) [{47,71,283,383,751},{47,71,283,383,751,1151},{47,71,283,383,751,1531},{47,71,283,383,751,1697},{47,71,283,383,751,1151,1531},{47,71,283,383,751,1151,1697},{47,71,283,383,751,1531,1697},{47,71,283,383,751,1151,1531,1697}] (by decide +kernel) ⟨hc266,hc267,hc268,hc269,hc270,hc271,hc272,hc273,True.intro⟩

theorem hc275 : searchClosed 51 10 {47,71,283,383,863}=true := by decide +kernel

theorem hc276 : searchClosed 51 10 {47,71,283,383,751,863}=true := by decide +kernel

theorem hc277 : searchClosed 52 9 {47,71,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,283,383}) [{47,71,283,383},{47,71,283,383,563},{47,71,283,383,751},{47,71,283,383,863},{47,71,283,383,751,863}] (by decide +kernel) ⟨hc264,hc265,hc274,hc275,hc276,True.intro⟩

theorem hc278 : searchClosed 51 10 {47,71,283,431}=true := by decide +kernel

theorem hc279 : searchClosed 51 10 {47,71,283,431,563}=true := by decide +kernel

theorem hc280 : searchClosed 51 10 {47,71,283,431,751}=true := by decide +kernel

theorem hc281 : searchClosed 52 9 {47,71,283,431}=true := close_split (k:=51) (L:=9) (P:={47,71,283,431}) [{47,71,283,431},{47,71,283,431,563},{47,71,283,431,751}] (by decide +kernel) ⟨hc278,hc279,hc280,True.intro⟩

theorem hc282 : searchClosed 51 10 {47,71,383,431}=true := by decide +kernel

theorem hc283 : searchClosed 51 10 {47,71,383,431,751}=true := by decide +kernel

theorem hc284 : searchClosed 52 9 {47,71,383,431}=true := close_split (k:=51) (L:=9) (P:={47,71,383,431}) [{47,71,383,431},{47,71,383,431,751}] (by decide +kernel) ⟨hc282,hc283,True.intro⟩

theorem hc285 : searchClosed 50 11 {47,71,281,283,383}=true := by decide +kernel

theorem hc286 : searchClosed 50 11 {47,71,281,283,383,1123}=true := by decide +kernel

theorem hc287 : searchClosed 50 11 {47,71,281,283,383,1151}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
