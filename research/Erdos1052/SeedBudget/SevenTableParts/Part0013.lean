import SeedBudget.SevenTableParts.Part0012

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc288 : searchClosed 50 11 {47,71,281,283,383,1531}=true := by decide +kernel

theorem hc289 : searchClosed 50 11 {47,71,281,283,383,1697}=true := by decide +kernel

theorem hc290 : searchClosed 50 11 {47,71,281,283,383,1123,1151}=true := by decide +kernel

theorem hc291 : searchClosed 50 11 {47,71,281,283,383,1123,1531}=true := by decide +kernel

theorem hc292 : searchClosed 50 11 {47,71,281,283,383,1123,1697}=true := by decide +kernel

theorem hc293 : searchClosed 50 11 {47,71,281,283,383,1151,1531}=true := by decide +kernel

theorem hc294 : searchClosed 50 11 {47,71,281,283,383,1531,1697}=true := by decide +kernel

theorem hc295 : searchClosed 50 11 {47,71,281,283,383,1123,1151,1531}=true := by decide +kernel

theorem hc296 : searchClosed 50 11 {47,71,281,283,383,1123,1531,1697}=true := by decide +kernel

theorem hc297 : searchClosed 51 10 {47,71,281,283,383}=true := close_split (k:=50) (L:=10) (P:={47,71,281,283,383}) [{47,71,281,283,383},{47,71,281,283,383,1123},{47,71,281,283,383,1151},{47,71,281,283,383,1531},{47,71,281,283,383,1697},{47,71,281,283,383,1123,1151},{47,71,281,283,383,1123,1531},{47,71,281,283,383,1123,1697},{47,71,281,283,383,1151,1531},{47,71,281,283,383,1531,1697},{47,71,281,283,383,1123,1151,1531},{47,71,281,283,383,1123,1531,1697}] (by decide +kernel) ⟨hc285,hc286,hc287,hc288,hc289,hc290,hc291,hc292,hc293,hc294,hc295,hc296,True.intro⟩

theorem hc298 : searchClosed 52 9 {47,71,281,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,281,283,383}) [{47,71,281,283,383}] (by decide +kernel) ⟨hc297,True.intro⟩

theorem hc299 : searchClosed 52 9 {47,71,281,283,431}=true := by decide +kernel

theorem hc300 : searchClosed 51 10 {47,71,283,383,431}=true := by decide +kernel

theorem hc301 : searchClosed 51 10 {47,71,283,383,431,751}=true := by decide +kernel

theorem hc302 : searchClosed 52 9 {47,71,283,383,431}=true := close_split (k:=51) (L:=9) (P:={47,71,283,383,431}) [{47,71,283,383,431},{47,71,283,383,431,751}] (by decide +kernel) ⟨hc300,hc301,True.intro⟩

theorem hc303 : searchClosed 53 8 {47,71}=true := close_split (k:=52) (L:=8) (P:={47,71}) [{47,71},{47,71,281},{47,71,283},{47,71,383},{47,71,431},{47,71,281,283},{47,71,281,383},{47,71,281,431},{47,71,283,383},{47,71,283,431},{47,71,383,431},{47,71,281,283,383},{47,71,281,283,431},{47,71,283,383,431}] (by decide +kernel) ⟨hc207,hc210,hc219,hc225,hc229,hc240,hc254,hc255,hc277,hc281,hc284,hc298,hc299,hc302,True.intro⟩

theorem hc304 : searchClosed 51 10 {47,71,191}=true := by decide +kernel

theorem hc305 : searchClosed 51 10 {47,71,191,563}=true := by decide +kernel

theorem hc306 : searchClosed 51 10 {47,71,191,751}=true := by decide +kernel

theorem hc307 : searchClosed 51 10 {47,71,191,863}=true := by decide +kernel

theorem hc308 : searchClosed 51 10 {47,71,191,751,863}=true := by decide +kernel

theorem hc309 : searchClosed 52 9 {47,71,191}=true := close_split (k:=51) (L:=9) (P:={47,71,191}) [{47,71,191},{47,71,191,563},{47,71,191,751},{47,71,191,863},{47,71,191,751,863}] (by decide +kernel) ⟨hc304,hc305,hc306,hc307,hc308,True.intro⟩

theorem hc310 : searchClosed 51 10 {47,71,191,281}=true := by decide +kernel

theorem hc311 : searchClosed 52 9 {47,71,191,281}=true := close_split (k:=51) (L:=9) (P:={47,71,191,281}) [{47,71,191,281}] (by decide +kernel) ⟨hc310,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
