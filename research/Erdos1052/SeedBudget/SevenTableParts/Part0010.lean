import SeedBudget.SevenTableParts.Part0009

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc216 : searchClosed 51 10 {47,71,283,563,863}=true := by decide +kernel

theorem hc217 : searchClosed 51 10 {47,71,283,647,751}=true := by decide +kernel

theorem hc218 : searchClosed 51 10 {47,71,283,751,863}=true := by decide +kernel

theorem hc219 : searchClosed 52 9 {47,71,283}=true := close_split (k:=51) (L:=9) (P:={47,71,283}) [{47,71,283},{47,71,283,563},{47,71,283,647},{47,71,283,751},{47,71,283,863},{47,71,283,563,863},{47,71,283,647,751},{47,71,283,751,863}] (by decide +kernel) ⟨hc211,hc212,hc213,hc214,hc215,hc216,hc217,hc218,True.intro⟩

theorem hc220 : searchClosed 51 10 {47,71,383}=true := by decide +kernel

theorem hc221 : searchClosed 51 10 {47,71,383,563}=true := by decide +kernel

theorem hc222 : searchClosed 51 10 {47,71,383,751}=true := by decide +kernel

theorem hc223 : searchClosed 51 10 {47,71,383,863}=true := by decide +kernel

theorem hc224 : searchClosed 51 10 {47,71,383,751,863}=true := by decide +kernel

theorem hc225 : searchClosed 52 9 {47,71,383}=true := close_split (k:=51) (L:=9) (P:={47,71,383}) [{47,71,383},{47,71,383,563},{47,71,383,751},{47,71,383,863},{47,71,383,751,863}] (by decide +kernel) ⟨hc220,hc221,hc222,hc223,hc224,True.intro⟩

theorem hc226 : searchClosed 51 10 {47,71,431}=true := by decide +kernel

theorem hc227 : searchClosed 51 10 {47,71,431,563}=true := by decide +kernel

theorem hc228 : searchClosed 51 10 {47,71,431,751}=true := by decide +kernel

theorem hc229 : searchClosed 52 9 {47,71,431}=true := close_split (k:=51) (L:=9) (P:={47,71,431}) [{47,71,431},{47,71,431,563},{47,71,431,751}] (by decide +kernel) ⟨hc226,hc227,hc228,True.intro⟩

theorem hc230 : searchClosed 50 11 {47,71,281,283}=true := by decide +kernel

theorem hc231 : searchClosed 50 11 {47,71,281,283,1123}=true := by decide +kernel

theorem hc232 : searchClosed 50 11 {47,71,281,283,1151}=true := by decide +kernel

theorem hc233 : searchClosed 50 11 {47,71,281,283,1697}=true := by decide +kernel

theorem hc234 : searchClosed 50 11 {47,71,281,283,1123,1151}=true := by decide +kernel

theorem hc235 : searchClosed 50 11 {47,71,281,283,1123,1697}=true := by decide +kernel

theorem hc236 : searchClosed 50 11 {47,71,281,283,1151,1697}=true := by decide +kernel

theorem hc237 : searchClosed 50 11 {47,71,281,283,1123,1151,1697}=true := by decide +kernel

theorem hc238 : searchClosed 51 10 {47,71,281,283}=true := close_split (k:=50) (L:=10) (P:={47,71,281,283}) [{47,71,281,283},{47,71,281,283,1123},{47,71,281,283,1151},{47,71,281,283,1697},{47,71,281,283,1123,1151},{47,71,281,283,1123,1697},{47,71,281,283,1151,1697},{47,71,281,283,1123,1151,1697}] (by decide +kernel) ⟨hc230,hc231,hc232,hc233,hc234,hc235,hc236,hc237,True.intro⟩

theorem hc239 : searchClosed 51 10 {47,71,281,283,863}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
