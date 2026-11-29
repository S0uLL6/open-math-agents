import SeedBudget.SevenTableParts.Part0010

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc240 : searchClosed 52 9 {47,71,281,283}=true := close_split (k:=51) (L:=9) (P:={47,71,281,283}) [{47,71,281,283},{47,71,281,283,863}] (by decide +kernel) ⟨hc238,hc239,True.intro⟩

theorem hc241 : searchClosed 50 11 {47,71,281,383}=true := by decide +kernel

theorem hc242 : searchClosed 50 11 {47,71,281,383,1123}=true := by decide +kernel

theorem hc243 : searchClosed 50 11 {47,71,281,383,1151}=true := by decide +kernel

theorem hc244 : searchClosed 50 11 {47,71,281,383,1277}=true := by decide +kernel

theorem hc245 : searchClosed 50 11 {47,71,281,383,1531}=true := by decide +kernel

theorem hc246 : searchClosed 50 11 {47,71,281,383,1123,1151}=true := by decide +kernel

theorem hc247 : searchClosed 50 11 {47,71,281,383,1123,1277}=true := by decide +kernel

theorem hc248 : searchClosed 50 11 {47,71,281,383,1123,1531}=true := by decide +kernel

theorem hc249 : searchClosed 50 11 {47,71,281,383,1151,1531}=true := by decide +kernel

theorem hc250 : searchClosed 50 11 {47,71,281,383,1277,1531}=true := by decide +kernel

theorem hc251 : searchClosed 50 11 {47,71,281,383,1123,1151,1531}=true := by decide +kernel

theorem hc252 : searchClosed 50 11 {47,71,281,383,1123,1277,1531}=true := by decide +kernel

theorem hc253 : searchClosed 51 10 {47,71,281,383}=true := close_split (k:=50) (L:=10) (P:={47,71,281,383}) [{47,71,281,383},{47,71,281,383,1123},{47,71,281,383,1151},{47,71,281,383,1277},{47,71,281,383,1531},{47,71,281,383,1123,1151},{47,71,281,383,1123,1277},{47,71,281,383,1123,1531},{47,71,281,383,1151,1531},{47,71,281,383,1277,1531},{47,71,281,383,1123,1151,1531},{47,71,281,383,1123,1277,1531}] (by decide +kernel) ⟨hc241,hc242,hc243,hc244,hc245,hc246,hc247,hc248,hc249,hc250,hc251,hc252,True.intro⟩

theorem hc254 : searchClosed 52 9 {47,71,281,383}=true := close_split (k:=51) (L:=9) (P:={47,71,281,383}) [{47,71,281,383}] (by decide +kernel) ⟨hc253,True.intro⟩

theorem hc255 : searchClosed 52 9 {47,71,281,431}=true := by decide +kernel

theorem hc256 : searchClosed 50 11 {47,71,283,383}=true := by decide +kernel

theorem hc257 : searchClosed 50 11 {47,71,283,383,1151}=true := by decide +kernel

theorem hc258 : searchClosed 50 11 {47,71,283,383,1531}=true := by decide +kernel

theorem hc259 : searchClosed 50 11 {47,71,283,383,1697}=true := by decide +kernel

theorem hc260 : searchClosed 50 11 {47,71,283,383,1151,1531}=true := by decide +kernel

theorem hc261 : searchClosed 50 11 {47,71,283,383,1151,1697}=true := by decide +kernel

theorem hc262 : searchClosed 50 11 {47,71,283,383,1531,1697}=true := by decide +kernel

theorem hc263 : searchClosed 50 11 {47,71,283,383,1151,1531,1697}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
