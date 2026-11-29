import SeedBudget.SevenTableParts.Part0045

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc924 : searchClosed 51 10 {47,71,127,191,563}=true := by decide +kernel

theorem hc925 : searchClosed 51 10 {47,71,127,191,751}=true := by decide +kernel

theorem hc926 : searchClosed 51 10 {47,71,127,191,761}=true := by decide +kernel

theorem hc927 : searchClosed 51 10 {47,71,127,191,863}=true := by decide +kernel

theorem hc928 : searchClosed 51 10 {47,71,127,191,563,761}=true := by decide +kernel

theorem hc929 : searchClosed 51 10 {47,71,127,191,751,761}=true := by decide +kernel

theorem hc930 : searchClosed 51 10 {47,71,127,191,751,863}=true := by decide +kernel

theorem hc931 : searchClosed 52 9 {47,71,127,191}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191}) [{47,71,127,191},{47,71,127,191,563},{47,71,127,191,751},{47,71,127,191,761},{47,71,127,191,863},{47,71,127,191,563,761},{47,71,127,191,751,761},{47,71,127,191,751,863}] (by decide +kernel) ⟨hc923,hc924,hc925,hc926,hc927,hc928,hc929,hc930,True.intro⟩

theorem hc932 : searchClosed 50 11 {47,71,127,191,281}=true := by decide +kernel

theorem hc933 : searchClosed 50 11 {47,71,127,191,281,1123}=true := by decide +kernel

theorem hc934 : searchClosed 50 11 {47,71,127,191,281,1151}=true := by decide +kernel

theorem hc935 : searchClosed 50 11 {47,71,127,191,281,1277}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
