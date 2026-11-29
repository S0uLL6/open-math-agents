import SeedBudget.SevenTableParts.Part0119

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2112 : searchClosed 48 13 {47,53,71,211,6673,8191}=true := by decide +kernel

theorem hc2113 : searchClosed 48 13 {47,53,71,211,6143,6673,8191}=true := by decide +kernel

theorem hc2114 : searchClosed 49 12 {47,53,71,211}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211}) [{47,53,71,211},{47,53,71,211,6143},{47,53,71,211,6673},{47,53,71,211,8191},{47,53,71,211,6143,6673},{47,53,71,211,6143,8191},{47,53,71,211,6673,8191},{47,53,71,211,6143,6673,8191}] (by decide +kernel) ⟨hc2106,hc2107,hc2108,hc2109,hc2110,hc2111,hc2112,hc2113,True.intro⟩

theorem hc2115 : searchClosed 49 12 {47,53,71,211,2531}=true := by decide +kernel

theorem hc2116 : searchClosed 49 12 {47,53,71,211,3407}=true := by decide +kernel

theorem hc2117 : searchClosed 50 11 {47,53,71,211}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211}) [{47,53,71,211},{47,53,71,211,2531},{47,53,71,211,3407}] (by decide +kernel) ⟨hc2114,hc2115,hc2116,True.intro⟩

theorem hc2118 : searchClosed 51 10 {47,53,71,211}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211}) [{47,53,71,211}] (by decide +kernel) ⟨hc2117,True.intro⟩

theorem hc2119 : searchClosed 50 11 {47,53,71,211,563}=true := by decide +kernel

theorem hc2120 : searchClosed 51 10 {47,53,71,211,563}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,563}) [{47,53,71,211,563}] (by decide +kernel) ⟨hc2119,True.intro⟩

theorem hc2121 : searchClosed 48 13 {47,53,71,211,751}=true := by decide +kernel

theorem hc2122 : searchClosed 48 13 {47,53,71,211,751,6007}=true := by decide +kernel

theorem hc2123 : searchClosed 48 13 {47,53,71,211,751,6143}=true := by decide +kernel

theorem hc2124 : searchClosed 48 13 {47,53,71,211,751,8191}=true := by decide +kernel

theorem hc2125 : searchClosed 48 13 {47,53,71,211,751,6007,6143}=true := by decide +kernel

theorem hc2126 : searchClosed 48 13 {47,53,71,211,751,6007,8191}=true := by decide +kernel

theorem hc2127 : searchClosed 48 13 {47,53,71,211,751,6143,8191}=true := by decide +kernel

theorem hc2128 : searchClosed 48 13 {47,53,71,211,751,6007,6143,8191}=true := by decide +kernel

theorem hc2129 : searchClosed 49 12 {47,53,71,211,751}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,751}) [{47,53,71,211,751},{47,53,71,211,751,6007},{47,53,71,211,751,6143},{47,53,71,211,751,8191},{47,53,71,211,751,6007,6143},{47,53,71,211,751,6007,8191},{47,53,71,211,751,6143,8191},{47,53,71,211,751,6007,6143,8191}] (by decide +kernel) ⟨hc2121,hc2122,hc2123,hc2124,hc2125,hc2126,hc2127,hc2128,True.intro⟩

theorem hc2130 : searchClosed 49 12 {47,53,71,211,751,2531}=true := by decide +kernel

theorem hc2131 : searchClosed 49 12 {47,53,71,211,751,3407}=true := by decide +kernel

theorem hc2132 : searchClosed 50 11 {47,53,71,211,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,751}) [{47,53,71,211,751},{47,53,71,211,751,2531},{47,53,71,211,751,3407}] (by decide +kernel) ⟨hc2129,hc2130,hc2131,True.intro⟩

theorem hc2133 : searchClosed 51 10 {47,53,71,211,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,751}) [{47,53,71,211,751}] (by decide +kernel) ⟨hc2132,True.intro⟩

theorem hc2134 : searchClosed 52 9 {47,53,71,211}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211}) [{47,53,71,211},{47,53,71,211,563},{47,53,71,211,751}] (by decide +kernel) ⟨hc2118,hc2120,hc2133,True.intro⟩

theorem hc2135 : searchClosed 50 11 {47,53,71,211,281}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
