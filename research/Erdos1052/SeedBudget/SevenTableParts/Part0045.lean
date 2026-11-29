import SeedBudget.SevenTableParts.Part0044

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc912 : searchClosed 50 11 {47,71,127,283,383,431,1531}=true := by decide +kernel

theorem hc913 : searchClosed 50 11 {47,71,127,283,383,431,1723}=true := by decide +kernel

theorem hc914 : searchClosed 50 11 {47,71,127,283,383,431,1531,1723}=true := by decide +kernel

theorem hc915 : searchClosed 51 10 {47,71,127,283,383,431}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,383,431}) [{47,71,127,283,383,431},{47,71,127,283,383,431,1531},{47,71,127,283,383,431,1723},{47,71,127,283,383,431,1531,1723}] (by decide +kernel) ⟨hc911,hc912,hc913,hc914,True.intro⟩

theorem hc916 : searchClosed 50 11 {47,71,127,283,383,431,751}=true := by decide +kernel

theorem hc917 : searchClosed 50 11 {47,71,127,283,383,431,751,1531}=true := by decide +kernel

theorem hc918 : searchClosed 50 11 {47,71,127,283,383,431,751,1723}=true := by decide +kernel

theorem hc919 : searchClosed 50 11 {47,71,127,283,383,431,751,1531,1723}=true := by decide +kernel

theorem hc920 : searchClosed 51 10 {47,71,127,283,383,431,751}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,383,431,751}) [{47,71,127,283,383,431,751},{47,71,127,283,383,431,751,1531},{47,71,127,283,383,431,751,1723},{47,71,127,283,383,431,751,1531,1723}] (by decide +kernel) ⟨hc916,hc917,hc918,hc919,True.intro⟩

theorem hc921 : searchClosed 52 9 {47,71,127,283,383,431}=true := close_split (k:=51) (L:=9) (P:={47,71,127,283,383,431}) [{47,71,127,283,383,431},{47,71,127,283,383,431,751}] (by decide +kernel) ⟨hc915,hc920,True.intro⟩

theorem hc922 : searchClosed 53 8 {47,71,127}=true := close_split (k:=52) (L:=8) (P:={47,71,127}) [{47,71,127},{47,71,127,281},{47,71,127,283},{47,71,127,383},{47,71,127,431},{47,71,127,281,283},{47,71,127,281,383},{47,71,127,281,431},{47,71,127,283,383},{47,71,127,283,431},{47,71,127,383,431},{47,71,127,281,283,383},{47,71,127,281,283,431},{47,71,127,283,383,431}] (by decide +kernel) ⟨hc653,hc669,hc706,hc747,hc753,hc777,hc800,hc801,hc864,hc870,hc873,hc904,hc910,hc921,True.intro⟩

theorem hc923 : searchClosed 51 10 {47,71,127,191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
