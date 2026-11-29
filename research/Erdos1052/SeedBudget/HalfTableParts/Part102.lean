import SeedBudget.HalfTableParts.Part101

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1800 : searchClosed 7 26 {47,53,71,127,283,3391,6781,8191,4600447,55549951}=true := close_split (k:=6) (L:=26) (P:={47,53,71,127,283,3391,6781,8191,4600447,55549951}) [{47,53,71,127,283,3391,6781,8191,4600447,55549951},{47,53,71,127,283,3391,6781,8191,4600447,55549951,98554111}] (by decide +kernel) ⟨hc1794,hc1799,True.intro⟩

theorem hc1801 : searchClosed 8 25 {47,53,71,127,283,3391,6781,8191,4600447}=true := close_split (k:=7) (L:=25) (P:={47,53,71,127,283,3391,6781,8191,4600447}) [{47,53,71,127,283,3391,6781,8191,4600447},{47,53,71,127,283,3391,6781,8191,4600447,55549951}] (by decide +kernel) ⟨hc1793,hc1800,True.intro⟩

theorem hc1802 : searchClosed 9 24 {47,53,71,127,283,3391,6781,8191,4600447}=true := close_split (k:=8) (L:=24) (P:={47,53,71,127,283,3391,6781,8191,4600447}) [{47,53,71,127,283,3391,6781,8191,4600447}] (by decide +kernel) ⟨hc1801,True.intro⟩

theorem hc1803 : searchClosed 10 23 {47,53,71,127,283,3391,6781,8191,4600447}=true := close_split (k:=9) (L:=23) (P:={47,53,71,127,283,3391,6781,8191,4600447}) [{47,53,71,127,283,3391,6781,8191,4600447}] (by decide +kernel) ⟨hc1802,True.intro⟩

theorem hc1804 : searchClosed 11 22 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=10) (L:=22) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191},{47,53,71,127,283,3391,6781,8191,4600447}] (by decide +kernel) ⟨hc1786,hc1803,True.intro⟩

theorem hc1805 : searchClosed 12 21 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=11) (L:=21) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1804,True.intro⟩

theorem hc1806 : searchClosed 13 20 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=12) (L:=20) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1805,True.intro⟩

theorem hc1807 : searchClosed 14 19 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=13) (L:=19) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1806,True.intro⟩

theorem hc1808 : searchClosed 15 18 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=14) (L:=18) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1807,True.intro⟩

theorem hc1809 : searchClosed 16 17 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1808,True.intro⟩

theorem hc1810 : searchClosed 17 16 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=16) (L:=16) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1809,True.intro⟩

theorem hc1811 : searchClosed 18 15 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=17) (L:=15) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1810,True.intro⟩

theorem hc1812 : searchClosed 19 14 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1811,True.intro⟩

theorem hc1813 : searchClosed 20 13 {47,53,71,127,283,3391,6781,8191}=true := close_split (k:=19) (L:=13) (P:={47,53,71,127,283,3391,6781,8191}) [{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1812,True.intro⟩

theorem hc1814 : searchClosed 21 12 {47,53,71,127,283,3391}=true := close_split (k:=20) (L:=12) (P:={47,53,71,127,283,3391}) [{47,53,71,127,283,3391},{47,53,71,127,283,3391,6781},{47,53,71,127,283,3391,8191},{47,53,71,127,283,3391,6781,8191}] (by decide +kernel) ⟨hc1677,hc1693,hc1774,hc1813,True.intro⟩

theorem hc1815 : searchClosed 22 11 {47,53,71,127,283}=true := close_split (k:=21) (L:=11) (P:={47,53,71,127,283}) [{47,53,71,127,283},{47,53,71,127,283,3391}] (by decide +kernel) ⟨hc1663,hc1814,True.intro⟩

theorem hc1816 : searchClosed 23 10 {47,53,71,127,283}=true := close_split (k:=22) (L:=10) (P:={47,53,71,127,283}) [{47,53,71,127,283}] (by decide +kernel) ⟨hc1815,True.intro⟩

theorem hc1817 : searchClosed 24 9 {47,53,71,127,283}=true := close_split (k:=23) (L:=9) (P:={47,53,71,127,283}) [{47,53,71,127,283}] (by decide +kernel) ⟨hc1816,True.intro⟩

theorem hc1818 : searchClosed 25 8 {47,53,71,127}=true := close_split (k:=24) (L:=8) (P:={47,53,71,127}) [{47,53,71,127},{47,53,71,127,283}] (by decide +kernel) ⟨hc1645,hc1817,True.intro⟩

theorem hc1819 : searchClosed 26 7 {47,53,71,127}=true := close_split (k:=25) (L:=7) (P:={47,53,71,127}) [{47,53,71,127}] (by decide +kernel) ⟨hc1818,True.intro⟩

theorem hc1820 : searchClosed 27 6 {47,53}=true := close_split (k:=26) (L:=6) (P:={47,53}) [{47,53},{47,53,71},{47,53,127},{47,53,71,127}] (by decide +kernel) ⟨hc903,hc955,hc1612,hc1819,True.intro⟩

theorem hc1821 : searchClosed 28 5 ∅=true := close_split (k:=27) (L:=5) (P:=∅) [∅,{47},{53},{47,53}] (by decide +kernel) ⟨hc82,hc703,hc821,hc1820,True.intro⟩

theorem hc1822 : searchClosed 29 4 ∅=true := close_split (k:=28) (L:=4) (P:=∅) [∅] (by decide +kernel) ⟨hc1821,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
