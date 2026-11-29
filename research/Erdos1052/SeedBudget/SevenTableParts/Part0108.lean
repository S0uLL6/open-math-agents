import SeedBudget.SevenTableParts.Part0107

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1872 : searchClosed 48 13 {47,53,71,283,751,3391,6781,6791,8191}=true := by decide +kernel

theorem hc1873 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6143,6781,8191}=true := by decide +kernel

theorem hc1874 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6781,6791,8191}=true := by decide +kernel

theorem hc1875 : searchClosed 49 12 {47,53,71,283,751,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,283,751,3391}) [{47,53,71,283,751,3391},{47,53,71,283,751,3391,6007},{47,53,71,283,751,3391,6143},{47,53,71,283,751,3391,6781},{47,53,71,283,751,3391,6791},{47,53,71,283,751,3391,8191},{47,53,71,283,751,3391,6007,6143},{47,53,71,283,751,3391,6007,6781},{47,53,71,283,751,3391,6007,6791},{47,53,71,283,751,3391,6007,8191},{47,53,71,283,751,3391,6143,6781},{47,53,71,283,751,3391,6143,8191},{47,53,71,283,751,3391,6781,6791},{47,53,71,283,751,3391,6781,8191},{47,53,71,283,751,3391,6791,8191},{47,53,71,283,751,3391,6007,6143,6781},{47,53,71,283,751,3391,6007,6143,8191},{47,53,71,283,751,3391,6007,6781,6791},{47,53,71,283,751,3391,6007,6781,8191},{47,53,71,283,751,3391,6007,6791,8191},{47,53,71,283,751,3391,6143,6781,8191},{47,53,71,283,751,3391,6781,6791,8191},{47,53,71,283,751,3391,6007,6143,6781,8191},{47,53,71,283,751,3391,6007,6781,6791,8191}] (by decide +kernel) ⟨hc1851,hc1852,hc1853,hc1854,hc1855,hc1856,hc1857,hc1858,hc1859,hc1860,hc1861,hc1862,hc1863,hc1864,hc1865,hc1866,hc1867,hc1868,hc1869,hc1870,hc1871,hc1872,hc1873,hc1874,True.intro⟩

theorem hc1876 : searchClosed 50 11 {47,53,71,283,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,283,751}) [{47,53,71,283,751},{47,53,71,283,751,2543},{47,53,71,283,751,3391}] (by decide +kernel) ⟨hc1849,hc1850,hc1875,True.intro⟩

theorem hc1877 : searchClosed 49 12 {47,53,71,283,751,1697}=true := by decide +kernel

theorem hc1878 : searchClosed 48 13 {47,53,71,283,751,1697,3391}=true := by decide +kernel

theorem hc1879 : searchClosed 48 13 {47,53,71,283,751,1697,3391,6007}=true := by decide +kernel

theorem hc1880 : searchClosed 48 13 {47,53,71,283,751,1697,3391,6781}=true := by decide +kernel

theorem hc1881 : searchClosed 48 13 {47,53,71,283,751,1697,3391,8191}=true := by decide +kernel

theorem hc1882 : searchClosed 48 13 {47,53,71,283,751,1697,3391,6007,6781}=true := by decide +kernel

theorem hc1883 : searchClosed 48 13 {47,53,71,283,751,1697,3391,6007,8191}=true := by decide +kernel

theorem hc1884 : searchClosed 48 13 {47,53,71,283,751,1697,3391,6781,8191}=true := by decide +kernel

theorem hc1885 : searchClosed 48 13 {47,53,71,283,751,1697,3391,6007,6781,8191}=true := by decide +kernel

theorem hc1886 : searchClosed 49 12 {47,53,71,283,751,1697,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,283,751,1697,3391}) [{47,53,71,283,751,1697,3391},{47,53,71,283,751,1697,3391,6007},{47,53,71,283,751,1697,3391,6781},{47,53,71,283,751,1697,3391,8191},{47,53,71,283,751,1697,3391,6007,6781},{47,53,71,283,751,1697,3391,6007,8191},{47,53,71,283,751,1697,3391,6781,8191},{47,53,71,283,751,1697,3391,6007,6781,8191}] (by decide +kernel) ⟨hc1878,hc1879,hc1880,hc1881,hc1882,hc1883,hc1884,hc1885,True.intro⟩

theorem hc1887 : searchClosed 50 11 {47,53,71,283,751,1697}=true := close_split (k:=49) (L:=11) (P:={47,53,71,283,751,1697}) [{47,53,71,283,751,1697},{47,53,71,283,751,1697,3391}] (by decide +kernel) ⟨hc1877,hc1886,True.intro⟩

theorem hc1888 : searchClosed 51 10 {47,53,71,283,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,283,751}) [{47,53,71,283,751},{47,53,71,283,751,1697}] (by decide +kernel) ⟨hc1876,hc1887,True.intro⟩

theorem hc1889 : searchClosed 52 9 {47,53,71,283}=true := close_split (k:=51) (L:=9) (P:={47,53,71,283}) [{47,53,71,283},{47,53,71,283,563},{47,53,71,283,751}] (by decide +kernel) ⟨hc1826,hc1832,hc1888,True.intro⟩

theorem hc1890 : searchClosed 51 10 {47,53,71,317}=true := by decide +kernel

theorem hc1891 : searchClosed 51 10 {47,53,71,317,751}=true := by decide +kernel

theorem hc1892 : searchClosed 52 9 {47,53,71,317}=true := close_split (k:=51) (L:=9) (P:={47,53,71,317}) [{47,53,71,317},{47,53,71,317,751}] (by decide +kernel) ⟨hc1890,hc1891,True.intro⟩

theorem hc1893 : searchClosed 50 11 {47,53,71,383}=true := by decide +kernel

theorem hc1894 : searchClosed 50 11 {47,53,71,383,1531}=true := by decide +kernel

theorem hc1895 : searchClosed 51 10 {47,53,71,383}=true := close_split (k:=50) (L:=10) (P:={47,53,71,383}) [{47,53,71,383},{47,53,71,383,1531}] (by decide +kernel) ⟨hc1893,hc1894,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
