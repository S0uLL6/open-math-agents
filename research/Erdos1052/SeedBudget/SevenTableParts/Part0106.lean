import SeedBudget.SevenTableParts.Part0105

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1824 : searchClosed 50 11 {47,53,71,283}=true := by decide +kernel

theorem hc1825 : searchClosed 50 11 {47,53,71,283,1697}=true := by decide +kernel

theorem hc1826 : searchClosed 51 10 {47,53,71,283}=true := close_split (k:=50) (L:=10) (P:={47,53,71,283}) [{47,53,71,283},{47,53,71,283,1697}] (by decide +kernel) ⟨hc1824,hc1825,True.intro⟩

theorem hc1827 : searchClosed 49 12 {47,53,71,283,563}=true := by decide +kernel

theorem hc1828 : searchClosed 49 12 {47,53,71,283,563,2251}=true := by decide +kernel

theorem hc1829 : searchClosed 49 12 {47,53,71,283,563,3391}=true := by decide +kernel

theorem hc1830 : searchClosed 49 12 {47,53,71,283,563,2251,3391}=true := by decide +kernel

theorem hc1831 : searchClosed 50 11 {47,53,71,283,563}=true := close_split (k:=49) (L:=11) (P:={47,53,71,283,563}) [{47,53,71,283,563},{47,53,71,283,563,2251},{47,53,71,283,563,3391},{47,53,71,283,563,2251,3391}] (by decide +kernel) ⟨hc1827,hc1828,hc1829,hc1830,True.intro⟩

theorem hc1832 : searchClosed 51 10 {47,53,71,283,563}=true := close_split (k:=50) (L:=10) (P:={47,53,71,283,563}) [{47,53,71,283,563}] (by decide +kernel) ⟨hc1831,True.intro⟩

theorem hc1833 : searchClosed 48 13 {47,53,71,283,751}=true := by decide +kernel

theorem hc1834 : searchClosed 48 13 {47,53,71,283,751,5087}=true := by decide +kernel

theorem hc1835 : searchClosed 48 13 {47,53,71,283,751,6007}=true := by decide +kernel

theorem hc1836 : searchClosed 48 13 {47,53,71,283,751,6143}=true := by decide +kernel

theorem hc1837 : searchClosed 48 13 {47,53,71,283,751,6791}=true := by decide +kernel

theorem hc1838 : searchClosed 48 13 {47,53,71,283,751,8191}=true := by decide +kernel

theorem hc1839 : searchClosed 48 13 {47,53,71,283,751,5087,6007}=true := by decide +kernel

theorem hc1840 : searchClosed 48 13 {47,53,71,283,751,5087,8191}=true := by decide +kernel

theorem hc1841 : searchClosed 48 13 {47,53,71,283,751,6007,6143}=true := by decide +kernel

theorem hc1842 : searchClosed 48 13 {47,53,71,283,751,6007,6791}=true := by decide +kernel

theorem hc1843 : searchClosed 48 13 {47,53,71,283,751,6007,8191}=true := by decide +kernel

theorem hc1844 : searchClosed 48 13 {47,53,71,283,751,6143,8191}=true := by decide +kernel

theorem hc1845 : searchClosed 48 13 {47,53,71,283,751,6791,8191}=true := by decide +kernel

theorem hc1846 : searchClosed 48 13 {47,53,71,283,751,5087,6007,8191}=true := by decide +kernel

theorem hc1847 : searchClosed 48 13 {47,53,71,283,751,6007,6143,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
