import SeedBudget.SevenTableParts.Part0106

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1848 : searchClosed 48 13 {47,53,71,283,751,6007,6791,8191}=true := by decide +kernel

theorem hc1849 : searchClosed 49 12 {47,53,71,283,751}=true := close_split (k:=48) (L:=12) (P:={47,53,71,283,751}) [{47,53,71,283,751},{47,53,71,283,751,5087},{47,53,71,283,751,6007},{47,53,71,283,751,6143},{47,53,71,283,751,6791},{47,53,71,283,751,8191},{47,53,71,283,751,5087,6007},{47,53,71,283,751,5087,8191},{47,53,71,283,751,6007,6143},{47,53,71,283,751,6007,6791},{47,53,71,283,751,6007,8191},{47,53,71,283,751,6143,8191},{47,53,71,283,751,6791,8191},{47,53,71,283,751,5087,6007,8191},{47,53,71,283,751,6007,6143,8191},{47,53,71,283,751,6007,6791,8191}] (by decide +kernel) ⟨hc1833,hc1834,hc1835,hc1836,hc1837,hc1838,hc1839,hc1840,hc1841,hc1842,hc1843,hc1844,hc1845,hc1846,hc1847,hc1848,True.intro⟩

theorem hc1850 : searchClosed 49 12 {47,53,71,283,751,2543}=true := by decide +kernel

theorem hc1851 : searchClosed 48 13 {47,53,71,283,751,3391}=true := by decide +kernel

theorem hc1852 : searchClosed 48 13 {47,53,71,283,751,3391,6007}=true := by decide +kernel

theorem hc1853 : searchClosed 48 13 {47,53,71,283,751,3391,6143}=true := by decide +kernel

theorem hc1854 : searchClosed 48 13 {47,53,71,283,751,3391,6781}=true := by decide +kernel

theorem hc1855 : searchClosed 48 13 {47,53,71,283,751,3391,6791}=true := by decide +kernel

theorem hc1856 : searchClosed 48 13 {47,53,71,283,751,3391,8191}=true := by decide +kernel

theorem hc1857 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6143}=true := by decide +kernel

theorem hc1858 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6781}=true := by decide +kernel

theorem hc1859 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6791}=true := by decide +kernel

theorem hc1860 : searchClosed 48 13 {47,53,71,283,751,3391,6007,8191}=true := by decide +kernel

theorem hc1861 : searchClosed 48 13 {47,53,71,283,751,3391,6143,6781}=true := by decide +kernel

theorem hc1862 : searchClosed 48 13 {47,53,71,283,751,3391,6143,8191}=true := by decide +kernel

theorem hc1863 : searchClosed 48 13 {47,53,71,283,751,3391,6781,6791}=true := by decide +kernel

theorem hc1864 : searchClosed 48 13 {47,53,71,283,751,3391,6781,8191}=true := by decide +kernel

theorem hc1865 : searchClosed 48 13 {47,53,71,283,751,3391,6791,8191}=true := by decide +kernel

theorem hc1866 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6143,6781}=true := by decide +kernel

theorem hc1867 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6143,8191}=true := by decide +kernel

theorem hc1868 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6781,6791}=true := by decide +kernel

theorem hc1869 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6781,8191}=true := by decide +kernel

theorem hc1870 : searchClosed 48 13 {47,53,71,283,751,3391,6007,6791,8191}=true := by decide +kernel

theorem hc1871 : searchClosed 48 13 {47,53,71,283,751,3391,6143,6781,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
