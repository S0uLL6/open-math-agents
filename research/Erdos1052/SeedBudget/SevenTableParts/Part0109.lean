import SeedBudget.SevenTableParts.Part0108

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1896 : searchClosed 50 11 {47,53,71,383,751}=true := by decide +kernel

theorem hc1897 : searchClosed 49 12 {47,53,71,383,751,1531}=true := by decide +kernel

theorem hc1898 : searchClosed 48 13 {47,53,71,383,751,1531,3061}=true := by decide +kernel

theorem hc1899 : searchClosed 48 13 {47,53,71,383,751,1531,3061,6007}=true := by decide +kernel

theorem hc1900 : searchClosed 48 13 {47,53,71,383,751,1531,3061,6121}=true := by decide +kernel

theorem hc1901 : searchClosed 48 13 {47,53,71,383,751,1531,3061,8191}=true := by decide +kernel

theorem hc1902 : searchClosed 48 13 {47,53,71,383,751,1531,3061,6007,6121}=true := by decide +kernel

theorem hc1903 : searchClosed 48 13 {47,53,71,383,751,1531,3061,6007,8191}=true := by decide +kernel

theorem hc1904 : searchClosed 48 13 {47,53,71,383,751,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1905 : searchClosed 48 13 {47,53,71,383,751,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc1906 : searchClosed 49 12 {47,53,71,383,751,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,71,383,751,1531,3061}) [{47,53,71,383,751,1531,3061},{47,53,71,383,751,1531,3061,6007},{47,53,71,383,751,1531,3061,6121},{47,53,71,383,751,1531,3061,8191},{47,53,71,383,751,1531,3061,6007,6121},{47,53,71,383,751,1531,3061,6007,8191},{47,53,71,383,751,1531,3061,6121,8191},{47,53,71,383,751,1531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc1898,hc1899,hc1900,hc1901,hc1902,hc1903,hc1904,hc1905,True.intro⟩

theorem hc1907 : searchClosed 48 13 {47,53,71,383,751,1531,3391}=true := by decide +kernel

theorem hc1908 : searchClosed 48 13 {47,53,71,383,751,1531,3391,6007}=true := by decide +kernel

theorem hc1909 : searchClosed 48 13 {47,53,71,383,751,1531,3391,6781}=true := by decide +kernel

theorem hc1910 : searchClosed 48 13 {47,53,71,383,751,1531,3391,8191}=true := by decide +kernel

theorem hc1911 : searchClosed 48 13 {47,53,71,383,751,1531,3391,6007,6781}=true := by decide +kernel

theorem hc1912 : searchClosed 48 13 {47,53,71,383,751,1531,3391,6007,8191}=true := by decide +kernel

theorem hc1913 : searchClosed 48 13 {47,53,71,383,751,1531,3391,6781,8191}=true := by decide +kernel

theorem hc1914 : searchClosed 48 13 {47,53,71,383,751,1531,3391,6007,6781,8191}=true := by decide +kernel

theorem hc1915 : searchClosed 49 12 {47,53,71,383,751,1531,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,383,751,1531,3391}) [{47,53,71,383,751,1531,3391},{47,53,71,383,751,1531,3391,6007},{47,53,71,383,751,1531,3391,6781},{47,53,71,383,751,1531,3391,8191},{47,53,71,383,751,1531,3391,6007,6781},{47,53,71,383,751,1531,3391,6007,8191},{47,53,71,383,751,1531,3391,6781,8191},{47,53,71,383,751,1531,3391,6007,6781,8191}] (by decide +kernel) ⟨hc1907,hc1908,hc1909,hc1910,hc1911,hc1912,hc1913,hc1914,True.intro⟩

theorem hc1916 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391}=true := by decide +kernel

theorem hc1917 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6007}=true := by decide +kernel

theorem hc1918 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6121}=true := by decide +kernel

theorem hc1919 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6781}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
