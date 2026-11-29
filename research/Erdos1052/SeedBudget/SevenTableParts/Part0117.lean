import SeedBudget.SevenTableParts.Part0116

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2040 : searchClosed 49 12 {47,53,71,283,383,751,1531,3061,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,283,383,751,1531,3061,3391}) [{47,53,71,283,383,751,1531,3061,3391},{47,53,71,283,383,751,1531,3061,3391,6007},{47,53,71,283,383,751,1531,3061,3391,6121},{47,53,71,283,383,751,1531,3061,3391,6781},{47,53,71,283,383,751,1531,3061,3391,8191},{47,53,71,283,383,751,1531,3061,3391,6007,6121},{47,53,71,283,383,751,1531,3061,3391,6007,6781},{47,53,71,283,383,751,1531,3061,3391,6007,8191},{47,53,71,283,383,751,1531,3061,3391,6121,6781},{47,53,71,283,383,751,1531,3061,3391,6121,8191},{47,53,71,283,383,751,1531,3061,3391,6781,8191},{47,53,71,283,383,751,1531,3061,3391,6007,6121,6781},{47,53,71,283,383,751,1531,3061,3391,6007,6121,8191},{47,53,71,283,383,751,1531,3061,3391,6007,6781,8191},{47,53,71,283,383,751,1531,3061,3391,6121,6781,8191},{47,53,71,283,383,751,1531,3061,3391,6007,6121,6781,8191}] (by decide +kernel) ⟨hc2024,hc2025,hc2026,hc2027,hc2028,hc2029,hc2030,hc2031,hc2032,hc2033,hc2034,hc2035,hc2036,hc2037,hc2038,hc2039,True.intro⟩

theorem hc2041 : searchClosed 50 11 {47,53,71,283,383,751,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,71,283,383,751,1531}) [{47,53,71,283,383,751,1531},{47,53,71,283,383,751,1531,3061},{47,53,71,283,383,751,1531,3391},{47,53,71,283,383,751,1531,3061,3391}] (by decide +kernel) ⟨hc1989,hc2014,hc2023,hc2040,True.intro⟩

theorem hc2042 : searchClosed 51 10 {47,53,71,283,383,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,283,383,751}) [{47,53,71,283,383,751},{47,53,71,283,383,751,1531}] (by decide +kernel) ⟨hc1984,hc2041,True.intro⟩

theorem hc2043 : searchClosed 52 9 {47,53,71,283,383}=true := close_split (k:=51) (L:=9) (P:={47,53,71,283,383}) [{47,53,71,283,383},{47,53,71,283,383,751}] (by decide +kernel) ⟨hc1973,hc2042,True.intro⟩

theorem hc2044 : searchClosed 53 8 {47,53,71}=true := close_split (k:=52) (L:=8) (P:={47,53,71}) [{47,53,71},{47,53,71,281},{47,53,71,283},{47,53,71,317},{47,53,71,383},{47,53,71,281,283},{47,53,71,283,317},{47,53,71,283,383}] (by decide +kernel) ⟨hc1819,hc1823,hc1889,hc1892,hc1935,hc1947,hc1956,hc2043,True.intro⟩

theorem hc2045 : searchClosed 49 12 {47,53,71,191}=true := by decide +kernel

theorem hc2046 : searchClosed 48 13 {47,53,71,191,3391}=true := by decide +kernel

theorem hc2047 : searchClosed 48 13 {47,53,71,191,3391,6673}=true := by decide +kernel

theorem hc2048 : searchClosed 48 13 {47,53,71,191,3391,6781}=true := by decide +kernel

theorem hc2049 : searchClosed 48 13 {47,53,71,191,3391,8191}=true := by decide +kernel

theorem hc2050 : searchClosed 48 13 {47,53,71,191,3391,6673,6781}=true := by decide +kernel

theorem hc2051 : searchClosed 48 13 {47,53,71,191,3391,6673,8191}=true := by decide +kernel

theorem hc2052 : searchClosed 48 13 {47,53,71,191,3391,6781,8191}=true := by decide +kernel

theorem hc2053 : searchClosed 48 13 {47,53,71,191,3391,6673,6781,8191}=true := by decide +kernel

theorem hc2054 : searchClosed 49 12 {47,53,71,191,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,191,3391}) [{47,53,71,191,3391},{47,53,71,191,3391,6673},{47,53,71,191,3391,6781},{47,53,71,191,3391,8191},{47,53,71,191,3391,6673,6781},{47,53,71,191,3391,6673,8191},{47,53,71,191,3391,6781,8191},{47,53,71,191,3391,6673,6781,8191}] (by decide +kernel) ⟨hc2046,hc2047,hc2048,hc2049,hc2050,hc2051,hc2052,hc2053,True.intro⟩

theorem hc2055 : searchClosed 50 11 {47,53,71,191}=true := close_split (k:=49) (L:=11) (P:={47,53,71,191}) [{47,53,71,191},{47,53,71,191,3391}] (by decide +kernel) ⟨hc2045,hc2054,True.intro⟩

theorem hc2056 : searchClosed 51 10 {47,53,71,191}=true := close_split (k:=50) (L:=10) (P:={47,53,71,191}) [{47,53,71,191}] (by decide +kernel) ⟨hc2055,True.intro⟩

theorem hc2057 : searchClosed 49 12 {47,53,71,191,751}=true := by decide +kernel

theorem hc2058 : searchClosed 48 13 {47,53,71,191,751,3391}=true := by decide +kernel

theorem hc2059 : searchClosed 48 13 {47,53,71,191,751,3391,6007}=true := by decide +kernel

theorem hc2060 : searchClosed 48 13 {47,53,71,191,751,3391,6781}=true := by decide +kernel

theorem hc2061 : searchClosed 48 13 {47,53,71,191,751,3391,8191}=true := by decide +kernel

theorem hc2062 : searchClosed 48 13 {47,53,71,191,751,3391,6007,6781}=true := by decide +kernel

theorem hc2063 : searchClosed 48 13 {47,53,71,191,751,3391,6007,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
