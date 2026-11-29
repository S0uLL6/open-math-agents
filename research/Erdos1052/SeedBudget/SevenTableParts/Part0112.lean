import SeedBudget.SevenTableParts.Part0111

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1968 : searchClosed 48 13 {47,53,71,283,383,1531,3061,3391,6121,8191}=true := by decide +kernel

theorem hc1969 : searchClosed 48 13 {47,53,71,283,383,1531,3061,3391,6781,8191}=true := by decide +kernel

theorem hc1970 : searchClosed 48 13 {47,53,71,283,383,1531,3061,3391,6121,6781,8191}=true := by decide +kernel

theorem hc1971 : searchClosed 49 12 {47,53,71,283,383,1531,3061,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,283,383,1531,3061,3391}) [{47,53,71,283,383,1531,3061,3391},{47,53,71,283,383,1531,3061,3391,6121},{47,53,71,283,383,1531,3061,3391,6781},{47,53,71,283,383,1531,3061,3391,8191},{47,53,71,283,383,1531,3061,3391,6121,6781},{47,53,71,283,383,1531,3061,3391,6121,8191},{47,53,71,283,383,1531,3061,3391,6781,8191},{47,53,71,283,383,1531,3061,3391,6121,6781,8191}] (by decide +kernel) ⟨hc1963,hc1964,hc1965,hc1966,hc1967,hc1968,hc1969,hc1970,True.intro⟩

theorem hc1972 : searchClosed 50 11 {47,53,71,283,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,71,283,383,1531}) [{47,53,71,283,383,1531},{47,53,71,283,383,1531,3061},{47,53,71,283,383,1531,3391},{47,53,71,283,383,1531,3061,3391}] (by decide +kernel) ⟨hc1960,hc1961,hc1962,hc1971,True.intro⟩

theorem hc1973 : searchClosed 51 10 {47,53,71,283,383}=true := close_split (k:=50) (L:=10) (P:={47,53,71,283,383}) [{47,53,71,283,383},{47,53,71,283,383,1531}] (by decide +kernel) ⟨hc1959,hc1972,True.intro⟩

theorem hc1974 : searchClosed 49 12 {47,53,71,283,383,751}=true := by decide +kernel

theorem hc1975 : searchClosed 48 13 {47,53,71,283,383,751,3391}=true := by decide +kernel

theorem hc1976 : searchClosed 48 13 {47,53,71,283,383,751,3391,6007}=true := by decide +kernel

theorem hc1977 : searchClosed 48 13 {47,53,71,283,383,751,3391,6781}=true := by decide +kernel

theorem hc1978 : searchClosed 48 13 {47,53,71,283,383,751,3391,8191}=true := by decide +kernel

theorem hc1979 : searchClosed 48 13 {47,53,71,283,383,751,3391,6007,6781}=true := by decide +kernel

theorem hc1980 : searchClosed 48 13 {47,53,71,283,383,751,3391,6007,8191}=true := by decide +kernel

theorem hc1981 : searchClosed 48 13 {47,53,71,283,383,751,3391,6781,8191}=true := by decide +kernel

theorem hc1982 : searchClosed 48 13 {47,53,71,283,383,751,3391,6007,6781,8191}=true := by decide +kernel

theorem hc1983 : searchClosed 49 12 {47,53,71,283,383,751,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,283,383,751,3391}) [{47,53,71,283,383,751,3391},{47,53,71,283,383,751,3391,6007},{47,53,71,283,383,751,3391,6781},{47,53,71,283,383,751,3391,8191},{47,53,71,283,383,751,3391,6007,6781},{47,53,71,283,383,751,3391,6007,8191},{47,53,71,283,383,751,3391,6781,8191},{47,53,71,283,383,751,3391,6007,6781,8191}] (by decide +kernel) ⟨hc1975,hc1976,hc1977,hc1978,hc1979,hc1980,hc1981,hc1982,True.intro⟩

theorem hc1984 : searchClosed 50 11 {47,53,71,283,383,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,283,383,751}) [{47,53,71,283,383,751},{47,53,71,283,383,751,3391}] (by decide +kernel) ⟨hc1974,hc1983,True.intro⟩

theorem hc1985 : searchClosed 48 13 {47,53,71,283,383,751,1531}=true := by decide +kernel

theorem hc1986 : searchClosed 48 13 {47,53,71,283,383,751,1531,6007}=true := by decide +kernel

theorem hc1987 : searchClosed 48 13 {47,53,71,283,383,751,1531,8191}=true := by decide +kernel

theorem hc1988 : searchClosed 48 13 {47,53,71,283,383,751,1531,6007,8191}=true := by decide +kernel

theorem hc1989 : searchClosed 49 12 {47,53,71,283,383,751,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,71,283,383,751,1531}) [{47,53,71,283,383,751,1531},{47,53,71,283,383,751,1531,6007},{47,53,71,283,383,751,1531,8191},{47,53,71,283,383,751,1531,6007,8191}] (by decide +kernel) ⟨hc1985,hc1986,hc1987,hc1988,True.intro⟩

theorem hc1990 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061}=true := by decide +kernel

theorem hc1991 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,6007}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
