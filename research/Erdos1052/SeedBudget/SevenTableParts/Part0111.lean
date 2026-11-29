import SeedBudget.SevenTableParts.Part0110

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1944 : searchClosed 49 12 {47,53,71,281,283,1123,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,281,283,1123,3391}) [{47,53,71,281,283,1123,3391},{47,53,71,281,283,1123,3391,6781},{47,53,71,281,283,1123,3391,8191},{47,53,71,281,283,1123,3391,6781,8191}] (by decide +kernel) ⟨hc1940,hc1941,hc1942,hc1943,True.intro⟩

theorem hc1945 : searchClosed 50 11 {47,53,71,281,283,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,71,281,283,1123}) [{47,53,71,281,283,1123},{47,53,71,281,283,1123,3391}] (by decide +kernel) ⟨hc1939,hc1944,True.intro⟩

theorem hc1946 : searchClosed 51 10 {47,53,71,281,283}=true := close_split (k:=50) (L:=10) (P:={47,53,71,281,283}) [{47,53,71,281,283},{47,53,71,281,283,1123}] (by decide +kernel) ⟨hc1938,hc1945,True.intro⟩

theorem hc1947 : searchClosed 52 9 {47,53,71,281,283}=true := close_split (k:=51) (L:=9) (P:={47,53,71,281,283}) [{47,53,71,281,283}] (by decide +kernel) ⟨hc1946,True.intro⟩

theorem hc1948 : searchClosed 51 10 {47,53,71,283,317}=true := by decide +kernel

theorem hc1949 : searchClosed 48 13 {47,53,71,283,317,751}=true := by decide +kernel

theorem hc1950 : searchClosed 48 13 {47,53,71,283,317,751,6007}=true := by decide +kernel

theorem hc1951 : searchClosed 48 13 {47,53,71,283,317,751,8191}=true := by decide +kernel

theorem hc1952 : searchClosed 48 13 {47,53,71,283,317,751,6007,8191}=true := by decide +kernel

theorem hc1953 : searchClosed 49 12 {47,53,71,283,317,751}=true := close_split (k:=48) (L:=12) (P:={47,53,71,283,317,751}) [{47,53,71,283,317,751},{47,53,71,283,317,751,6007},{47,53,71,283,317,751,8191},{47,53,71,283,317,751,6007,8191}] (by decide +kernel) ⟨hc1949,hc1950,hc1951,hc1952,True.intro⟩

theorem hc1954 : searchClosed 50 11 {47,53,71,283,317,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,283,317,751}) [{47,53,71,283,317,751}] (by decide +kernel) ⟨hc1953,True.intro⟩

theorem hc1955 : searchClosed 51 10 {47,53,71,283,317,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,283,317,751}) [{47,53,71,283,317,751}] (by decide +kernel) ⟨hc1954,True.intro⟩

theorem hc1956 : searchClosed 52 9 {47,53,71,283,317}=true := close_split (k:=51) (L:=9) (P:={47,53,71,283,317}) [{47,53,71,283,317},{47,53,71,283,317,751}] (by decide +kernel) ⟨hc1948,hc1955,True.intro⟩

theorem hc1957 : searchClosed 49 12 {47,53,71,283,383}=true := by decide +kernel

theorem hc1958 : searchClosed 49 12 {47,53,71,283,383,3391}=true := by decide +kernel

theorem hc1959 : searchClosed 50 11 {47,53,71,283,383}=true := close_split (k:=49) (L:=11) (P:={47,53,71,283,383}) [{47,53,71,283,383},{47,53,71,283,383,3391}] (by decide +kernel) ⟨hc1957,hc1958,True.intro⟩

theorem hc1960 : searchClosed 49 12 {47,53,71,283,383,1531}=true := by decide +kernel

theorem hc1961 : searchClosed 49 12 {47,53,71,283,383,1531,3061}=true := by decide +kernel

theorem hc1962 : searchClosed 49 12 {47,53,71,283,383,1531,3391}=true := by decide +kernel

theorem hc1963 : searchClosed 48 13 {47,53,71,283,383,1531,3061,3391}=true := by decide +kernel

theorem hc1964 : searchClosed 48 13 {47,53,71,283,383,1531,3061,3391,6121}=true := by decide +kernel

theorem hc1965 : searchClosed 48 13 {47,53,71,283,383,1531,3061,3391,6781}=true := by decide +kernel

theorem hc1966 : searchClosed 48 13 {47,53,71,283,383,1531,3061,3391,8191}=true := by decide +kernel

theorem hc1967 : searchClosed 48 13 {47,53,71,283,383,1531,3061,3391,6121,6781}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
