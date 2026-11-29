import SeedBudget.SevenTableParts.Part0109

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1920 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,8191}=true := by decide +kernel

theorem hc1921 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6007,6121}=true := by decide +kernel

theorem hc1922 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6007,6781}=true := by decide +kernel

theorem hc1923 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6007,8191}=true := by decide +kernel

theorem hc1924 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6121,6781}=true := by decide +kernel

theorem hc1925 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6121,8191}=true := by decide +kernel

theorem hc1926 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6781,8191}=true := by decide +kernel

theorem hc1927 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6007,6121,6781}=true := by decide +kernel

theorem hc1928 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6007,6121,8191}=true := by decide +kernel

theorem hc1929 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6007,6781,8191}=true := by decide +kernel

theorem hc1930 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6121,6781,8191}=true := by decide +kernel

theorem hc1931 : searchClosed 48 13 {47,53,71,383,751,1531,3061,3391,6007,6121,6781,8191}=true := by decide +kernel

theorem hc1932 : searchClosed 49 12 {47,53,71,383,751,1531,3061,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,383,751,1531,3061,3391}) [{47,53,71,383,751,1531,3061,3391},{47,53,71,383,751,1531,3061,3391,6007},{47,53,71,383,751,1531,3061,3391,6121},{47,53,71,383,751,1531,3061,3391,6781},{47,53,71,383,751,1531,3061,3391,8191},{47,53,71,383,751,1531,3061,3391,6007,6121},{47,53,71,383,751,1531,3061,3391,6007,6781},{47,53,71,383,751,1531,3061,3391,6007,8191},{47,53,71,383,751,1531,3061,3391,6121,6781},{47,53,71,383,751,1531,3061,3391,6121,8191},{47,53,71,383,751,1531,3061,3391,6781,8191},{47,53,71,383,751,1531,3061,3391,6007,6121,6781},{47,53,71,383,751,1531,3061,3391,6007,6121,8191},{47,53,71,383,751,1531,3061,3391,6007,6781,8191},{47,53,71,383,751,1531,3061,3391,6121,6781,8191},{47,53,71,383,751,1531,3061,3391,6007,6121,6781,8191}] (by decide +kernel) ⟨hc1916,hc1917,hc1918,hc1919,hc1920,hc1921,hc1922,hc1923,hc1924,hc1925,hc1926,hc1927,hc1928,hc1929,hc1930,hc1931,True.intro⟩

theorem hc1933 : searchClosed 50 11 {47,53,71,383,751,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,71,383,751,1531}) [{47,53,71,383,751,1531},{47,53,71,383,751,1531,3061},{47,53,71,383,751,1531,3391},{47,53,71,383,751,1531,3061,3391}] (by decide +kernel) ⟨hc1897,hc1906,hc1915,hc1932,True.intro⟩

theorem hc1934 : searchClosed 51 10 {47,53,71,383,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,383,751}) [{47,53,71,383,751},{47,53,71,383,751,1531}] (by decide +kernel) ⟨hc1896,hc1933,True.intro⟩

theorem hc1935 : searchClosed 52 9 {47,53,71,383}=true := close_split (k:=51) (L:=9) (P:={47,53,71,383}) [{47,53,71,383},{47,53,71,383,751}] (by decide +kernel) ⟨hc1895,hc1934,True.intro⟩

theorem hc1936 : searchClosed 49 12 {47,53,71,281,283}=true := by decide +kernel

theorem hc1937 : searchClosed 49 12 {47,53,71,281,283,3391}=true := by decide +kernel

theorem hc1938 : searchClosed 50 11 {47,53,71,281,283}=true := close_split (k:=49) (L:=11) (P:={47,53,71,281,283}) [{47,53,71,281,283},{47,53,71,281,283,3391}] (by decide +kernel) ⟨hc1936,hc1937,True.intro⟩

theorem hc1939 : searchClosed 49 12 {47,53,71,281,283,1123}=true := by decide +kernel

theorem hc1940 : searchClosed 48 13 {47,53,71,281,283,1123,3391}=true := by decide +kernel

theorem hc1941 : searchClosed 48 13 {47,53,71,281,283,1123,3391,6781}=true := by decide +kernel

theorem hc1942 : searchClosed 48 13 {47,53,71,281,283,1123,3391,8191}=true := by decide +kernel

theorem hc1943 : searchClosed 48 13 {47,53,71,281,283,1123,3391,6781,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
