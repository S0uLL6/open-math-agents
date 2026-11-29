import SeedBudget.HalfTableParts.Part060

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1296 : searchClosed 20 13 {47,53,127,211,383,421,751,761,1531,3061,6121}=true := by decide +kernel

theorem hc1297 : searchClosed 20 13 {47,53,127,211,383,421,751,761,1531,3061,8191}=true := by decide +kernel

theorem hc1298 : searchClosed 20 13 {47,53,127,211,383,421,751,761,1531,3061,6007,6121}=true := by decide +kernel

theorem hc1299 : searchClosed 20 13 {47,53,127,211,383,421,751,761,1531,3061,6007,8191}=true := by decide +kernel

theorem hc1300 : searchClosed 20 13 {47,53,127,211,383,421,751,761,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1301 : searchClosed 20 13 {47,53,127,211,383,421,751,761,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc1302 : searchClosed 21 12 {47,53,127,211,383,421,751,761,1531,3061}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,383,421,751,761,1531,3061}) [{47,53,127,211,383,421,751,761,1531,3061},{47,53,127,211,383,421,751,761,1531,3061,6007},{47,53,127,211,383,421,751,761,1531,3061,6121},{47,53,127,211,383,421,751,761,1531,3061,8191},{47,53,127,211,383,421,751,761,1531,3061,6007,6121},{47,53,127,211,383,421,751,761,1531,3061,6007,8191},{47,53,127,211,383,421,751,761,1531,3061,6121,8191},{47,53,127,211,383,421,751,761,1531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc1294,hc1295,hc1296,hc1297,hc1298,hc1299,hc1300,hc1301,True.intro⟩

theorem hc1303 : searchClosed 22 11 {47,53,127,211,383,421,751,761,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,383,421,751,761,1531}) [{47,53,127,211,383,421,751,761,1531},{47,53,127,211,383,421,751,761,1531,3061}] (by decide +kernel) ⟨hc1293,hc1302,True.intro⟩

theorem hc1304 : searchClosed 23 10 {47,53,127,211,383,421,751,761}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,383,421,751,761}) [{47,53,127,211,383,421,751,761},{47,53,127,211,383,421,751,761,1531}] (by decide +kernel) ⟨hc1292,hc1303,True.intro⟩

theorem hc1305 : searchClosed 24 9 {47,53,127,211,383,421}=true := close_split (k:=23) (L:=9) (P:={47,53,127,211,383,421}) [{47,53,127,211,383,421},{47,53,127,211,383,421,563},{47,53,127,211,383,421,751},{47,53,127,211,383,421,761},{47,53,127,211,383,421,751,761}] (by decide +kernel) ⟨hc1185,hc1194,hc1286,hc1291,hc1304,True.intro⟩

theorem hc1306 : searchClosed 22 11 {47,53,127,211,281,383,421}=true := by decide +kernel

theorem hc1307 : searchClosed 22 11 {47,53,127,211,281,383,421,1123}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
