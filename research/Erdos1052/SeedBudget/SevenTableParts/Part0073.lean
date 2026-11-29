import SeedBudget.SevenTableParts.Part0072

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1248 : searchClosed 50 11 {47,107,127,751,1283}=true := by decide +kernel

theorem hc1249 : searchClosed 50 11 {47,107,127,751,1523}=true := by decide +kernel

theorem hc1250 : searchClosed 50 11 {47,107,127,751,1151,1283}=true := by decide +kernel

theorem hc1251 : searchClosed 50 11 {47,107,127,751,1151,1523}=true := by decide +kernel

theorem hc1252 : searchClosed 50 11 {47,107,127,751,1283,1523}=true := by decide +kernel

theorem hc1253 : searchClosed 51 10 {47,107,127,751}=true := close_split (k:=50) (L:=10) (P:={47,107,127,751}) [{47,107,127,751},{47,107,127,751,1151},{47,107,127,751,1283},{47,107,127,751,1523},{47,107,127,751,1151,1283},{47,107,127,751,1151,1523},{47,107,127,751,1283,1523}] (by decide +kernel) ⟨hc1246,hc1247,hc1248,hc1249,hc1250,hc1251,hc1252,True.intro⟩

theorem hc1254 : searchClosed 51 10 {47,107,127,761}=true := by decide +kernel

theorem hc1255 : searchClosed 51 10 {47,107,127,863}=true := by decide +kernel

theorem hc1256 : searchClosed 51 10 {47,107,127,563,641}=true := by decide +kernel

theorem hc1257 : searchClosed 51 10 {47,107,127,563,761}=true := by decide +kernel

theorem hc1258 : searchClosed 51 10 {47,107,127,641,751}=true := by decide +kernel

theorem hc1259 : searchClosed 51 10 {47,107,127,641,761}=true := by decide +kernel

theorem hc1260 : searchClosed 51 10 {47,107,127,751,761}=true := by decide +kernel

theorem hc1261 : searchClosed 51 10 {47,107,127,751,863}=true := by decide +kernel

theorem hc1262 : searchClosed 51 10 {47,107,127,563,641,761}=true := by decide +kernel

theorem hc1263 : searchClosed 51 10 {47,107,127,641,751,761}=true := by decide +kernel

theorem hc1264 : searchClosed 52 9 {47,107,127}=true := close_split (k:=51) (L:=9) (P:={47,107,127}) [{47,107,127},{47,107,127,563},{47,107,127,641},{47,107,127,751},{47,107,127,761},{47,107,127,863},{47,107,127,563,641},{47,107,127,563,761},{47,107,127,641,751},{47,107,127,641,761},{47,107,127,751,761},{47,107,127,751,863},{47,107,127,563,641,761},{47,107,127,641,751,761}] (by decide +kernel) ⟨hc1243,hc1244,hc1245,hc1253,hc1254,hc1255,hc1256,hc1257,hc1258,hc1259,hc1260,hc1261,hc1262,hc1263,True.intro⟩

theorem hc1265 : searchClosed 50 11 {47,107,127,281}=true := by decide +kernel

theorem hc1266 : searchClosed 50 11 {47,107,127,281,1123}=true := by decide +kernel

theorem hc1267 : searchClosed 50 11 {47,107,127,281,1151}=true := by decide +kernel

theorem hc1268 : searchClosed 50 11 {47,107,127,281,1283}=true := by decide +kernel

theorem hc1269 : searchClosed 50 11 {47,107,127,281,1523}=true := by decide +kernel

theorem hc1270 : searchClosed 50 11 {47,107,127,281,1123,1151}=true := by decide +kernel

theorem hc1271 : searchClosed 50 11 {47,107,127,281,1123,1283}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
