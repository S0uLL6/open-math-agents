import SeedBudget.SevenTableParts.Part0378

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4200 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,6143,8191}=true := by decide +kernel

theorem hc4201 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,5051,6091,8191}=true := by decide +kernel

theorem hc4202 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,6091,6143,8191}=true := by decide +kernel

theorem hc4203 : searchClosed 49 12 {47,53,127,211,383,421,1523,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,1523,1531}) [{47,53,127,211,383,421,1523,1531},{47,53,127,211,383,421,1523,1531,5051},{47,53,127,211,383,421,1523,1531,6091},{47,53,127,211,383,421,1523,1531,6143},{47,53,127,211,383,421,1523,1531,8191},{47,53,127,211,383,421,1523,1531,5051,6091},{47,53,127,211,383,421,1523,1531,5051,8191},{47,53,127,211,383,421,1523,1531,6091,6143},{47,53,127,211,383,421,1523,1531,6091,8191},{47,53,127,211,383,421,1523,1531,6143,8191},{47,53,127,211,383,421,1523,1531,5051,6091,8191},{47,53,127,211,383,421,1523,1531,6091,6143,8191}] (by decide +kernel) ⟨hc4191,hc4192,hc4193,hc4194,hc4195,hc4196,hc4197,hc4198,hc4199,hc4200,hc4201,hc4202,True.intro⟩

theorem hc4204 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061}=true := by decide +kernel

theorem hc4205 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,5051}=true := by decide +kernel

theorem hc4206 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6091}=true := by decide +kernel

theorem hc4207 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6121}=true := by decide +kernel

theorem hc4208 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6143}=true := by decide +kernel

theorem hc4209 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,8191}=true := by decide +kernel

theorem hc4210 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,5051,6091}=true := by decide +kernel

theorem hc4211 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,5051,6121}=true := by decide +kernel

theorem hc4212 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,5051,8191}=true := by decide +kernel

theorem hc4213 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc4214 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6091,6143}=true := by decide +kernel

theorem hc4215 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc4216 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6121,6143}=true := by decide +kernel

theorem hc4217 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4218 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6143,8191}=true := by decide +kernel

theorem hc4219 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,5051,6091,6121}=true := by decide +kernel

theorem hc4220 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,5051,6091,8191}=true := by decide +kernel

theorem hc4221 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,5051,6121,8191}=true := by decide +kernel

theorem hc4222 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6091,6121,6143}=true := by decide +kernel

theorem hc4223 : searchClosed 48 13 {47,53,127,211,383,421,1523,1531,3061,6091,6121,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
