import SeedBudget.SevenTableParts.Part0386

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4320 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,6143,8191}=true := by decide +kernel

theorem hc4321 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,5051,6007,8191}=true := by decide +kernel

theorem hc4322 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,6007,6143,8191}=true := by decide +kernel

theorem hc4323 : searchClosed 49 12 {47,53,127,211,383,421,751,2297}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,751,2297}) [{47,53,127,211,383,421,751,2297},{47,53,127,211,383,421,751,2297,5051},{47,53,127,211,383,421,751,2297,6007},{47,53,127,211,383,421,751,2297,6143},{47,53,127,211,383,421,751,2297,8191},{47,53,127,211,383,421,751,2297,5051,6007},{47,53,127,211,383,421,751,2297,5051,8191},{47,53,127,211,383,421,751,2297,6007,6143},{47,53,127,211,383,421,751,2297,6007,8191},{47,53,127,211,383,421,751,2297,6143,8191},{47,53,127,211,383,421,751,2297,5051,6007,8191},{47,53,127,211,383,421,751,2297,6007,6143,8191}] (by decide +kernel) ⟨hc4311,hc4312,hc4313,hc4314,hc4315,hc4316,hc4317,hc4318,hc4319,hc4320,hc4321,hc4322,True.intro⟩

theorem hc4324 : searchClosed 50 11 {47,53,127,211,383,421,751}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,421,751}) [{47,53,127,211,383,421,751},{47,53,127,211,383,421,751,2297}] (by decide +kernel) ⟨hc4310,hc4323,True.intro⟩

theorem hc4325 : searchClosed 48 13 {47,53,127,211,383,421,751,1151}=true := by decide +kernel

theorem hc4326 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,4603}=true := by decide +kernel

theorem hc4327 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,6007}=true := by decide +kernel

theorem hc4328 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,8191}=true := by decide +kernel

theorem hc4329 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,4603,6007}=true := by decide +kernel

theorem hc4330 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,4603,8191}=true := by decide +kernel

theorem hc4331 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,6007,8191}=true := by decide +kernel

theorem hc4332 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,4603,6007,8191}=true := by decide +kernel

theorem hc4333 : searchClosed 49 12 {47,53,127,211,383,421,751,1151}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,751,1151}) [{47,53,127,211,383,421,751,1151},{47,53,127,211,383,421,751,1151,4603},{47,53,127,211,383,421,751,1151,6007},{47,53,127,211,383,421,751,1151,8191},{47,53,127,211,383,421,751,1151,4603,6007},{47,53,127,211,383,421,751,1151,4603,8191},{47,53,127,211,383,421,751,1151,6007,8191},{47,53,127,211,383,421,751,1151,4603,6007,8191}] (by decide +kernel) ⟨hc4325,hc4326,hc4327,hc4328,hc4329,hc4330,hc4331,hc4332,True.intro⟩

theorem hc4334 : searchClosed 50 11 {47,53,127,211,383,421,751,1151}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,421,751,1151}) [{47,53,127,211,383,421,751,1151}] (by decide +kernel) ⟨hc4333,True.intro⟩

theorem hc4335 : searchClosed 48 13 {47,53,127,211,383,421,751,1523}=true := by decide +kernel

theorem hc4336 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,5051}=true := by decide +kernel

theorem hc4337 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,6007}=true := by decide +kernel

theorem hc4338 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,6091}=true := by decide +kernel

theorem hc4339 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,6143}=true := by decide +kernel

theorem hc4340 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,8191}=true := by decide +kernel

theorem hc4341 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,5051,6007}=true := by decide +kernel

theorem hc4342 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,5051,6091}=true := by decide +kernel

theorem hc4343 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,5051,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
