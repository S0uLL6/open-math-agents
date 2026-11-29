import SeedBudget.SevenTableParts.Part0456

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5184 : searchClosed 48 13 {47,53,127,191,211,421,6143}=true := by decide +kernel

theorem hc5185 : searchClosed 48 13 {47,53,127,191,211,421,7577}=true := by decide +kernel

theorem hc5186 : searchClosed 48 13 {47,53,127,191,211,421,8191}=true := by decide +kernel

theorem hc5187 : searchClosed 48 13 {47,53,127,191,211,421,4583,5051}=true := by decide +kernel

theorem hc5188 : searchClosed 48 13 {47,53,127,191,211,421,4583,6143}=true := by decide +kernel

theorem hc5189 : searchClosed 48 13 {47,53,127,191,211,421,4583,8191}=true := by decide +kernel

theorem hc5190 : searchClosed 48 13 {47,53,127,191,211,421,5051,6143}=true := by decide +kernel

theorem hc5191 : searchClosed 48 13 {47,53,127,191,211,421,5051,8191}=true := by decide +kernel

theorem hc5192 : searchClosed 48 13 {47,53,127,191,211,421,6143,8191}=true := by decide +kernel

theorem hc5193 : searchClosed 48 13 {47,53,127,191,211,421,7577,8191}=true := by decide +kernel

theorem hc5194 : searchClosed 48 13 {47,53,127,191,211,421,4583,5051,8191}=true := by decide +kernel

theorem hc5195 : searchClosed 48 13 {47,53,127,191,211,421,4583,6143,8191}=true := by decide +kernel

theorem hc5196 : searchClosed 48 13 {47,53,127,191,211,421,5051,6143,8191}=true := by decide +kernel

theorem hc5197 : searchClosed 49 12 {47,53,127,191,211,421}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421}) [{47,53,127,191,211,421},{47,53,127,191,211,421,4583},{47,53,127,191,211,421,5051},{47,53,127,191,211,421,6143},{47,53,127,191,211,421,7577},{47,53,127,191,211,421,8191},{47,53,127,191,211,421,4583,5051},{47,53,127,191,211,421,4583,6143},{47,53,127,191,211,421,4583,8191},{47,53,127,191,211,421,5051,6143},{47,53,127,191,211,421,5051,8191},{47,53,127,191,211,421,6143,8191},{47,53,127,191,211,421,7577,8191},{47,53,127,191,211,421,4583,5051,8191},{47,53,127,191,211,421,4583,6143,8191},{47,53,127,191,211,421,5051,6143,8191}] (by decide +kernel) ⟨hc5181,hc5182,hc5183,hc5184,hc5185,hc5186,hc5187,hc5188,hc5189,hc5190,hc5191,hc5192,hc5193,hc5194,hc5195,hc5196,True.intro⟩

theorem hc5198 : searchClosed 50 11 {47,53,127,191,211,421}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,421}) [{47,53,127,191,211,421}] (by decide +kernel) ⟨hc5197,True.intro⟩

theorem hc5199 : searchClosed 50 11 {47,53,127,191,211,421,1151}=true := by decide +kernel

theorem hc5200 : searchClosed 48 13 {47,53,127,191,211,421,1523}=true := by decide +kernel

theorem hc5201 : searchClosed 48 13 {47,53,127,191,211,421,1523,4583}=true := by decide +kernel

theorem hc5202 : searchClosed 48 13 {47,53,127,191,211,421,1523,5051}=true := by decide +kernel

theorem hc5203 : searchClosed 48 13 {47,53,127,191,211,421,1523,6091}=true := by decide +kernel

theorem hc5204 : searchClosed 48 13 {47,53,127,191,211,421,1523,6143}=true := by decide +kernel

theorem hc5205 : searchClosed 48 13 {47,53,127,191,211,421,1523,8191}=true := by decide +kernel

theorem hc5206 : searchClosed 48 13 {47,53,127,191,211,421,1523,4583,6091}=true := by decide +kernel

theorem hc5207 : searchClosed 48 13 {47,53,127,191,211,421,1523,4583,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
