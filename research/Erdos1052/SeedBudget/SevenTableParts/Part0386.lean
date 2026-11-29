import SeedBudget.SevenTableParts.Part0385

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4308 : searchClosed 48 13 {47,53,127,211,383,421,751,6007,7577,8191}=true := by decide +kernel

theorem hc4309 : searchClosed 48 13 {47,53,127,211,383,421,751,5051,6007,6143,8191}=true := by decide +kernel

theorem hc4310 : searchClosed 49 12 {47,53,127,211,383,421,751}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,751}) [{47,53,127,211,383,421,751},{47,53,127,211,383,421,751,5051},{47,53,127,211,383,421,751,6007},{47,53,127,211,383,421,751,6143},{47,53,127,211,383,421,751,7577},{47,53,127,211,383,421,751,8191},{47,53,127,211,383,421,751,5051,6007},{47,53,127,211,383,421,751,5051,6143},{47,53,127,211,383,421,751,5051,8191},{47,53,127,211,383,421,751,6007,6143},{47,53,127,211,383,421,751,6007,7577},{47,53,127,211,383,421,751,6007,8191},{47,53,127,211,383,421,751,6143,8191},{47,53,127,211,383,421,751,7577,8191},{47,53,127,211,383,421,751,5051,6007,6143},{47,53,127,211,383,421,751,5051,6007,8191},{47,53,127,211,383,421,751,5051,6143,8191},{47,53,127,211,383,421,751,6007,6143,8191},{47,53,127,211,383,421,751,6007,7577,8191},{47,53,127,211,383,421,751,5051,6007,6143,8191}] (by decide +kernel) ⟨hc4290,hc4291,hc4292,hc4293,hc4294,hc4295,hc4296,hc4297,hc4298,hc4299,hc4300,hc4301,hc4302,hc4303,hc4304,hc4305,hc4306,hc4307,hc4308,hc4309,True.intro⟩

theorem hc4311 : searchClosed 48 13 {47,53,127,211,383,421,751,2297}=true := by decide +kernel

theorem hc4312 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,5051}=true := by decide +kernel

theorem hc4313 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,6007}=true := by decide +kernel

theorem hc4314 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,6143}=true := by decide +kernel

theorem hc4315 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,8191}=true := by decide +kernel

theorem hc4316 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,5051,6007}=true := by decide +kernel

theorem hc4317 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,5051,8191}=true := by decide +kernel

theorem hc4318 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,6007,6143}=true := by decide +kernel

theorem hc4319 : searchClosed 48 13 {47,53,127,211,383,421,751,2297,6007,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
