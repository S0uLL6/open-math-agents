import SeedBudget.SevenTableParts.Part0437

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5016 : searchClosed 48 13 {47,53,127,191,211,383,751,6007}=true := by decide +kernel

theorem hc5017 : searchClosed 48 13 {47,53,127,191,211,383,751,6143}=true := by decide +kernel

theorem hc5018 : searchClosed 48 13 {47,53,127,191,211,383,751,8191}=true := by decide +kernel

theorem hc5019 : searchClosed 48 13 {47,53,127,191,211,383,751,4583,6007}=true := by decide +kernel

theorem hc5020 : searchClosed 48 13 {47,53,127,191,211,383,751,4583,8191}=true := by decide +kernel

theorem hc5021 : searchClosed 48 13 {47,53,127,191,211,383,751,6007,6143}=true := by decide +kernel

theorem hc5022 : searchClosed 48 13 {47,53,127,191,211,383,751,6007,8191}=true := by decide +kernel

theorem hc5023 : searchClosed 48 13 {47,53,127,191,211,383,751,6143,8191}=true := by decide +kernel

theorem hc5024 : searchClosed 48 13 {47,53,127,191,211,383,751,4583,6007,8191}=true := by decide +kernel

theorem hc5025 : searchClosed 48 13 {47,53,127,191,211,383,751,6007,6143,8191}=true := by decide +kernel

theorem hc5026 : searchClosed 49 12 {47,53,127,191,211,383,751}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751}) [{47,53,127,191,211,383,751},{47,53,127,191,211,383,751,4583},{47,53,127,191,211,383,751,6007},{47,53,127,191,211,383,751,6143},{47,53,127,191,211,383,751,8191},{47,53,127,191,211,383,751,4583,6007},{47,53,127,191,211,383,751,4583,8191},{47,53,127,191,211,383,751,6007,6143},{47,53,127,191,211,383,751,6007,8191},{47,53,127,191,211,383,751,6143,8191},{47,53,127,191,211,383,751,4583,6007,8191},{47,53,127,191,211,383,751,6007,6143,8191}] (by decide +kernel) ⟨hc5014,hc5015,hc5016,hc5017,hc5018,hc5019,hc5020,hc5021,hc5022,hc5023,hc5024,hc5025,True.intro⟩

theorem hc5027 : searchClosed 48 13 {47,53,127,191,211,383,751,2297}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
