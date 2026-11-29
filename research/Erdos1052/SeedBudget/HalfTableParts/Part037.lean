import SeedBudget.HalfTableParts.Part036

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc720 : searchClosed 24 9 {53,211,421,431}=true := by decide +kernel

theorem hc721 : searchClosed 25 8 {53,211}=true := close_split (k:=24) (L:=8) (P:={53,211}) [{53,211},{53,211,383},{53,211,421},{53,211,431},{53,211,383,421},{53,211,421,431}] (by decide +kernel) ⟨hc715,hc716,hc717,hc718,hc719,hc720,True.intro⟩

theorem hc722 : searchClosed 24 9 {53,191,211}=true := by decide +kernel

theorem hc723 : searchClosed 24 9 {53,191,211,383}=true := by decide +kernel

theorem hc724 : searchClosed 24 9 {53,191,211,421}=true := by decide +kernel

theorem hc725 : searchClosed 24 9 {53,191,211,383,421}=true := by decide +kernel

theorem hc726 : searchClosed 25 8 {53,191,211}=true := close_split (k:=24) (L:=8) (P:={53,191,211}) [{53,191,211},{53,191,211,383},{53,191,211,421},{53,191,211,383,421}] (by decide +kernel) ⟨hc722,hc723,hc724,hc725,True.intro⟩

theorem hc727 : searchClosed 26 7 {53}=true := close_split (k:=25) (L:=7) (P:={53}) [{53},{53,191},{53,211},{53,191,211}] (by decide +kernel) ⟨hc709,hc714,hc721,hc726,True.intro⟩

theorem hc728 : searchClosed 24 9 {53,71}=true := by decide +kernel

theorem hc729 : searchClosed 24 9 {53,71,283}=true := by decide +kernel

theorem hc730 : searchClosed 24 9 {53,71,317}=true := by decide +kernel

theorem hc731 : searchClosed 24 9 {53,71,383}=true := by decide +kernel

theorem hc732 : searchClosed 24 9 {53,71,283,317}=true := by decide +kernel

theorem hc733 : searchClosed 24 9 {53,71,283,383}=true := by decide +kernel

theorem hc734 : searchClosed 25 8 {53,71}=true := close_split (k:=24) (L:=8) (P:={53,71}) [{53,71},{53,71,283},{53,71,317},{53,71,383},{53,71,283,317},{53,71,283,383}] (by decide +kernel) ⟨hc728,hc729,hc730,hc731,hc732,hc733,True.intro⟩

theorem hc735 : searchClosed 25 8 {53,71,191}=true := by decide +kernel

theorem hc736 : searchClosed 24 9 {53,71,211}=true := by decide +kernel

theorem hc737 : searchClosed 24 9 {53,71,211,283}=true := by decide +kernel

theorem hc738 : searchClosed 24 9 {53,71,211,383}=true := by decide +kernel

theorem hc739 : searchClosed 24 9 {53,71,211,421}=true := by decide +kernel

theorem hc740 : searchClosed 24 9 {53,71,211,283,383}=true := by decide +kernel

theorem hc741 : searchClosed 24 9 {53,71,211,283,421}=true := by decide +kernel

theorem hc742 : searchClosed 24 9 {53,71,211,383,421}=true := by decide +kernel

theorem hc743 : searchClosed 24 9 {53,71,211,283,383,421}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
