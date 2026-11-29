import SeedBudget.HalfTableParts.Part037

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc744 : searchClosed 25 8 {53,71,211}=true := close_split (k:=24) (L:=8) (P:={53,71,211}) [{53,71,211},{53,71,211,283},{53,71,211,383},{53,71,211,421},{53,71,211,283,383},{53,71,211,283,421},{53,71,211,383,421},{53,71,211,283,383,421}] (by decide +kernel) ⟨hc736,hc737,hc738,hc739,hc740,hc741,hc742,hc743,True.intro⟩

theorem hc745 : searchClosed 24 9 {53,71,191,211}=true := by decide +kernel

theorem hc746 : searchClosed 24 9 {53,71,191,211,283}=true := by decide +kernel

theorem hc747 : searchClosed 24 9 {53,71,191,211,421}=true := by decide +kernel

theorem hc748 : searchClosed 24 9 {53,71,191,211,283,421}=true := by decide +kernel

theorem hc749 : searchClosed 25 8 {53,71,191,211}=true := close_split (k:=24) (L:=8) (P:={53,71,191,211}) [{53,71,191,211},{53,71,191,211,283},{53,71,191,211,421},{53,71,191,211,283,421}] (by decide +kernel) ⟨hc745,hc746,hc747,hc748,True.intro⟩

theorem hc750 : searchClosed 26 7 {53,71}=true := close_split (k:=25) (L:=7) (P:={53,71}) [{53,71},{53,71,191},{53,71,211},{53,71,191,211}] (by decide +kernel) ⟨hc734,hc735,hc744,hc749,True.intro⟩

theorem hc751 : searchClosed 25 8 {53,107}=true := by decide +kernel

theorem hc752 : searchClosed 25 8 {53,107,211}=true := by decide +kernel

theorem hc753 : searchClosed 26 7 {53,107}=true := close_split (k:=25) (L:=7) (P:={53,107}) [{53,107},{53,107,211}] (by decide +kernel) ⟨hc751,hc752,True.intro⟩

theorem hc754 : searchClosed 24 9 {53,127}=true := by decide +kernel

theorem hc755 : searchClosed 24 9 {53,127,317}=true := by decide +kernel

theorem hc756 : searchClosed 24 9 {53,127,383}=true := by decide +kernel

theorem hc757 : searchClosed 24 9 {53,127,431}=true := by decide +kernel

theorem hc758 : searchClosed 24 9 {53,127,317,383}=true := by decide +kernel

theorem hc759 : searchClosed 25 8 {53,127}=true := close_split (k:=24) (L:=8) (P:={53,127}) [{53,127},{53,127,317},{53,127,383},{53,127,431},{53,127,317,383}] (by decide +kernel) ⟨hc754,hc755,hc756,hc757,hc758,True.intro⟩

theorem hc760 : searchClosed 24 9 {53,127,191}=true := by decide +kernel

theorem hc761 : searchClosed 24 9 {53,127,191,317}=true := by decide +kernel

theorem hc762 : searchClosed 24 9 {53,127,191,383}=true := by decide +kernel

theorem hc763 : searchClosed 24 9 {53,127,191,317,383}=true := by decide +kernel

theorem hc764 : searchClosed 25 8 {53,127,191}=true := close_split (k:=24) (L:=8) (P:={53,127,191}) [{53,127,191},{53,127,191,317},{53,127,191,383},{53,127,191,317,383}] (by decide +kernel) ⟨hc760,hc761,hc762,hc763,True.intro⟩

theorem hc765 : searchClosed 24 9 {53,127,211}=true := by decide +kernel

theorem hc766 : searchClosed 24 9 {53,127,211,383}=true := by decide +kernel

theorem hc767 : searchClosed 24 9 {53,127,211,421}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
