import SeedBudget.HalfTableParts.Part039

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc792 : searchClosed 25 8 {53,71,127}=true := close_split (k:=24) (L:=8) (P:={53,71,127}) [{53,71,127},{53,71,127,283},{53,71,127,317},{53,71,127,383},{53,71,127,283,317},{53,71,127,283,383}] (by decide +kernel) ⟨hc784,hc787,hc788,hc789,hc790,hc791,True.intro⟩

theorem hc793 : searchClosed 24 9 {53,71,127,191}=true := by decide +kernel

theorem hc794 : searchClosed 24 9 {53,71,127,191,283}=true := by decide +kernel

theorem hc795 : searchClosed 25 8 {53,71,127,191}=true := close_split (k:=24) (L:=8) (P:={53,71,127,191}) [{53,71,127,191},{53,71,127,191,283}] (by decide +kernel) ⟨hc793,hc794,True.intro⟩

theorem hc796 : searchClosed 24 9 {53,71,127,211}=true := by decide +kernel

theorem hc797 : searchClosed 23 10 {53,71,127,211,283}=true := by decide +kernel

theorem hc798 : searchClosed 23 10 {53,71,127,211,283,761}=true := by decide +kernel

theorem hc799 : searchClosed 24 9 {53,71,127,211,283}=true := close_split (k:=23) (L:=9) (P:={53,71,127,211,283}) [{53,71,127,211,283},{53,71,127,211,283,761}] (by decide +kernel) ⟨hc797,hc798,True.intro⟩

theorem hc800 : searchClosed 24 9 {53,71,127,211,383}=true := by decide +kernel

theorem hc801 : searchClosed 24 9 {53,71,127,211,421}=true := by decide +kernel

theorem hc802 : searchClosed 24 9 {53,71,127,211,283,383}=true := by decide +kernel

theorem hc803 : searchClosed 23 10 {53,71,127,211,283,421}=true := by decide +kernel

theorem hc804 : searchClosed 23 10 {53,71,127,211,283,421,761}=true := by decide +kernel

theorem hc805 : searchClosed 24 9 {53,71,127,211,283,421}=true := close_split (k:=23) (L:=9) (P:={53,71,127,211,283,421}) [{53,71,127,211,283,421},{53,71,127,211,283,421,761}] (by decide +kernel) ⟨hc803,hc804,True.intro⟩

theorem hc806 : searchClosed 24 9 {53,71,127,211,383,421}=true := by decide +kernel

theorem hc807 : searchClosed 23 10 {53,71,127,211,283,383,421}=true := by decide +kernel

theorem hc808 : searchClosed 24 9 {53,71,127,211,283,383,421}=true := close_split (k:=23) (L:=9) (P:={53,71,127,211,283,383,421}) [{53,71,127,211,283,383,421}] (by decide +kernel) ⟨hc807,True.intro⟩

theorem hc809 : searchClosed 25 8 {53,71,127,211}=true := close_split (k:=24) (L:=8) (P:={53,71,127,211}) [{53,71,127,211},{53,71,127,211,283},{53,71,127,211,383},{53,71,127,211,421},{53,71,127,211,283,383},{53,71,127,211,283,421},{53,71,127,211,383,421},{53,71,127,211,283,383,421}] (by decide +kernel) ⟨hc796,hc799,hc800,hc801,hc802,hc805,hc806,hc808,True.intro⟩

theorem hc810 : searchClosed 24 9 {53,71,127,191,211}=true := by decide +kernel

theorem hc811 : searchClosed 24 9 {53,71,127,191,211,283}=true := by decide +kernel

theorem hc812 : searchClosed 24 9 {53,71,127,191,211,421}=true := by decide +kernel

theorem hc813 : searchClosed 24 9 {53,71,127,191,211,283,421}=true := by decide +kernel

theorem hc814 : searchClosed 25 8 {53,71,127,191,211}=true := close_split (k:=24) (L:=8) (P:={53,71,127,191,211}) [{53,71,127,191,211},{53,71,127,191,211,283},{53,71,127,191,211,421},{53,71,127,191,211,283,421}] (by decide +kernel) ⟨hc810,hc811,hc812,hc813,True.intro⟩

theorem hc815 : searchClosed 26 7 {53,71,127}=true := close_split (k:=25) (L:=7) (P:={53,71,127}) [{53,71,127},{53,71,127,191},{53,71,127,211},{53,71,127,191,211}] (by decide +kernel) ⟨hc792,hc795,hc809,hc814,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
