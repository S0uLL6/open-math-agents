import SeedBudget.HalfTableParts.Part038

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc768 : searchClosed 24 9 {53,127,211,431}=true := by decide +kernel

theorem hc769 : searchClosed 24 9 {53,127,211,383,421}=true := by decide +kernel

theorem hc770 : searchClosed 24 9 {53,127,211,421,431}=true := by decide +kernel

theorem hc771 : searchClosed 25 8 {53,127,211}=true := close_split (k:=24) (L:=8) (P:={53,127,211}) [{53,127,211},{53,127,211,383},{53,127,211,421},{53,127,211,431},{53,127,211,383,421},{53,127,211,421,431}] (by decide +kernel) ⟨hc765,hc766,hc767,hc768,hc769,hc770,True.intro⟩

theorem hc772 : searchClosed 24 9 {53,127,191,211}=true := by decide +kernel

theorem hc773 : searchClosed 23 10 {53,127,191,211,383}=true := by decide +kernel

theorem hc774 : searchClosed 23 10 {53,127,191,211,383,761}=true := by decide +kernel

theorem hc775 : searchClosed 24 9 {53,127,191,211,383}=true := close_split (k:=23) (L:=9) (P:={53,127,191,211,383}) [{53,127,191,211,383},{53,127,191,211,383,761}] (by decide +kernel) ⟨hc773,hc774,True.intro⟩

theorem hc776 : searchClosed 23 10 {53,127,191,211,421}=true := by decide +kernel

theorem hc777 : searchClosed 23 10 {53,127,191,211,421,761}=true := by decide +kernel

theorem hc778 : searchClosed 24 9 {53,127,191,211,421}=true := close_split (k:=23) (L:=9) (P:={53,127,191,211,421}) [{53,127,191,211,421},{53,127,191,211,421,761}] (by decide +kernel) ⟨hc776,hc777,True.intro⟩

theorem hc779 : searchClosed 23 10 {53,127,191,211,383,421}=true := by decide +kernel

theorem hc780 : searchClosed 23 10 {53,127,191,211,383,421,761}=true := by decide +kernel

theorem hc781 : searchClosed 24 9 {53,127,191,211,383,421}=true := close_split (k:=23) (L:=9) (P:={53,127,191,211,383,421}) [{53,127,191,211,383,421},{53,127,191,211,383,421,761}] (by decide +kernel) ⟨hc779,hc780,True.intro⟩

theorem hc782 : searchClosed 25 8 {53,127,191,211}=true := close_split (k:=24) (L:=8) (P:={53,127,191,211}) [{53,127,191,211},{53,127,191,211,383},{53,127,191,211,421},{53,127,191,211,383,421}] (by decide +kernel) ⟨hc772,hc775,hc778,hc781,True.intro⟩

theorem hc783 : searchClosed 26 7 {53,127}=true := close_split (k:=25) (L:=7) (P:={53,127}) [{53,127},{53,127,191},{53,127,211},{53,127,191,211}] (by decide +kernel) ⟨hc759,hc764,hc771,hc782,True.intro⟩

theorem hc784 : searchClosed 24 9 {53,71,127}=true := by decide +kernel

theorem hc785 : searchClosed 23 10 {53,71,127,283}=true := by decide +kernel

theorem hc786 : searchClosed 23 10 {53,71,127,283,761}=true := by decide +kernel

theorem hc787 : searchClosed 24 9 {53,71,127,283}=true := close_split (k:=23) (L:=9) (P:={53,71,127,283}) [{53,71,127,283},{53,71,127,283,761}] (by decide +kernel) ⟨hc785,hc786,True.intro⟩

theorem hc788 : searchClosed 24 9 {53,71,127,317}=true := by decide +kernel

theorem hc789 : searchClosed 24 9 {53,71,127,383}=true := by decide +kernel

theorem hc790 : searchClosed 24 9 {53,71,127,283,317}=true := by decide +kernel

theorem hc791 : searchClosed 24 9 {53,71,127,283,383}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
