import SeedBudget.HalfTableParts.Part045

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc936 : searchClosed 23 10 {47,53,71,211,283,751}=true := close_split (k:=22) (L:=10) (P:={47,53,71,211,283,751}) [{47,53,71,211,283,751}] (by decide +kernel) ⟨hc935,True.intro⟩

theorem hc937 : searchClosed 24 9 {47,53,71,211,283}=true := close_split (k:=23) (L:=9) (P:={47,53,71,211,283}) [{47,53,71,211,283},{47,53,71,211,283,751}] (by decide +kernel) ⟨hc929,hc936,True.intro⟩

theorem hc938 : searchClosed 22 11 {47,53,71,211,421}=true := by decide +kernel

theorem hc939 : searchClosed 23 10 {47,53,71,211,421}=true := close_split (k:=22) (L:=10) (P:={47,53,71,211,421}) [{47,53,71,211,421}] (by decide +kernel) ⟨hc938,True.intro⟩

theorem hc940 : searchClosed 20 13 {47,53,71,211,421,751}=true := by decide +kernel

theorem hc941 : searchClosed 20 13 {47,53,71,211,421,751,6007}=true := by decide +kernel

theorem hc942 : searchClosed 20 13 {47,53,71,211,421,751,8191}=true := by decide +kernel

theorem hc943 : searchClosed 20 13 {47,53,71,211,421,751,6007,8191}=true := by decide +kernel

theorem hc944 : searchClosed 21 12 {47,53,71,211,421,751}=true := close_split (k:=20) (L:=12) (P:={47,53,71,211,421,751}) [{47,53,71,211,421,751},{47,53,71,211,421,751,6007},{47,53,71,211,421,751,8191},{47,53,71,211,421,751,6007,8191}] (by decide +kernel) ⟨hc940,hc941,hc942,hc943,True.intro⟩

theorem hc945 : searchClosed 22 11 {47,53,71,211,421,751}=true := close_split (k:=21) (L:=11) (P:={47,53,71,211,421,751}) [{47,53,71,211,421,751}] (by decide +kernel) ⟨hc944,True.intro⟩

theorem hc946 : searchClosed 23 10 {47,53,71,211,421,751}=true := close_split (k:=22) (L:=10) (P:={47,53,71,211,421,751}) [{47,53,71,211,421,751}] (by decide +kernel) ⟨hc945,True.intro⟩

theorem hc947 : searchClosed 24 9 {47,53,71,211,421}=true := close_split (k:=23) (L:=9) (P:={47,53,71,211,421}) [{47,53,71,211,421},{47,53,71,211,421,751}] (by decide +kernel) ⟨hc939,hc946,True.intro⟩

theorem hc948 : searchClosed 20 13 {47,53,71,211,283,421}=true := by decide +kernel

theorem hc949 : searchClosed 20 13 {47,53,71,211,283,421,8191}=true := by decide +kernel

theorem hc950 : searchClosed 21 12 {47,53,71,211,283,421}=true := close_split (k:=20) (L:=12) (P:={47,53,71,211,283,421}) [{47,53,71,211,283,421},{47,53,71,211,283,421,8191}] (by decide +kernel) ⟨hc948,hc949,True.intro⟩

theorem hc951 : searchClosed 22 11 {47,53,71,211,283,421}=true := close_split (k:=21) (L:=11) (P:={47,53,71,211,283,421}) [{47,53,71,211,283,421}] (by decide +kernel) ⟨hc950,True.intro⟩

theorem hc952 : searchClosed 23 10 {47,53,71,211,283,421}=true := close_split (k:=22) (L:=10) (P:={47,53,71,211,283,421}) [{47,53,71,211,283,421}] (by decide +kernel) ⟨hc951,True.intro⟩

theorem hc953 : searchClosed 24 9 {47,53,71,211,283,421}=true := close_split (k:=23) (L:=9) (P:={47,53,71,211,283,421}) [{47,53,71,211,283,421}] (by decide +kernel) ⟨hc952,True.intro⟩

theorem hc954 : searchClosed 25 8 {47,53,71,211}=true := close_split (k:=24) (L:=8) (P:={47,53,71,211}) [{47,53,71,211},{47,53,71,211,283},{47,53,71,211,421},{47,53,71,211,283,421}] (by decide +kernel) ⟨hc926,hc937,hc947,hc953,True.intro⟩

theorem hc955 : searchClosed 26 7 {47,53,71}=true := close_split (k:=25) (L:=7) (P:={47,53,71}) [{47,53,71},{47,53,71,211}] (by decide +kernel) ⟨hc921,hc954,True.intro⟩

theorem hc956 : searchClosed 23 10 {47,53,127}=true := by decide +kernel

theorem hc957 : searchClosed 23 10 {47,53,127,563}=true := by decide +kernel

theorem hc958 : searchClosed 23 10 {47,53,127,751}=true := by decide +kernel

theorem hc959 : searchClosed 23 10 {47,53,127,761}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
