import SeedBudget.HalfTableParts.Part044

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc912 : searchClosed 20 13 {47,53,71,283,751,3391,8191}=true := by decide +kernel

theorem hc913 : searchClosed 20 13 {47,53,71,283,751,3391,6007,6781}=true := by decide +kernel

theorem hc914 : searchClosed 20 13 {47,53,71,283,751,3391,6007,8191}=true := by decide +kernel

theorem hc915 : searchClosed 20 13 {47,53,71,283,751,3391,6781,8191}=true := by decide +kernel

theorem hc916 : searchClosed 20 13 {47,53,71,283,751,3391,6007,6781,8191}=true := by decide +kernel

theorem hc917 : searchClosed 21 12 {47,53,71,283,751,3391}=true := close_split (k:=20) (L:=12) (P:={47,53,71,283,751,3391}) [{47,53,71,283,751,3391},{47,53,71,283,751,3391,6007},{47,53,71,283,751,3391,6781},{47,53,71,283,751,3391,8191},{47,53,71,283,751,3391,6007,6781},{47,53,71,283,751,3391,6007,8191},{47,53,71,283,751,3391,6781,8191},{47,53,71,283,751,3391,6007,6781,8191}] (by decide +kernel) ⟨hc909,hc910,hc911,hc912,hc913,hc914,hc915,hc916,True.intro⟩

theorem hc918 : searchClosed 22 11 {47,53,71,283,751}=true := close_split (k:=21) (L:=11) (P:={47,53,71,283,751}) [{47,53,71,283,751},{47,53,71,283,751,3391}] (by decide +kernel) ⟨hc908,hc917,True.intro⟩

theorem hc919 : searchClosed 23 10 {47,53,71,283,751}=true := close_split (k:=22) (L:=10) (P:={47,53,71,283,751}) [{47,53,71,283,751}] (by decide +kernel) ⟨hc918,True.intro⟩

theorem hc920 : searchClosed 24 9 {47,53,71,283}=true := close_split (k:=23) (L:=9) (P:={47,53,71,283}) [{47,53,71,283},{47,53,71,283,751}] (by decide +kernel) ⟨hc907,hc919,True.intro⟩

theorem hc921 : searchClosed 25 8 {47,53,71}=true := close_split (k:=24) (L:=8) (P:={47,53,71}) [{47,53,71},{47,53,71,283}] (by decide +kernel) ⟨hc906,hc920,True.intro⟩

theorem hc922 : searchClosed 22 11 {47,53,71,211}=true := by decide +kernel

theorem hc923 : searchClosed 23 10 {47,53,71,211}=true := close_split (k:=22) (L:=10) (P:={47,53,71,211}) [{47,53,71,211}] (by decide +kernel) ⟨hc922,True.intro⟩

theorem hc924 : searchClosed 22 11 {47,53,71,211,751}=true := by decide +kernel

theorem hc925 : searchClosed 23 10 {47,53,71,211,751}=true := close_split (k:=22) (L:=10) (P:={47,53,71,211,751}) [{47,53,71,211,751}] (by decide +kernel) ⟨hc924,True.intro⟩

theorem hc926 : searchClosed 24 9 {47,53,71,211}=true := close_split (k:=23) (L:=9) (P:={47,53,71,211}) [{47,53,71,211},{47,53,71,211,751}] (by decide +kernel) ⟨hc923,hc925,True.intro⟩

theorem hc927 : searchClosed 21 12 {47,53,71,211,283}=true := by decide +kernel

theorem hc928 : searchClosed 22 11 {47,53,71,211,283}=true := close_split (k:=21) (L:=11) (P:={47,53,71,211,283}) [{47,53,71,211,283}] (by decide +kernel) ⟨hc927,True.intro⟩

theorem hc929 : searchClosed 23 10 {47,53,71,211,283}=true := close_split (k:=22) (L:=10) (P:={47,53,71,211,283}) [{47,53,71,211,283}] (by decide +kernel) ⟨hc928,True.intro⟩

theorem hc930 : searchClosed 20 13 {47,53,71,211,283,751}=true := by decide +kernel

theorem hc931 : searchClosed 20 13 {47,53,71,211,283,751,6007}=true := by decide +kernel

theorem hc932 : searchClosed 20 13 {47,53,71,211,283,751,8191}=true := by decide +kernel

theorem hc933 : searchClosed 20 13 {47,53,71,211,283,751,6007,8191}=true := by decide +kernel

theorem hc934 : searchClosed 21 12 {47,53,71,211,283,751}=true := close_split (k:=20) (L:=12) (P:={47,53,71,211,283,751}) [{47,53,71,211,283,751},{47,53,71,211,283,751,6007},{47,53,71,211,283,751,8191},{47,53,71,211,283,751,6007,8191}] (by decide +kernel) ⟨hc930,hc931,hc932,hc933,True.intro⟩

theorem hc935 : searchClosed 22 11 {47,53,71,211,283,751}=true := close_split (k:=21) (L:=11) (P:={47,53,71,211,283,751}) [{47,53,71,211,283,751}] (by decide +kernel) ⟨hc934,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
