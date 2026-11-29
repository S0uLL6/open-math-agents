import SeedBudget.SevenTableParts.Part0427

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4896 : searchClosed 50 11 {47,53,127,191,211,563,761}=true := by decide +kernel

theorem hc4897 : searchClosed 51 10 {47,53,127,191,211,563,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,563,761}) [{47,53,127,191,211,563,761}] (by decide +kernel) ⟨hc4896,True.intro⟩

theorem hc4898 : searchClosed 48 13 {47,53,127,191,211,751,761}=true := by decide +kernel

theorem hc4899 : searchClosed 48 13 {47,53,127,191,211,751,761,4583}=true := by decide +kernel

theorem hc4900 : searchClosed 48 13 {47,53,127,191,211,751,761,6007}=true := by decide +kernel

theorem hc4901 : searchClosed 48 13 {47,53,127,191,211,751,761,6143}=true := by decide +kernel

theorem hc4902 : searchClosed 48 13 {47,53,127,191,211,751,761,8191}=true := by decide +kernel

theorem hc4903 : searchClosed 48 13 {47,53,127,191,211,751,761,4583,6007}=true := by decide +kernel

theorem hc4904 : searchClosed 48 13 {47,53,127,191,211,751,761,4583,8191}=true := by decide +kernel

theorem hc4905 : searchClosed 48 13 {47,53,127,191,211,751,761,6007,6143}=true := by decide +kernel

theorem hc4906 : searchClosed 48 13 {47,53,127,191,211,751,761,6007,8191}=true := by decide +kernel

theorem hc4907 : searchClosed 48 13 {47,53,127,191,211,751,761,6143,8191}=true := by decide +kernel

theorem hc4908 : searchClosed 48 13 {47,53,127,191,211,751,761,4583,6007,8191}=true := by decide +kernel

theorem hc4909 : searchClosed 48 13 {47,53,127,191,211,751,761,6007,6143,8191}=true := by decide +kernel

theorem hc4910 : searchClosed 49 12 {47,53,127,191,211,751,761}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,751,761}) [{47,53,127,191,211,751,761},{47,53,127,191,211,751,761,4583},{47,53,127,191,211,751,761,6007},{47,53,127,191,211,751,761,6143},{47,53,127,191,211,751,761,8191},{47,53,127,191,211,751,761,4583,6007},{47,53,127,191,211,751,761,4583,8191},{47,53,127,191,211,751,761,6007,6143},{47,53,127,191,211,751,761,6007,8191},{47,53,127,191,211,751,761,6143,8191},{47,53,127,191,211,751,761,4583,6007,8191},{47,53,127,191,211,751,761,6007,6143,8191}] (by decide +kernel) ⟨hc4898,hc4899,hc4900,hc4901,hc4902,hc4903,hc4904,hc4905,hc4906,hc4907,hc4908,hc4909,True.intro⟩

theorem hc4911 : searchClosed 49 12 {47,53,127,191,211,751,761,2531}=true := by decide +kernel

theorem hc4912 : searchClosed 50 11 {47,53,127,191,211,751,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,751,761}) [{47,53,127,191,211,751,761},{47,53,127,191,211,751,761,2531}] (by decide +kernel) ⟨hc4910,hc4911,True.intro⟩

theorem hc4913 : searchClosed 51 10 {47,53,127,191,211,751,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,751,761}) [{47,53,127,191,211,751,761}] (by decide +kernel) ⟨hc4912,True.intro⟩

theorem hc4914 : searchClosed 52 9 {47,53,127,191,211}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,211}) [{47,53,127,191,211},{47,53,127,191,211,563},{47,53,127,191,211,751},{47,53,127,191,211,761},{47,53,127,191,211,563,761},{47,53,127,191,211,751,761}] (by decide +kernel) ⟨hc4804,hc4813,hc4891,hc4895,hc4897,hc4913,True.intro⟩

theorem hc4915 : searchClosed 49 12 {47,53,127,191,211,281}=true := by decide +kernel

theorem hc4916 : searchClosed 49 12 {47,53,127,191,211,281,2531}=true := by decide +kernel

theorem hc4917 : searchClosed 49 12 {47,53,127,191,211,281,3371}=true := by decide +kernel

theorem hc4918 : searchClosed 50 11 {47,53,127,191,211,281}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281}) [{47,53,127,191,211,281},{47,53,127,191,211,281,2531},{47,53,127,191,211,281,3371}] (by decide +kernel) ⟨hc4915,hc4916,hc4917,True.intro⟩

theorem hc4919 : searchClosed 48 13 {47,53,127,191,211,281,1123}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
