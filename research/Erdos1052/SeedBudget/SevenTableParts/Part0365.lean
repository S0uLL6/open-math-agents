import SeedBudget.SevenTableParts.Part0364

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3936 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061}=true := by decide +kernel

theorem hc3937 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6007}=true := by decide +kernel

theorem hc3938 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6121}=true := by decide +kernel

theorem hc3939 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6143}=true := by decide +kernel

theorem hc3940 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,8191}=true := by decide +kernel

theorem hc3941 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6007,6121}=true := by decide +kernel

theorem hc3942 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6007,6143}=true := by decide +kernel

theorem hc3943 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6007,8191}=true := by decide +kernel

theorem hc3944 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6121,6143}=true := by decide +kernel

theorem hc3945 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6121,8191}=true := by decide +kernel

theorem hc3946 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6143,8191}=true := by decide +kernel

theorem hc3947 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6007,6121,6143}=true := by decide +kernel

theorem hc3948 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc3949 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6007,6143,8191}=true := by decide +kernel

theorem hc3950 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6121,6143,8191}=true := by decide +kernel

theorem hc3951 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,3061,6007,6121,6143,8191}=true := by decide +kernel

theorem hc3952 : searchClosed 49 12 {47,53,127,211,383,751,761,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,751,761,1531,3061}) [{47,53,127,211,383,751,761,1531,3061},{47,53,127,211,383,751,761,1531,3061,6007},{47,53,127,211,383,751,761,1531,3061,6121},{47,53,127,211,383,751,761,1531,3061,6143},{47,53,127,211,383,751,761,1531,3061,8191},{47,53,127,211,383,751,761,1531,3061,6007,6121},{47,53,127,211,383,751,761,1531,3061,6007,6143},{47,53,127,211,383,751,761,1531,3061,6007,8191},{47,53,127,211,383,751,761,1531,3061,6121,6143},{47,53,127,211,383,751,761,1531,3061,6121,8191},{47,53,127,211,383,751,761,1531,3061,6143,8191},{47,53,127,211,383,751,761,1531,3061,6007,6121,6143},{47,53,127,211,383,751,761,1531,3061,6007,6121,8191},{47,53,127,211,383,751,761,1531,3061,6007,6143,8191},{47,53,127,211,383,751,761,1531,3061,6121,6143,8191},{47,53,127,211,383,751,761,1531,3061,6007,6121,6143,8191}] (by decide +kernel) ⟨hc3936,hc3937,hc3938,hc3939,hc3940,hc3941,hc3942,hc3943,hc3944,hc3945,hc3946,hc3947,hc3948,hc3949,hc3950,hc3951,True.intro⟩

theorem hc3953 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,2531,3061}=true := by decide +kernel

theorem hc3954 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,2531,3061,6007}=true := by decide +kernel

theorem hc3955 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,2531,3061,6121}=true := by decide +kernel

theorem hc3956 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,2531,3061,8191}=true := by decide +kernel

theorem hc3957 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,2531,3061,6007,6121}=true := by decide +kernel

theorem hc3958 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,2531,3061,6007,8191}=true := by decide +kernel

theorem hc3959 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,2531,3061,6121,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
