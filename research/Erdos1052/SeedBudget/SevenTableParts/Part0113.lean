import SeedBudget.SevenTableParts.Part0112

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1992 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,6121}=true := by decide +kernel

theorem hc1993 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,8191}=true := by decide +kernel

theorem hc1994 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,6007,6121}=true := by decide +kernel

theorem hc1995 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,6007,8191}=true := by decide +kernel

theorem hc1996 : searchClosed 47 14 {47,53,71,283,383,751,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1997 : searchClosed 47 14 {47,53,71,283,383,751,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc1998 : searchClosed 47 14 {47,53,71,283,383,751,1531,3061,6121,8191,13567}=true := by decide +kernel

theorem hc1999 : searchClosed 47 14 {47,53,71,283,383,751,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc2000 : searchClosed 47 14 {47,53,71,283,383,751,1531,3061,6121,8191,12241,13567}=true := by decide +kernel

theorem hc2001 : searchClosed 47 14 {47,53,71,283,383,751,1531,3061,6121,8191,12241,16381}=true := by decide +kernel

theorem hc2002 : searchClosed 47 14 {47,53,71,283,383,751,1531,3061,6121,8191,13567,16381}=true := by decide +kernel

theorem hc2003 : searchClosed 47 14 {47,53,71,283,383,751,1531,3061,6121,8191,12241,13567,16381}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
