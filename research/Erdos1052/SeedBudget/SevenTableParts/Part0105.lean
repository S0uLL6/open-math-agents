import SeedBudget.SevenTableParts.Part0104

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1812 : searchClosed 51 10 {47,53,191,211,281,383,421}=true := close_split (k:=50) (L:=10) (P:={47,53,191,211,281,383,421}) [{47,53,191,211,281,383,421},{47,53,191,211,281,383,421,1123},{47,53,191,211,281,383,421,1531},{47,53,191,211,281,383,421,1123,1531}] (by decide +kernel) ⟨hc1804,hc1805,hc1808,hc1811,True.intro⟩

theorem hc1813 : searchClosed 52 9 {47,53,191,211,281,383,421}=true := close_split (k:=51) (L:=9) (P:={47,53,191,211,281,383,421}) [{47,53,191,211,281,383,421}] (by decide +kernel) ⟨hc1812,True.intro⟩

theorem hc1814 : searchClosed 53 8 {47,53,191,211}=true := close_split (k:=52) (L:=8) (P:={47,53,191,211}) [{47,53,191,211},{47,53,191,211,281},{47,53,191,211,383},{47,53,191,211,421},{47,53,191,211,281,383},{47,53,191,211,281,421},{47,53,191,211,383,421},{47,53,191,211,281,383,421}] (by decide +kernel) ⟨hc1772,hc1776,hc1786,hc1790,hc1796,hc1797,hc1803,hc1813,True.intro⟩

theorem hc1815 : searchClosed 54 7 {47,53}=true := close_split (k:=53) (L:=7) (P:={47,53}) [{47,53},{47,53,191},{47,53,211},{47,53,191,211}] (by decide +kernel) ⟨hc1699,hc1725,hc1768,hc1814,True.intro⟩

theorem hc1816 : searchClosed 51 10 {47,53,71}=true := by decide +kernel

theorem hc1817 : searchClosed 51 10 {47,53,71,563}=true := by decide +kernel

theorem hc1818 : searchClosed 51 10 {47,53,71,751}=true := by decide +kernel

theorem hc1819 : searchClosed 52 9 {47,53,71}=true := close_split (k:=51) (L:=9) (P:={47,53,71}) [{47,53,71},{47,53,71,563},{47,53,71,751}] (by decide +kernel) ⟨hc1816,hc1817,hc1818,True.intro⟩

theorem hc1820 : searchClosed 50 11 {47,53,71,281}=true := by decide +kernel

theorem hc1821 : searchClosed 50 11 {47,53,71,281,1123}=true := by decide +kernel

theorem hc1822 : searchClosed 51 10 {47,53,71,281}=true := close_split (k:=50) (L:=10) (P:={47,53,71,281}) [{47,53,71,281},{47,53,71,281,1123}] (by decide +kernel) ⟨hc1820,hc1821,True.intro⟩

theorem hc1823 : searchClosed 52 9 {47,53,71,281}=true := close_split (k:=51) (L:=9) (P:={47,53,71,281}) [{47,53,71,281}] (by decide +kernel) ⟨hc1822,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
