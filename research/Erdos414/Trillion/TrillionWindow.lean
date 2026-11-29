module
public import CoarseTau
@[expose] public section
namespace Erdos414.OrbitWidth.Trillion

def cut : ℕ := 1000850180445
def common : ℕ := 1000850181702
def exceptions : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,129,132,133,135,137,138,139,141,143,144,145,147,149,150,153,155,156,157,159,161,162,163,165,167,169,170,171,173,175,177,178,179,180,181,183,185,189,190,192,193,195,197,199,201,203,205,206,207,210,213,215,219,220,221,225,229,231,234,235,237,239,240,241,243,245,247,249,253,255,258,261,265,269,270,273,279,285,291,295,297,301,305,309,315,317,321,325,333,339,345,349,351,357,360,365,369,375,381,405,413,423,429,435,437,441,445,453,465,477,485,489,495,501,507,513,525,549,555,573,585,621,633,645,675,705,717,753,765,885,1053,1305]

def scan (start : ℕ) : Bool :=
  (List.range 1000).all fun i =>
    let d := start+i
    decide (Coarse.roughTau (cut-d) ≤ d) || exceptions.contains d

theorem scanned {start d : ℕ} (pass : scan start = true) (lo : start≤d) (hi : d<start+1000) :
    Coarse.roughTau (cut-d) ≤ d ∨ d ∈ exceptions := by
  have mem : d-start ∈ List.range 1000 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp pass (d-start) mem
  have hEq : start+(d-start) = d := by omega
  simpa only [hEq, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] using h

end Erdos414.OrbitWidth.Trillion
