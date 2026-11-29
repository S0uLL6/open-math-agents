"""Build and replay sparse lower bounds for the rank certificates at every width 143..150."""

import argparse
from collections import defaultdict
from pathlib import Path
import tempfile

from width_bounds import HERE, calculate, cube_table


def decompositions(cube, dimension, rank, budget, slack=0):
    for j in range(max(0, rank - (1 << dimension)), rank // 2 + 1):
        i = rank - j
        low = max(0, cube[dimension][i] - i)
        other = max(0, i - j - slack, cube[dimension][j] - j)
        for d in range(low, budget - other + 1):
            yield (i, d), (j, budget - d)


def load_dense(path):
    tables = defaultdict(dict)
    for line in path.read_text().splitlines():
        residual, depth, m, *values = map(int, line.split())
        tables[residual, depth][m] = values
    return tables


def stipulate(stage, dense, left, right, target):
    i, a = left
    j, b = right
    available = dense[i][a], dense[j][b]
    if sum(available) < target:
        raise ValueError('The requested lower bound exceeds the dense Bell recurrence')
    before = stage.get(left, 0), stage.get(right, 0)
    missing = target - sum(before)
    if missing <= 0:
        return
    if left == right:
        stage[left] = (target + 1) // 2
        return
    spare = available[0] - before[0], available[1] - before[1]
    # Prefer an existing cell which can absorb the whole requirement.
    priority = [(room >= missing, old > 0, min(room, missing), key[0])
                for room, old, key in zip(spare, before, (left, right))]
    first = int(priority[1] > priority[0])
    keys = (left, right)
    increment = min(spare[first], missing)
    if increment:
        stage[keys[first]] = before[first] + increment
    if increment < missing:
        other = 1 - first
        stage[keys[other]] = before[other] + missing - increment


def sparse(cube, dense, bounds):
    tables = defaultdict(dict)
    for r in range(1,9):
        for residual,b,target,cut in bounds:
            if residual != r or not 143 <= b <= 150 or r == 8:
                continue
            for left, right in decompositions(cube, 8, cut, b, 155-b):
                stipulate(tables[r,8-r], dense[r,8-r], left, right, target)
        for k in range(8-r,1,-1):
            for (m,b),target in sorted(tables[r,k].items()):
                for left,right in decompositions(cube, r+k-1, m, b):
                    stipulate(tables[r,k-1], dense[r,k-1], left, right, target)
    return tables


def pack(values):
    if not values:
        return 0,0,0,0
    buckets = defaultdict(dict)
    for (m,b),v in values.items():
        buckets[m][b] = v
    rows = {}
    for m, bucket in buckets.items():
        lo,hi = min(bucket), max(bucket)+1
        data = bytes([lo, hi-lo, *(bucket.get(b,0) for b in range(lo,hi))])
        rows[m] = int.from_bytes(data,'little')
    start, stop = min(rows), max(rows)+1
    width = max(x.bit_length() for x in rows.values())
    return start,stop,width,sum(x << (width*(m-start)) for m,x in rows.items())


def unpack(stage, m, budget):
    start,stop,width,data = stage
    if not start <= m < stop:
        return 0
    row = (data >> (width*(m-start))) % (1 << width)
    low = row & 255
    count = (row >> 8) & 255
    return (row >> (8*(2+budget-low))) & 255 if low <= budget < low+count else 0


def replay(cube, tables, encoded, bounds):
    def lower(r,k,key):
        m,b = key
        if k == 0:
            return max(0, cube[r][m]-m)
        return unpack(encoded.get((r,k),(0,0,0,0)),m,b)
    def verify(r,k,dimension,m,b,slack,need):
        for left, right in decompositions(cube,dimension,m,b,slack):
            if lower(r,k,left) + lower(r,k,right) < need:
                raise ValueError((r,k,m,b,slack,need,left,right))
    for (r,k), stage in encoded.items():
        for m in range(stage[1]):
            for b in range(156):
                v=unpack(stage,m,b)
                if v != tables[r,k].get((m,b),0):
                    raise ValueError('Packed sparse cell mismatch')
                if v:
                    verify(r,k-1,r+k-1,m,b,0,v)
    for r,b,result,cut in bounds:
        if 143 <= b <= 150:
            verify(r,8-r,8,cut,b,155-b,result)


def emit_stage_data(encoded):
    lines=['module','public import WidthRankDraft','@[expose] public section',
           'namespace OMA.SumDistinct9.TwoWidths','',
           '/-- Sparse rank witnesses for all eight possible second entries. -/',
           'def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ']
    for (r,k),(start,stop,width,data) in sorted(encoded.items()):
        lines.append(f'  | {r},{k} => ({start},{stop},{width},{hex(data)})')
    lines.extend(['  | _,_ => (0,0,0,0)','','end OMA.SumDistinct9.TwoWidths',''])
    return '\n'.join(lines)


OPTIONS = ('set_option maxRecDepth 10000 in', 'set_option maxHeartbeats 0 in')


def stage_proofs(cube, tables, encoded, bounds):
    lines=['module','public import StageData','@[expose] public section',
           'namespace OMA.SumDistinct9.TwoWidths','',
           'def nextLayer (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)',
           'def goodRow (r k : ℕ) := rowOK (stages r (k+1)) (nextLayer r k)','']
    for r in range(1,9):
        for k in range(8-r):
            values = tables[r,k+1]
            stop = encoded[r,k+1][1]
            row_costs = defaultdict(int)
            for m,b in values:
                row_costs[m] += m//2 + 2 + sum(1 for _ in decompositions(cube,r+k,m,b))
            spans=[]
            start,load=0,0
            for m in range(stop):
                if m > start and load + row_costs[m] > 5500:
                    spans.append((start,m))
                    start,load=m,0
                load += 1 + row_costs[m]
            spans.append((start,stop))
            chain=f'(every_zero (goodRow {r} {k}))'
            for index,(l,h) in enumerate(spans):
                name=f'rows_{r}_{k}_{index}'
                lines.extend([*OPTIONS, f'def {name} : Holds (everyFrom (goodRow {r} {k}) {l} {h-l} = true) := ⟨by decide +kernel⟩'])
                chain=f'(every_append {h} {chain} {name}.out rfl)'
            lines.extend([f'theorem stage_{r}_{k} : verifyStage (stages {r} ({k}+1)) (nextLayer {r} {k}) = true :=',
                          f'  verifyStage_of_rows (stages {r} ({k}+1)) (nextLayer {r} {k}) {stop} rfl',f'    {chain}',''])
        lines.extend([f'theorem verified_{r} : verifiedLayers stages {r} = true := by',
                      '  apply verifiedLayers_intro','  intro k hk','  interval_cases k'])
        lines.extend([f'  · exact stage_{r}_{k}' if k < 8-r else '  · rfl' for k in range(8)])
        lines.append('')
    lines.extend(['theorem allStages (r : ℕ) (low : 1 ≤ r) (hi : r ≤ 8) : verifiedLayers stages r = true := by',
                  '  interval_cases r',*[f'  · exact verified_{r}' for r in range(1,9)],''])
    subset=[(r,b,v,c) for r,b,v,c in bounds if 143 <= b <= 150]
    for label,index in [('lowerRank',2),('rankCut',3)]:
        lines.append(f'def {label} : ℕ → ℕ → ℕ')
        lines.extend(f'  | {b},{r} => {row[index]}' for row in sorted(subset,key=lambda row:(row[1],row[0])) for r,b,_,_ in [row])
        lines.extend(['  | _,_ => 0',''])
    for r,b,_,_ in subset:
        lines.extend([*OPTIONS, f'def top_{b}_{r} : Holds (lowerRank {b} {r} ≤',
                      f'    lastStep 8 (rankCut {b} {r}) {b} (155-{b}) (certified stages {r} (8-{r}))) := ⟨by decide +kernel⟩'])
    lines.extend(['','theorem allTop (b r : ℕ) (bl : 143 ≤ b) (bh : b ≤ 150) (rl : 1 ≤ r) (rh : r ≤ 8) :',
                  '    lowerRank b r ≤ lastStep 8 (rankCut b r) b (155-b) (certified stages r (8-r)) := by','  interval_cases b'])
    for b in range(143,151):
        lines.append('  · interval_cases r')
        lines.extend(f'    · exact top_{b}_{r}.out' for r in range(1,9))
    lines.extend(['','end OMA.SumDistinct9.TwoWidths',''])
    return '\n'.join(lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--proof',type=Path,help='Emit the Lean cell and final-layer checks')
    args = parser.parse_args()
    repo = HERE.parents[3]
    with tempfile.TemporaryDirectory() as scratch:
        dense_path = Path(scratch)/'dense.txt'
        bounds = calculate(repo,dense_path)
        cube = cube_table(repo)
        tables = sparse(cube, load_dense(dense_path), bounds)
    encoded = {key:pack(val) for key,val in tables.items() if val}
    replay(cube,tables,encoded,bounds)
    args.output.write_text(emit_stage_data(encoded))
    if args.proof:
        args.proof.write_text(stage_proofs(cube,tables,encoded,bounds))
    print('Nonzero cells:',sum(map(len,tables.values())))
    print('Stages:',len(encoded),'Lean bytes:',args.output.stat().st_size)
