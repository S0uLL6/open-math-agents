"""Exact integer exploration for the seven-unit square window, pending Lean certification."""
from functools import cache
from math import prod
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys
@cache
def vp3(p):
    x=p+1;c=0
    while x%3==0:x//=3;c+=1
    return c
@cache
def test(p):return p not in {2,3,5,7,11,13,17,23,31} and pow(2,p-1,p)==1 and pow(3,p-1,p)==1
@cache
def cutoff(L):
    N=1<<L
    return 2187*(1<<64)*N**(15+L)*(N-3),2048*((1<<64)+1)*(N+2)**(15+L)*(N+1)
def live(L,P):
    if sum(map(vp3,P))>7:return False
    num=prod(x+1 for x in P); den=prod(P)
    if 2048*num>=2187*den:return False
    left,right=cutoff(L)
    if den*left>num*right:return False
    return all(sum((r+1)%q==0 for r in P)<=1 for q in P)
def sets(v):
    return (t for c in range(len(v)+1) for t in combinations(v,c))
def cands(L,P):
    A=[q for q in P if all((r+1)%q for r in P)];N=1<<L;C=set()
    for T in sets(A):
        g=prod(T)
        for c in range(max(0,8-sum(map(vp3,P)))):
            k=(2*N//g).bit_length()-1;x=g*(1<<max(0,k))-1
            if N<x<=2*N and test(x):C.add(x)
            g*=3
    return sorted(C)
def children(L,P):
    c=cands(L,P); return [P+t for t in sets(c) if live(L+1,P+t)]
if __name__=='__main__':
    states=[()]; tree={};co=Counter();many=Counter();max_width=[]
    for L in range(4,61):
        if not states:break
        ns=[];stats=Counter()
        for P in states:
            C=cands(L,P);stats[len(C)]+=1;R=children(L,P);tree[L,P]=R;ns.extend(R)
            if len(C)>=9:max_width.append((len(C),L,P,len(R)))
        print(L,'live',len(states),'following',len(ns),'width',sorted(stats.items()),flush=True)
        states=ns
    print('nodes',len(tree),'remaining',len(states))
