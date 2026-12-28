#!/usr/bin/env python3
"""Recompute every numerical illustration in the report without the constructor."""
import json
from pathlib import Path
from itertools import permutations

base = Path(__file__).resolve().parents[1] / "examples"

def require(ok):
    if not ok:
        raise ValueError("report illustration mismatch")

def moment(w, p):
    require(len(w)==len(p)==len(set(p)))
    return sum(a*b for a,b in zip(w,p))

def load(name,expected):
    tree=json.loads((base/(name+".json")).read_text())
    obj=json.loads((base/(name+".cert.json")).read_text())
    require({k:obj[k] for k in tree}==tree)
    labels=obj["labels"]
    n=obj["n"]
    require(labels==expected and sorted(labels)==list(range(1,n+1)))
    def score(p):
        return sum(abs(p[i]-p[j]) for i,j in obj["edges"])
    require(score(labels)==n*(n-1)//2)
    return score

score7=load("seven",[4,1,2,6,3,5,7])
require(score7([4,1,2,6,3,5,7])==21)
X,Y=[0,1,2],[3,4,5,6]
scores=set()
for first,second in [(X,Y),(Y,X)]:
    for left in permutations(first):
        for right in permutations(second):
            order=left+right
            scores.add(score7([order.index(i)+1 for i in range(7)]))
require(scores=={18,20,22,24})
require(score7([3,1,2,6,4,5,7])==22)
print("n=7: S=22 -> 21, scores for all 288 separated orders",sorted(scores))

w=[0,1,1,2,2,4,0]
a=moment(w,list(range(7)))
b=moment(w,[1,2,3,4,5,0,6])
require((a,b)==(37,23) and b%6==5)
print("cyclic positions: 37 -> 23 = 5 mod 6")

require(moment([1]*5,[1,2,4,5,6])==moment([3,3],[2,4])==18)
require(moment([2,2],[2,4])==12)
require(moment([2]*4,[1,2,3,4])==moment([2,2],[4,6])==20)
print("block gluing: 18 = 18; one spare position: 12 -> 20 = 20")
require(moment([1]*6+[3],[0,2,3,4,5,6,1])==23)
require(moment([1,5],[0,1])==5 and moment([1,5],[3,4])==23)
print("compatible congruences: Q=5 -> 23 = P, shift=3")

correct=[6,1,2,3,4,7,10,12,5,8,9,11,13]
score13=load("thirteen",correct)
wrong=correct[:]
wrong[0],wrong[5]=wrong[5],wrong[0]
require(score13(wrong)==80)
pre=[5,1,2,3,4,6,10,12,7,8,9,11,13]
require(score13(pre)==82)
pre[0],pre[5]=pre[5],pre[0]
require(score13(pre)==82)
require(moment([3,2],[3,4])==17 and moment([3,2],[3,5])==19)
print("n=13: Q=17 -> 19, S=82 -> 78 for J=1, but 82 -> 80 for J=2")

correct=[2,1,4,8,3,5,6,7,9]
score9=load("nine",correct)
require(score9([2,1,3,8,4,5,6,7,9])==39 and score9(correct)==36)
require(moment([3,1,1],[1,0,2])==5 and moment([2],[4])==8)
print("n=9: P=5 Q=8 S=39 -> 36 after a nonincident leaf moves")
print("PASS: report examples")

