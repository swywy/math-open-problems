"""The periodic graph of transitions preserving minimum prefix weights.

All assertions are checked at construction time, including a certificate of
the SCC partition and the four first-return lists for each branching SCC.
"""
from collections import Counter, defaultdict
from .frontier import graph, tables, finish
from .series import CASES, require
from .blocks import display


def tight_graph(m, p, q, start):
    g = graph(m)
    h = tables(m,start+p)
    require({s:d+q for s,(d,c) in h[start].items()} ==
            {s:d for s,(d,c) in h[start+p].items()}, "cost translation")
    edges, final = {}, {}
    for n in range(start,start+p):
        r = n%p
        best = finish(h[n])[0]
        final[r] = {(r,x,u) for (x,u),(d,c) in h[n].items() if u == 0 and d == best}
        for s,(d,c) in h[n].items():
            edges[(r,*s)] = [((r+1)%p,*t) for t,w in g[s] if h[n+1][t][0]==d+w]
    require(len(edges)==p*len(g),"phase graph support")
    return edges,final


def scc(edges):
    """Tarjan, with a separate check of connectivity and quotient order."""
    stack, index, low, current, parts = [], {}, {}, set(), []
    def visit(v):
        low[v] = index[v] = len(index)
        current.add(v)
        stack.append(v)
        for w in edges[v]:
            if w not in index:
                visit(w)
                low[v] = min(low[v],low[w])
            elif w in current:
                low[v] = min(low[v],index[w])
        if low[v] == index[v]:
            piece = []
            while True:
                w = stack.pop()
                current.remove(w)
                piece.append(w)
                if w == v:
                    break
            parts.append(sorted(piece))
    for v in sorted(edges):
        if v not in index:
            visit(v)
    which = {v:i for i,piece in enumerate(parts) for v in piece}
    require(set(which)==set(edges) and len(edges)==sum(map(len,parts)), "SCC partition")
    reverse = defaultdict(list)
    for v in edges:
        for w in edges[v]:
            reverse[w].append(v)
    successors = []
    for i,piece in enumerate(parts):
        targets = {which[w] for v in piece for w in edges[v] if which[w]!=i}
        require(all(j<i for j in targets),"SCC quotient is not topologically ordered")
        successors.append(targets)
        for adj in (edges,reverse):
            seen = {piece[0]}
            pending = [piece[0]]
            while pending:
                for w in adj[pending.pop()]:
                    if which[w]==i and w not in seen:
                        seen.add(w)
                        pending.append(w)
            require(seen==set(piece),"SCC not strongly connected")
    return parts,which,successors


def reflect(u):
    return tuple(int(f"{x:07b}"[::-1],2) for x in u)


A, B = (4,80), (5,32)
GATES = {A:"A",B:"B",reflect(A):"a",reflect(B):"b"}


def excursions(part):
    g = {(x,u):[v[1:] for v in dest] for (_,x,u),dest in part.items()}
    require(len(g)==len(part)==46 and sum(map(len,g.values()))==56, "branching SCC")
    for s in g:
        require(reflect(s) in g and reflect(s)!=s and
                sorted(map(reflect,g[s]))==sorted(g[reflect(s)]),"row reflection")
    # The first-return enumeration must leave no cycle avoiding all gates.
    done = set()
    def walk(s,visited,word):
        require(s not in visited,"cycle avoids all gates")
        done.add(s)
        for t in g[s]:
            v = word+(t[0],)
            if t in GATES:
                yield GATES[t],v
            else:
                yield from walk(t,visited | {s},v)
    lists = {}
    for s,name in GATES.items():
        paths = sorted(walk(s,set(),()))
        target = Counter((k.upper(),len(v)) for k,v in paths)
        expect = {("A",6):2,("B",6):2} if name.upper()=="A" else {("A",9):2,("B",9):1}
        require(target==expect,"first-return matrix")
        lists[name] = [[k,display(v)] for k,v in paths]
    require(done==set(g),"first returns miss a vertex")
    return g,lists


def analyze(m):
    p,q,b,_ = CASES[m]
    graph_,term = tight_graph(m,p,q,b)
    parts,which,adj = scc(graph_)
    kinds,walks = {}, {}
    projected = None
    for i,nodes in enumerate(parts):
        internal = {v:[w for w in graph_[v] if which[w]==i] for v in nodes}
        if len(nodes)==1 and not internal[nodes[0]]:
            continue
        if all(len(x)==1 for x in internal.values()):
            require(len(nodes)==2*p, "unexpected simple cycle length")
            kinds[i] = 'cycle'
        else:
            require(m == 7, "unexpected branching case")
            kinds[i] = 'branch'
            g,lists = excursions(internal)
            if projected is None:
                projected,walks = g,lists
            require(g==projected and walks==lists, "phase copies disagree")
    profiles = []
    for r in range(1,p+1):
        reach,chain,branch = [], [], []
        for i,part in enumerate(parts):
            good = any(v in term[r%p] for v in part) or any(reach[t] for t in adj[i])
            reach.append(good)
            chain.append(int(i in kinds)+max([0]+[chain[t] for t in adj[i]]) if good else 0)
            branch.append(int(kinds.get(i)=='branch') +
                          max([0]+[branch[t] for t in adj[i]]) if good else 0)
        profiles.append(dict(residue=r, vertices=sum(len(v) for i,v in enumerate(parts) if reach[i]),
            cycles=sum(reach[i] for i,x in kinds.items() if x=='cycle'),
            branching=sum(reach[i] for i,x in kinds.items() if x=='branch'),
            max_cyclic_chain=max(chain),max_branching_chain=max(branch)))
    return dict(width=m,vertices=len(graph_),arcs=sum(map(len,graph_.values())),
                cyclic_SCCs=dict(Counter(kinds.values())),profiles=profiles,excursions=walks)


if __name__ == "__main__":
    import json
    print(json.dumps([analyze(m) for m in CASES],indent=2))
