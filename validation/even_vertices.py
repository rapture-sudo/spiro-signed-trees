"""Uses original checker only for tree generation and signing distribution.
Walk every path from each even vertex. Count cost-three instances separately.
"""
from original.check_signing import rooted_trees, index_tree, distribution
from fractions import Fraction

def check(tree):
    children, odd, desc=index_tree(tree)
    g=[[] for _ in odd]
    for u,row in enumerate(children):
        for v in row:
            g[u].append((v,v,u))
            g[v].append((u,v,u))
    y=sum(odd)
    even=[u for u,t in enumerate(odd) if not t]
    targets=tests=leaves=tight=positive=0
    for k in range(y+1):
        targets+=1
        means=[Fraction(0) for _ in even]
        mass=Fraction(0)
        for prob,P in distribution(children,odd,desc,k):
            leaves+=1
            mass+=prob
            for j,source in enumerate(even):
                count=0
                stack=[(source,-1,0)]
                while stack:
                    u,prev,d=stack.pop()
                    if odd[u]:
                        if abs(d) not in (1,3): raise ValueError((tree,k,source,d))
                        count+=(abs(d)==3)
                    for v,a,b in g[u]:
                        if v!=prev: stack.append((v,u,d+P[a]-P[b]))
                if count: means[j]+=count*prob
        if mass!=1: raise AssertionError('invalid distribution')
        for u,t in zip(even,means):
            tests+=1
            cap=min(k,y-k) if u else 0
            if t>cap: raise AssertionError((tree,k,u,t,cap))
            positive+=(t>0)
            tight+=(t==cap and t>0)
    return [1,targets,leaves,tests,positive,tight]

if __name__=='__main__':
    total=[0]*6
    print('n rooted_shapes targets outcomes vertex_tests positive_means tight_positive')
    for n,trees in rooted_trees(13):
        row=list(map(sum,zip(*(check(t) for t in trees))))
        total=[a+b for a,b in zip(total,row)]
        print(n,*row,flush=True)
    print('TOTAL',*total)
    print('PASS')
