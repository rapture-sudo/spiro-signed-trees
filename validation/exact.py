"""Independent finite tests of the Spiro draft and the uploaded review.
Python 3.10+, NumPy 2+. No imports from the original proof package.
"""
import random
from collections import Counter
import numpy as np

def insist(cond, *details):
    if not cond:
        raise AssertionError(details)

def attach(g, i):
    a=list(g)+[(i,)]
    a[i]=a[i]+(len(g),)
    return tuple(a)

def rooted_code(g, root, parent=-1):
    return '('+''.join(sorted(rooted_code(g, u, root) for u in g[root] if u!=parent))+')'

def code(g):
    # The lexicographically least rooted encoding is a complete free-tree invariant.
    return min(rooted_code(g,i) for i in range(len(g)))

def shapes(limit):
    # Starting from a singleton, adding a leaf to every vertex is exhaustive by leaf removal.
    trees=[((),)]
    yield 1, trees
    for n in range(2,limit+1):
        new={}
        for g in trees:
            for j in range(n-1):
                a=attach(g,j)
                new.setdefault(code(a),a)
        trees=list(new.values())
        yield n,trees

def root(g,i):
    # A unique edge bit is allocated to each nonroot vertex.
    k=0
    path=[0]*len(g)
    parent=[-1]*len(g)
    order=[i]
    for v in order:
        for w in g[v]:
            if w!=parent[v]:
                path[w]=path[v]|(1<<k)
                k+=1
                parent[w]=v
                order.append(w)
    insist(k==len(g)-1)
    return path,parent,order

def masks(paths):
    return np.asarray([p^q for i,p in enumerate(paths) for q in paths[:i]],dtype=np.uint32)

def score(mm,signs):
    # Along a path of length L with j positive edges the absolute signed length is |2j-L|.
    overlap=signs[:,None] & mm[None,:]
    j=np.bitwise_count(overlap).astype(np.int16)
    return np.abs(2*j-np.bitwise_count(mm)).sum(axis=1)

def optimum(g):
    paths,_,_=root(g,0)
    vals=score(masks(paths),np.arange(1<<(len(g)-1),dtype=np.uint32))
    return int(vals.min()),len(vals)

def evens(paths):
    return [i for i,p in enumerate(paths) if p.bit_count()%2==0]

def envelope(g, i):
    # Enumerate all choices of odd potentials, converting each to an edge mask.
    paths,parent,order=root(g,i)
    odds=[v for v in order if paths[v].bit_count()%2==1]
    y=len(odds)
    x=len(g)-1-y
    assignments=np.arange(1<<y,dtype=np.uint32)
    masks_used=np.zeros_like(assignments)
    for bit,v in enumerate(odds):
        s=(assignments>>bit)&1
        masks_used |= s*(paths[v]^paths[parent[v]])
        for w in g[v]:
            if w!=parent[v]:
                masks_used |= (1-s)*(paths[w]^paths[v])
    values=score(masks(paths),masks_used)
    cheapest=np.full(y+1,10**8,dtype=np.int64)
    np.minimum.at(cheapest,np.bitwise_count(assignments),values)
    # At prescribed mean k, one or two counts suffice. Compare by cross multiplication.
    c=list(map(int,cheapest))
    for k in range(y+1):
        bound=x*(x-1)+(x+1)*y+2*x*min(k,y-k)+k*(k-1)+(y-k)*(y-k-1)
        feasible=(c[k]<=bound or any((j-k)*c[h]+(k-h)*c[j]<=(j-h)*bound
                       for h in range(k) for j in range(k+1,y+1)))
        insist(feasible,'lemma statement',g,i,k,c,bound)
    return y+1,len(assignments)

def double_stars():
    tests=0
    for y in range(5):
        for w in range(5):
            n=2+y+w
            if n<5: continue
            g=((1,),(0,))
            for c in [0]*y+[1]*w: g=attach(g,c)
            paths,_,_=root(g,0)
            vals=score(masks(paths),np.arange(1,1<<(n-1),2,dtype=np.uint32))
            for row,cost in enumerate(vals):
                p=(row&((1<<y)-1)).bit_count()
                q=(row>>y).bit_count()
                U=3*(p-y)+n-1
                V=3*(q-w)+n-1
                # Eq. 3 times 36 with x=z=0.
                rhs=3*(7*n*n-20*n+24)-24-9*(y-w)**2+8*(U*U+U*V+V*V)
                insist(36*cost==rhs,y,w,row,cost,rhs)
                tests+=1
    print('Double stars with 0 to 4 leaves on each side, central edge positive:', tests)

def random_tree(rng,n):
    g=((),)
    while len(g)<n: g=attach(g,rng.randrange(len(g)))
    return g

def random_alternating(g,i,rng):
    paths,parent,order=root(g,i)
    pos=0
    X=Counter()
    Y=Counter()
    arm={}
    first={}
    for v in order[1:]:
        if parent[v]==i:
            arm[v]=v
            first[v]=rng.choice((-1,1))
        else:
            arm[v]=arm[parent[v]]
        odd=paths[v].bit_count()%2
        (Y if odd else X)[arm[v]]+=1
        if (1 if odd else -1)*first[arm[v]]>0:
            pos|=paths[v]^paths[parent[v]]
    u=sum(X.values())
    v=sum(Y.values())
    D=sum(first[j]*m for j,m in Y.items())
    bound=(u+1)*v+sum(x*(x-1) for x in X.values())+(v*v+D*D)//2-v
    actual=sum(abs(2*((p^q)&pos).bit_count()-(p^q).bit_count()) for i,p in enumerate(paths) for q in paths[:i])
    insist(actual<=bound,g,i,actual,bound)

def main():
    print('n  shapes  signings  maximum  maximizers  rooted_shapes  target_counts  potential_vectors')
    totals=[0]*5
    for n,trees in shapes(13):
        wins=[]
        best=-1
        signs=nt=nr=na=0
        for g in trees:
            if n>=5:
                c,count=optimum(g)
                signs+=count
                if c>best: best,wins=c,[g]
                elif c==best: wins.append(g)
            seen=set()
            for i in range(n):
                sig=rooted_code(g,i)
                if sig in seen: continue
                seen.add(sig)
                cases,vectors=envelope(g,i)
                nr+=1
                nt+=cases
                na+=vectors
        if n>=5:
            insist(best==(7*n*n-20*n+24)//12 and len(wins)=={5:2,6:2,7:3}.get(n,1),n,best,wins)
            if n>=8:
                g=wins[0]
                a,b=[j for j,nb in enumerate(g) if len(nb)>1]
                insist(b in g[a] and abs(len(g[a])-len(g[b]))<=1)
        print(n,len(trees),signs,best if n>=5 else '-',len(wins) if n>=5 else '-',nr,nt,na,flush=True)
        totals=[a+b for a,b in zip(totals,[len(trees) if n>=5 else 0,signs,nr,nt,na])]
    print('Totals (free trees and signings from 5, rooted checks from 1):',*totals)
    double_stars()
    rng=random.Random(641216)
    for j in range(3000):
        g=random_tree(rng,rng.randint(3,15))
        envelope(g,0)
    print('New seeded recursive trees for the lower convex envelope, n=3..15: 3000')
    for j in range(4000):
        n=rng.randint(3,85)
        random_alternating(random_tree(rng,n), rng.randrange(n),rng)
    print('New seeded trees for the alternating estimate, n=3..85: 4000')
    print('PASS')
if __name__=='__main__': main()
