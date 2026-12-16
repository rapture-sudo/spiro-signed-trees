"""Integer/rational checks of the non-cut margins for n=5,...,399."""
from fractions import Fraction as Q

def check():
    size_pairs=arrows=root_bounds=0
    for n in range(5,400):
        F=Q(7*n*n-20*n+24,12)
        r=Q(n-1,3)
        for b in range(1,(n+1)//3+1):
            a=n-b
            size_pairs+=1
            if b==1:
                bound=((n-1)**2+1)//2
                assert F-bound >= int(n>=8)
                continue
            cap=n*b+Q(a*(a-1),2)-n+1-(a-1)//2
            cap2=n*b+Q(5*a*a,9)-n-2*b+2
            assert F>=max(cap,cap2)
            if n>=8:
                split=n*b+(a//2)**2+((a+1)//2)**2-n-2*b+2
                assert F-1>=max(cap,cap2-2,split)
        k,ell=divmod(n-1,3)
        D=F-(Q(n*n,4)-(n-2)+2*k*k+(n-2-2*k)**2)
        assert D==(2*k if ell else 2*k-Q(4,3)) and D>=1
        arrows+=1
        H=F-Q(n*(n-1),2)+Q(n,2)
        for u in range(n):
            if not r<=u<=2*r-1: continue
            v=3*r-u
            if u==r:
                options=[(r*r,0),((r-1)**2+1,2*r/3)]
            else:
                options=[(r*r+(u-r)**2,max(u-r,v/3))]
            for X,B in options:
                root_bounds+=1
                G=X-Q((u+1)**2,2)+Q(B*B,2)+1
                assert H-G>=int(n>=8),(n,u,H-G)
    print('Class-size pairs including stars:',size_pairs)
    print('Opposite-arrow margins:',arrows)
    print('Small-branch bounds including both boundary cases:',root_bounds)
    print('PASS')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    check()
