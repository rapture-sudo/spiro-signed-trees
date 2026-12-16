"""Check the exact polynomial identities in Spiro_signed_trees.tex, using SymPy."""
import sympy as s

checks=0
def equal(left,right):
    global checks
    diff=s.factor(left-right)
    if diff!=0:
        raise AssertionError((left,right,diff))
    checks+=1

def B(t,d):
    return (t*t+d*d)/2-t
def L(x,y,p):
    return x*(x-1)+(x+1)*y+2*x*p+B(y,2*p-y)
def F(n):
    return (7*n*n-20*n+24)/12

S,h,d,D=s.symbols("S h d D")
equal(S*(S-1)+B(h,D)+S*(h-D),B(S+h,d)+((D-S)**2-d*d)/2)
equal(B(S,d)+B(h,D)+S*h+d*D,B(S+h,d+D))
x,y,z,w,p,q=s.symbols("x y z w p q")
n=x+y+z+w+2
r=(n-1)/3
U,V=p-y+r,q-w+r
C=(x+1)*(z+1)+2*(x+1)*q+2*(z+1)*p+y*w+2*p*q
equal(L(x,y,p)+L(z,w,q)+C,
      F(n)-s.Rational(2,3)-2*(x+z)-2*x*z-(y+z-w-x)**2/4+2*(U*U+U*V+V*V))

n,b=s.symbols("n b")
a=n-b
equal(F(n)-((n-1)**2+1)/2,(n-2)*(n-6)/12)
gap=F(n)-(n*b+a*(a-1)/2-n+1)
equal(gap.subs(b,(n+1)/3),(n-8)**2/36-1)
gap=F(n)-(n*b+5*a*a/9-n-2*b+2)
equal(gap.subs(b,2),(n-8)**2/36)
equal(gap.subs(b,(n+1)/3),(n-14)**2/324)
k=s.symbols('k')
for ell in range(3):
    n=1+3*k+ell
    equal(F(n)-(n*n/4-(n-2)+2*k*k+(n-2-2*k)**2),2*k-(s.Rational(4,3) if ell==0 else 0))

r,u,X=s.symbols("r u X")
n=3*r+1
v=3*r-u
H=F(n)-n*(n-1)/2+n/2
equal(H,3*r*r/4-3*r/2+s.Rational(17,12))
G=X-(u+1)**2/2+D*D/2+1
equal(G,(u+1)*v+X-u+(v*v+D*D)/2-v-n*(n-1)/2+n/2)
gap=H-G
base=gap.subs(X,r*r+(u-r)**2)
equal(base.subs(D,v/3).subs(u,r+s.Rational(1,3)),(r-s.Rational(5,3))**2/36+s.Rational(10,9))
equal(base.subs(D,u-r).subs(u,2*r),r*r/4+r/2+s.Rational(11,12))
equal(gap.subs({X:(r-1)**2+1,D:2*r/3,u:r}),r*r/36+3*r/2-s.Rational(13,12))
equal(gap.subs({X:r*r,D:0,u:r}),r*r/4-r/2+s.Rational(11,12))
print(f"PASS: {checks} exact identities. SymPy {s.__version__}.")
