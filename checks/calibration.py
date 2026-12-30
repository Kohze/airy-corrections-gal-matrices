"""Independent quadratures for the calibration, including the density endpoint."""
from pathlib import Path
import math, json
from scipy.integrate import quad
from scipy.optimize import brentq
import numpy as np
if not __debug__: raise SystemExit('Enable assertions.')
def cq(f,end=80):
    def part(i):
        return quad(lambda x:(f(x).real,f(x).imag)[i],0,end,epsabs=1e-10,epsrel=1e-10,limit=900)[0]
    return complex(part(0),part(1))
def negDprime(x):
    # Derivative in x of the decreasing density, sign reversed.
    if x<.02: return 18*x/5-696*x**3/175+2682*x**5/875-675856*x**7/336875
    t=math.tanh(x)
    return t**5/(x-t)**2-3*t*t*(1-t*t)/(x-t)
def check(s,z):
    kappa=1. if s<1 else 1+s
    v=lambda x:x/math.sinh(x)
    sig=cq(lambda x:negDprime(x)*v(x)**(2-z/s))
    A=cq(lambda x:v(x)**(1-z/s)*math.tanh(x)/math.cosh(x))
    W=-s*A/z/(kappa-s+z)
    Q=z*(kappa-s+z)*(2*s-z)
    t=abs(W*(-Q/s**2/(3-sig))-1)
    assert abs(sig)<3 and abs(W)>0 and t<1e-5,(s,z,t)
    return dict(s=s,re=z.real,im=z.imag,inverse_error=t,W_real=W.real,W_imag=W.imag)
def site(s,X):
    y=X**(-s)
    t=np.array([p**(-s) for p in (2,3,5,7,11,13,17,19,23,29,31,43,59,107,541,907,7919)])
    b=np.arctanh(t)
    c=np.log1p(-t*t)/2
    def phi(v):
        x=0 if v>=1 else brentq(lambda x:x/math.sinh(x)-v,1e-12,80)
        return v/math.cosh(x)-math.log1p(math.exp(-2*x))-2*x/(1+math.exp(2*x))
    diff=c+y*np.array([phi(x) for x in b/y])-y*np.array([phi(x) for x in t/y])-(np.log1p(t)-t)
    assert max(abs(diff[t>=y]),default=0)<2e-13
    assert min(diff+b-t)>-2e-13 and max(diff)<2e-13
def arith(s):
    # Independent quadrature of the Airy coefficient in x and in log(p/X).
    c1=quad(lambda x:x**3/math.sinh(2*x)*(math.sinh(x)/x)**(1/s)*
        (1/math.tanh(x)-1/x)/s,0,170,epsabs=1e-10)[0]
    def d(t):
        x=brentq(lambda x:math.log(math.sinh(x)/x)-s*t,1e-12,380.)
        return math.exp(t)*x**3/math.sinh(2*x)
    c2=quad(d,0,270,epsabs=1e-10)[0]
    assert abs(c1-c2)<1e-7,(s,c1,c2)
    return [s,c1,c2]
res=[]
for s in (.61,.75,.93,1.,2.):
    for X in (2.1,4,10,50,1000,1e5):
        site(s,X)
    for z in (.3333333333333333,.5,s,.25+.75j,.5+14.134725141734695j,.86+5j,1.01+1.5j):
        res.append(check(s,z))
out={'inverse':res,'coefficients':[arith(s) for s in (.61,.75,.93)],'site_cases':510}
print('Largest symbol error',max(r['inverse_error'] for r in res))
print(out['coefficients'])
(Path(__file__).resolve().parents[1]/'evidence'/'calibration.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
