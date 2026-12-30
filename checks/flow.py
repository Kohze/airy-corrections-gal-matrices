"""Nonradial finite checks of the proof. These tests are not interval bounds."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from scipy.special import xlogy
from scipy.optimize import brentq
import math,json
from pathlib import Path
if not __debug__: raise SystemExit('Enable assertions.')
rng=np.random.default_rng(430912)
H=lambda p:-xlogy(p,p)-xlogy(1-p,1-p)
a=lambda p:2*np.sqrt(p*(1-p))
def exp_action(g,v,t):
    z=g.copy()
    for i,r in enumerate(v):
        j=1<<i
        M=z.reshape(-1,2,j)
        z=(math.cosh(t*r)*M+math.sinh(t*r)*M[:,::-1,:]).reshape(-1)
    return z
def optimum(v):
    x=np.array([0 if b>=1 else brentq(lambda x:x/math.sinh(x)-b,1e-8,80) for b in v])
    u=1/(1+np.exp(2*x))
    return u,x
def normalize(g,q):return g/np.linalg.norm(g,ord=q)
def cost(g,v):
    # g is Euclidean normalized. The bit order runs from low to high.
    P=g*g
    idx=np.arange(len(g))
    Y=np.zeros(len(g)); T=Y.copy();C=Y.copy()
    J=0.; Jlocal=0.;pred=0.;raw=0.;QV=0.
    Htot=-xlogy(P,P).sum()
    R=(math.log(len(P))+np.log(P))/(len(v)**(1/3))
    F=np.sin(R)+.3*np.cos(2*R)
    u,x=optimum(v)
    for i,b in enumerate(v):
        m=1<<i
        mask=(idx//m)%2
        flip=idx^m
        p=P[idx|m]/(P+P[flip])
        Q=P.reshape(-1,2,m).sum(axis=0)
        q=(Q[1]/Q.sum(axis=0))[idx%m]
        assert np.all(q>0) and np.all(q<1)
        raw+=b*(g@g[flip])
        gap=b*(a(q)-a(p))
        J+=P@gap
        t=np.sqrt(q*(1-q))
        B=b/t*(np.sqrt(p*(1-q))-np.sqrt(q*(1-p)))**2
        assert np.max(np.abs(gap+b*(1-2*q)/t*(p-q)-B))<1e-9
        Jlocal+=P@B
        pred+=P@H(q)
        if b>=1:continue
        k=b*(2*x[i])/(4*np.sqrt(u[i]*(1-u[i])))
        sign=np.where(q<=.5,1.,-1.)
        z=k*F*sign
        cc=k*k*(4*t**3+np.abs(p-q))/b
        assert np.min(B-2*z*(p-q)+cc*F**2)>-1e-9
        Y+=sign*k*(mask-q)
        T+=sign*k*(mask-p)
        C+=cc
        QV+=P@(k*k*q*(1-q))
        f1=F[idx|m];f0=F[idx&~m]
        assert abs(P@(F*sign*(mask-p))-P@(sign*p*(1-p)*(f1-f0)))<1e-11
    assert abs(P@(Y*Y)-QV)<1e-9 and abs(P@Y)<1e-10
    assert abs(J-Jlocal)<1e-9
    assert abs(pred-Htot)<1e-10
    assert P@(2*F*(Y-T)-C*F**2)<=J+1e-9
    total=(v*a(u)-H(u)).sum()+Htot-raw
    assert total>=J-1e-9
    return raw,Htot
def run():
    d=int(rng.integers(3,10))
    v=np.exp(rng.uniform(-2,1.3,d))
    f=np.exp(rng.uniform(-1.7,1.7,1<<d))
    f[rng.random(1<<d)<.45]=0
    f[0]=1.;f=normalize(f,2)
    y=float(rng.uniform(.012,.19))
    t=float(rng.uniform(.1,.94))
    def q(t):return 2/(1+(1-t)*y)
    def g(t):return exp_action(f,v,t*y/2)
    def D(t):return 2*math.log(np.linalg.norm(g(t),ord=q(t)))
    h=normalize(f,q(0))**(q(0)/2)
    k=normalize(g(t),q(t))**(q(t)/2)
    raw,ent=cost(k,v)
    u,x=optimum(v)
    phi=sum(v*a(u)-H(u))
    idx=np.arange(len(k));reward=0
    for i,b in enumerate(v):
        t0=k**2; t1=t0[idx^(1<<i)]
        reward+=b*(t0**((1+(1-t)*y)/2)@t1**((1-(1-t)*y)/2))
    e=1e-5
    error=abs((D(t+e)-D(t-e))/(2*e)-y*(reward-ent))
    assert error<3e-8
    assert abs(math.log(f@exp_action(f,v,y))-D(1))<2e-10
    B=lambda p,r: k**r@exp_action(h**p,v,y*t/2)
    orig=B(1+y,1-y+t*y)
    assert abs(2*math.log(orig)-(D(t)-D(0)))<1e-10
    r=1+t*y/2
    bal=B(r,r);ref=B(1+(2-t/2)*y,1+(-2+1.5*t)*y)
    mid=(k**r+h**r)/2
    energy=mid@exp_action(mid,v,t*y/2)
    assert bal*ref>=orig**2-1e-10 and bal<=energy+1e-10
    assert (mid**(2/r)).sum()+np.linalg.norm(k-h)**2/12<=1+1e-10
    # Compute independent common bilinear bound from the endpoint
    # local hypercontractive envelopes a_{2y}. Work on the compact x-axis.
    from scipy.optimize import minimize_scalar
    def peak(b):
        def fn(z):
            return b*math.cosh(2*y*z)/math.cosh(z)-H(1/(1+math.exp(2*z)))
        xs=np.linspace(0,20,401)
        j=np.argmax([fn(a) for a in xs])
        fit=minimize_scalar(lambda z:-fn(z),bounds=(xs[max(0,j-1)],xs[min(j+1,len(xs)-1)]),method='bounded')
        return max(fn(0.),-fit.fun)
    M=math.exp(y*t/2*sum(peak(b) for b in v))
    assert max(orig,bal,ref,energy)<=M+1e-8
    assert np.linalg.norm(k-h)**2<=24*(1-orig/M)+1e-8
    assert energy<=M*sum(mid**(2/r))**r+1e-8
    return error
errs=[run() for _ in range(120)]
out=dict(trials=len(errs),seed=430912,worst_derivative_residual=max(errs))
print(out)
(Path(__file__).resolve().parents[1]/'evidence'/'flow.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
