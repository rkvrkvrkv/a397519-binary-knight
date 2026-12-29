"""Exploratory scalar test. No part of the proof depends on this search."""
from math import *
import numpy as np
from scipy.optimize import differential_evolution, minimize_scalar, minimize
K=8*.66158060;c=1-1/sqrt(2);m=3+K*(1-sqrt(2));q=(1-m)/c;R=1/sqrt(2)
rng=np.random.default_rng(9)
def optimize(a):
 M=m+K*(sin(a)+cos(a)-1);M0=m-2*K*sin(a)**2
 def target(v,prt=False):
  def f(X):
   x,y,s,t=X
   h=sin(x)*sin(y)*sin(s)*sin(t)
   x,y,s,t=map(cos,X)
   return M0+2*v*M-h-R*(x*s-y*t)+x*s*y*t-v*(x+y+x*y+s+t+s*t)
  r=min([minimize(f,b,bounds=[(0,pi)]*4) for b in [(0,.8,0,.8),(.7,.7,.7,.7),(.5,1,1,.3),(.2,.2,.9,1.2),(0,0,.3,1.5),(.3,1.5,0,0),(.5,1,.1,.2),(.05,0,.01,2),(.00,0,0,3),(.0,0,0,0),(.5,.3,.5,1),(.8,1,0,.3),(.05,.01,.01,.01)]],key=lambda y:y.fun)
  if prt:print(round(a,4),round(v,5),round(r.fun,6),np.round(np.cos(r.x),4))
  return -r.fun
 v=minimize_scalar(target,bounds=(.01,.45),method='bounded')
 target(v.x,True)
for a in np.arange(.04,.3,.02):optimize(a)
