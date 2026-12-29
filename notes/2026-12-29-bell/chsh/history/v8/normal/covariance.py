"""Exploratory numerical search only. The exact certificate is in check.py."""
import numpy as np
from math import *
from scipy.optimize import differential_evolution, minimize
K=8*.66158060;c=1-1/sqrt(2);m=3+K*(1-sqrt(2));q=(1-m)/c;R=1/sqrt(2)
s=np.linspace(0,1,501)
for a in np.arange(.02,.17,.01):
 M=m+K*(sin(a)+cos(a)-1);M0=m-2*K*sin(a)**2
 def f(z):
  v,w=z;u=v-w
  t=np.clip(u/np.maximum(1-s*s,1e-14),0,1)
  V=np.min(c*s*s+(1-s*s)*t*t-2*u*t-2*v*s)
  return -(2*v*M-v*v-w*w/R+V-1+M0)
 z=differential_evolution(f,[(.0,.4),(.0,.4)],tol=1e-7,seed=32)
 print(round(a,4),np.round(z.x,6),round(-z.fun,7))
