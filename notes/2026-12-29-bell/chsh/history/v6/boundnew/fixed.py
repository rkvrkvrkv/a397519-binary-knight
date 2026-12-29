from relax import *
def main(z,a):
 cuts=[np.arccos(np.r_[.78,.78,.82,.82,.5,.5]),np.arccos(np.r_[.91,.9,.923,1,.01,1]),np.zeros(6)]
 for steps in range(35):
    opt=minimize(lambda z:-bet(z),z,method='SLSQP',constraints=({'type':'ineq','fun':lambda z:np.r_[[-score(x,z) for x in cuts]]},),bounds=[(.48,.74),(.07,.11),(.05,.19),(.06,.31),(.05,.45),(a,a),(.01,.26)],options={'ftol':1.e-12})
    z=opt.x
    res=[]
    for y in [np.arccos(np.r_[.78,.78,.82,.82,.5,.5]),np.arccos(np.r_[.91,.9,.923,1,.01,1]),np.zeros(6),np.arccos(np.r_[.83,.84,.95,.87,.89,.72])]:
        f=minimize(lambda y:-score(y,z),y,bounds=[(0,np.pi)]*6,method='L-BFGS-B',options={'ftol':1.e-13,'gtol':1.e-9})
        if -f.fun>1.e-11:cuts.append(f.x)
        res.append((-f.fun,f.x))
    peak=max(u[0] for u in res)
    
    if peak<1.e-10:break
 print("final",a,bet(z),z,peak,np.tan(z[4]/2),flush=True)
if __name__=='__main__':
 for a in [.22,.235,.25,.16,.14,.205]:main([.559865,.08953,.137543,.164452,.151916,a,.122261],a)
