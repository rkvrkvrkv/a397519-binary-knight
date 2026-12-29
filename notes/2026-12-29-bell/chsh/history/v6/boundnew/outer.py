from relax import *
def main(z):
 cuts=[np.arccos(np.r_[.78,.78,.82,.82,.5,.5]),np.arccos(np.r_[.91,.9,.923,1,.01,1]),np.zeros(6)]
 for steps in range(25):
    opt=minimize(lambda z:-bet(z),z,method='SLSQP',constraints=({'type':'ineq','fun':lambda z:np.r_[[-score(x,z) for x in cuts]]},),bounds=[(.48,.74),(.07,.11),(.05,.19),(.06,.31),(.05,.45),(.05,.45),(.01,.26)],options={'ftol':1.e-12})
    z=opt.x
    res=[]
    for y in [np.arccos(np.r_[.78,.78,.82,.82,.5,.5]),np.arccos(np.r_[.91,.9,.923,1,.01,1]),np.zeros(6),np.arccos(np.r_[.83,.84,.95,.87,.89,.72])]:
        f=minimize(lambda y:-score(y,z),y,bounds=[(0,np.pi)]*6,method='L-BFGS-B',options={'ftol':1.e-13,'gtol':1.e-9})
        if -f.fun>1.e-11:cuts.append(f.x)
        res.append((-f.fun,f.x))
    peak=max(u[0] for u in res)
    print(steps,bet(z),z,peak)
    if peak<1.e-10:break
 test(z)
if __name__=='__main__':
 main([.5655344559,.0879512838,.1303143528,.2015204042,2*np.arctan(.09340696),.211,.155])
