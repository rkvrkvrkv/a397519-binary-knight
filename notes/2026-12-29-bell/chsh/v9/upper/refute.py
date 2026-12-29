"""Exact witnesses for all four omitted sectors in the independent extra.json.
Also certify a lower bound for this fixed ensemble's needed slope."""
from check import *
def negative(i,j,e,u,v,k):
    p=list(coefficients(one_side(i),one_side(j),k))[(1-e)//2]
    h=np.array([u**a*1000**(32-a) for a in range(33)],dtype=object)
    w=np.array([v**a*1000**(32-a) for a in range(33)],dtype=object)
    vals=h@p@w
    assert all(type(x) is int for x in vals)
    assert ge(*vals[:2]) and not valid(*vals)
    print('strictly negative determinant',i,j,e,u,v,k)
if __name__=='__main__':
    for c in [(9,9,-1,866,866),(13,15,-1,491,22),(21,24,1,816,0),(22,24,1,971,0)]:
        negative(*c,F('0.661580545'))
    negative(13,15,-1,491,22,F('0.661580547'))
