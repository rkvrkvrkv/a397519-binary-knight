from normals import *
from Cloud.index import proof
D=np.zeros((21,13),dtype=int)
for i in range(6):
 for j in range(2):D[3*i+j,2*i+j+1]=1
 D[3*i+2,0]=3;D[3*i+2]-=D[3*i]+D[3*i+1]
for j in range(3):
 D[18+j,0]=7;D[18+j]-=sum(D[j:18:3])
