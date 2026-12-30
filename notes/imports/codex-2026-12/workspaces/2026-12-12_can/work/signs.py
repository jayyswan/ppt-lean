exec(open('work/finallev.py').read().split("if __name__")[0])
def signs(q):
 f=prod(t-c for c in q)
 H,v,w,R=lift(f)
 L=resultant(H,discriminant(R-4*w*r,x),h)
 D=discriminant(f-r,t)
 return [sign(y) for y in (discriminant(H,h),discriminant(L,r),resultant(L,D,r))]
for q in [[-15,-13,-12,-7,-4,3,6,12,13],[-10,-4,-2,2,3,5,6,8,13],[-10,-6,-1,1,3,5,8,10,12],[-13,-8,0,1,4,5,7,8,11],[-8,-5,-1,2,3,5,6,12,13],[-9,-7,-4,-3,3,4,7,9,10]]:print(q,signs(q))
