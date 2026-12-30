from ph3 import N,t,S
m=[10]
for i in range(1,6):
    m.append((-1)**(i-1)*S.diff(N,t,i)/S.factorial(i))
# m_i = (-1)^(i-1) N e_i(z) for z_j=1/(t-t_j)
p=[10]
for i in range(1,6):
 p.append(S.expand(i*m[i]*N**(i-1)-sum(m[j]*p[i-j]*N**(j-1) for j in range(1,i))))
def center(k):
 return S.expand(sum(S.binomial(k,j)*(-p[1])**(k-j)*10**j*p[j] for j in range(k+1)))
print(S.gcd(center(3),center(5)))
