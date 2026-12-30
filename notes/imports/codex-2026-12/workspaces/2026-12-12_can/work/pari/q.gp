f=prod(i=1,9,x-[-9,-6,-4,-1,0,2,5,7,10][i])+3*x^6+5*x^5-2*x^4+x^3+2*x+1;
print(f);print(polsturm(f));print(polgalois(f));print(factor(poldisc(f)));
K=nfinit(f);print(K.disc);print(K.index);print(K.zk);print(K.t2);
quit
