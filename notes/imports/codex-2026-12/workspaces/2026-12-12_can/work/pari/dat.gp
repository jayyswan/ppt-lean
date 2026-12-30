default(parisizemax,3000000000);
forprime(p=2,7, for(n=2,9,if(n%p==0,print(p," ",n," ",gettime());v=padicfields(p,n,1);print(#v," ",v[1]);write(Str("data",p,"_",n,".txt"),apply(t->Vecrev(t[1]),v)))));
quit
