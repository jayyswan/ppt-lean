\\ completely split primes of f with their roots (input for HU_survey.py)
f = x^5 - 5*x^3 + x^2 + 3*x - 1;
emit(p, r) = print(p, " ", strjoin(apply(z->Str(lift(z)), Vec(r)), " "));
go() = {my(n = 0); forprime(p = 20000, 10^7, my(r = polrootsmod(f, p)); if(#r == 5, n++; emit(p, r); if(n >= 160, break)));}
go();
