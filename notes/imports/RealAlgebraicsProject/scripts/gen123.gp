\\ gen123.gp: dump N members (centred coords a2..a9 mod pr) of the row Bezier x graph(T_6) to pts123.txt
setrand(5); T6 = polchebyshev(6); N = 2700;
{for(i = 1, N, my(c = coords(member(T6))); write("pts123.txt", strjoin(apply(z -> Str(lift(z)), c), " ")))}
quit
