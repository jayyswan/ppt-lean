\\ exact checks for the Humbert class survey (HU_survey.py, HU_search.py, HU_tangent.gp)
f = x^5 - 5*x^3 + x^2 + 3*x - 1; K = nfinit(subst(f,x,y));
triv(v) = {my(n = norm(Mod(v, K.pol)), r = core(numerator(n)*denominator(n))); #nfroots(K, x^2 - r*v) > 0;}
print("2-theta trivial: ", triv(2-y));
print("-1-theta trivial: ", triv(-1-y), "   (-1-theta)(-9/5-theta) trivial: ", triv((-1-y)*(-9-5*y)));
print("[-1]+[3]=[-2]: ", triv((-1-y)*(3-y)*(-2-y)), "   [-1]+[3] trivial: ", triv((-1-y)*(3-y)));
print("[3]+[1/3]=[-2/11]: ", triv((3-y)*(1-3*y)*(-2-11*y)), "   [3]+[1/3] trivial: ", triv((3-y)*(1-3*y)));
print("targets nontrivial: [0]+[3] ", !triv(-y*(3-y)), "  [-3]+[1] ", !triv((-3-y)*(1-y)), "  [1/2]+[3] ", !triv((1-2*y)*(3-y)), "  theta^2+1 ", !triv(y^2+1));
