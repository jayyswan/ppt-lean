\\ rk113.gp: X_ns^+(11): y^2 + y = x^3 - x^2 - 7x + 10; X_0(11) = 11a1
E = ellinit([0,-1,1,-7,10]); print("ns: conductor ", ellglobalred(E)[1], " disc ", E.disc, " analytic rank ", ellanalyticrank(E)[1], " rank bounds ", ellrank(E)[1..2], " gens ", ellrank(E)[4], " torsion ", elltors(E)[1]);
Z = ellinit([0,-1,1,-10,-20]); print("11a1: analytic rank ", ellanalyticrank(Z)[1], " torsion ", elltors(Z)[1], " disc ", Z.disc);
quit;
