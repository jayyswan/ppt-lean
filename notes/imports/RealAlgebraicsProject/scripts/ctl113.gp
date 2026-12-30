read("srch113_ok.gp");
f = x^12 + 22*x^10 - 220*x^9 - 165*x^8 + 528*x^7 - 2860*x^6 - 264*x^5 - 6105*x^4 + 20240*x^3 + 4246*x^2 - 2940*x - 237699;
print("control PGL(2,11) passes: ", ok(f), "   random S12 trinomial passes: ", ok(x^12+3*x+5), "  rational-coefficient control: ", ok(subst(f,x,x/7)));
quit;
