\\ Session 117: calibration - fraction of D_K members in the box that are totally real (9 real roots).
cnt() = {
  my(n = 0, tr = 0, t0 = getabstime());
  for(a = -10, 10, for(b = 0, 10, my(X3 = (t^3 + a*t + b)^3);
    forvec(c = vector(4, i, [-10, 10]), if(random(40) > 0, next);
      my(h = X3 - (c[1]*t^3 + c[2]*t^2 + c[3]*t + c[4])); n++;
      if(poldisc(h) != 0 && polsturm(h) == 9, tr++))));
  print("sampled ", n, " members (about 1/40 of the box), totally real: ", tr, "  time ", (getabstime()-t0)\1000, " s");
}
setrand(117); cnt();
quit
