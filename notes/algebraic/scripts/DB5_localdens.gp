\\ usage: \r DB5_localdens.gp then dens("fields/<label>.txt", p, k, N) (field file from DB5_setup.gp)
\\ Monte Carlo p-adic density of {Tr u^3 = Tr u^5 = 0} on the trace-zero lattice, mod p^k
dens(file, p, k, N) = {
  read(file);
  my(m = p^k, c = 0, B = apply(b -> Mod(b, pol), basis), u, a3, a5);
  for(i = 1, N,
    u = sum(j = 1, #B, random(m) * B[j]);
    if(trace(u^3) % m == 0 && trace(u^5) % m == 0, c++));
  1.0 * c / N * m^2
};
