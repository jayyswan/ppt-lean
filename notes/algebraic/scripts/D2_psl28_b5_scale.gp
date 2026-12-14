\\ Lead D(2): how far is a B5 search on the smallest totally real PSL(2,8)/PGammaL(2,8) nonics
\\ from the searches that succeeded (Voight S9, LMFDB 9T33 A9)?  Scale = rms size of an
\\ LLL-reduced integral basis (embedding coordinates), excluding 1.
F = [ ["Voight S9 d=9685993193", x^9-9*x^7+24*x^5-2*x^4-20*x^3+3*x^2+5*x-1], \
      ["A9 9.9.11729467378561.1", x^9-16*x^7-8*x^6+69*x^5+57*x^4-61*x^3-61*x^2-8*x+1], \
      ["9T27 #1", x^9-3*x^8-12000*x^7-295072*x^6+27805575*x^5+1157871573*x^4+7683210630*x^3-82305140040*x^2-848281897593*x-1186350537195], \
      ["9T27 #2", x^9-x^8-46044*x^7+2290792*x^6+604538774*x^5-54192964154*x^4-1082243626268*x^3+258358461584640*x^2-8789861772156959*x+75454628055435091], \
      ["9T32 #1", x^9-4*x^8-8704*x^7-258664*x^6+14070000*x^5+870370592*x^4+14806635200*x^3+21954801216*x^2-1596903349824*x-10425636867584], \
      ["9T32 #2", x^9-2*x^8-14586*x^7-38130*x^6+71111492*x^5+116394172*x^4-139570773536*x^3+567326944056*x^2+98054770827726*x-1159583602383956] ];
{
for(i=1,#F,
  f = F[i][2]; nf = nfinit(f); d = nf.disc; g = polgalois(f);
  zk = nf.zk; r = polroots(f);
  T = matrix(9,9,a,b, sum(k=1,9, real(subst(zk[a],x,r[k])*subst(zk[b],x,r[k]))));
  L = qflllgram(T); \\ columns: reduced basis in zk coordinates
  n2 = vector(9,k, (L[,k]~*T*L[,k]));
  n2 = vecsort(n2);
  a = exp(sum(k=2,9, log(n2[k]/9))/16); \\ geometric mean of rms embedding size, excluding the unit
  printf("%s: sturm=%d gal=%s |D|=%s rd=%.1f a=%.2f\n", F[i][1], polsturm(f), g[4], factor(abs(d)), abs(d)^(1/9), a);
)
}
