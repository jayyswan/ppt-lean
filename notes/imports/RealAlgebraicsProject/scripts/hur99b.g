Read("hur99.g");
# unordered 2A points: B3 mod centre, generators s1*s2 (order 3), s1*s2*s1 (order 2), s1 (puncture)
P3 := perm(t -> s2(s1(t)));;  # apply s1 then s2? composition order irrelevant for cycle type up to inverse
P2 := perm(t -> s1(s2(s1(t))));;
P1 := perm(s1);;
Print("orders ", Order(P3), " ", Order(P2), " ", Order(P1), "\n");
Print("cycle types: P3 ", CycleLengths(P3,[1..N]), " P2 ", CycleLengths(P2,[1..N]), " P1 ", CycleLengths(P1,[1..N]), "\n");
for cand in [P3*P2*P1, P1*P2*P3, P2*P3*P1, P3^-1*P2*P1, P2*P3^-1*P1, P1*P3*P2^-1] do Print(cand = (), " "); od; Print("\n");
ind := Sum([P3,P2,P1], p -> N - Length(Cycles(p, [1..N])));;
Print("genus of unordered reduced Hurwitz curve: ", (ind - 2*N + 2)/2, "  fixed pts of P3 (C3-symmetric covers): ", N - NrMovedPoints(P3), "  of P2: ", N - NrMovedPoints(P2), "\n");
