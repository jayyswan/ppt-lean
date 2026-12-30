p := List([[8, 2, 4, 3, 6, 5, 9, 1, 7], [1, 5, 8, 9, 2, 7, 6, 3, 4], [1, 3, 2, 6, 8, 4, 9, 5, 7]], PermList);;
Print(List(p, x -> CycleLengths(x,[1..9])), "\n");
q := (p[1]*p[2]*p[3])^-1;; Print("g4 ", CycleLengths(q,[1..9]), " ", CycleLengths((p[3]*p[2]*p[1])^-1,[1..9]), "\n");
G := Group(p);; Print(Size(G), " ", IsPrimitive(G,[1..9]), " ", StructureDescription(G), "\n");
