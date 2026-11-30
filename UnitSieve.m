/*
We implement the unit sieve without modular information and perform it for all primes p \neq 13 in the range [5..47]. We do this for both the case 13 not dividing c and the case 13 dividing c.
*/


// Basic setup
L<z>:=CyclotomicField(13); // Here z denotes a primitive 13-th root of unity
OL:=Integers(L);
UL,phi:=UnitGroup(OL);


// Performing the unit sieve
pps:=[p : p in PrimesInInterval(5,47) | p ne 13];

for p in pps do

  print "Sieving for p =", p;

  pIdeals:=Factorisation(p*OL);

  // Creates the domain of the map \pi
  Qp,pi:=UL/(p*UL);
  psi:=Inverse(pi)*phi;
  print "there are", p^5, "units modulo pth powers, which will be considered for elimination";

  // Initiates the codomain of the maps \phi and \pi
  ResFields:=[<f,m> where f,m:=quo<OL | I[1]^2> : I in pIdeals];
  MultGroups:=[<f,m> where f,m:=MultiplicativeGroup(pair[1]) : pair in ResFields];
  Quotients:=[<f,m> where f,m:=MultGroups[i,1]/(p*MultGroups[i,1]) : i in [1..#pIdeals]];
  Maps:=[ResFields[i,2]*Inverse(MultGroups[i,2])*Quotients[i,2] : i in [1..#pIdeals]];
  C,inc,pj:=DirectSum([pair[1] : pair in Quotients]);
  assert #inc eq #pIdeals;

  // The map \pi
  imgen:=[&+[inc[i]((psi*Maps[i])(Qp.j)) : i in [1..#pIdeals]] : j in [1..#Generators(Qp)]];
  QptoC:=hom<Qp -> C | imgen>;
  kerp:=Kernel(QptoC);
  assert #kerp eq 1;
  print "the map \pi is asserted to be injective";

  manyPairsModpSquare:=[<a,b> : a,b in [0..(p^2-1)] | [a mod p, b mod p] ne [0,0] and a le b];
  pthPowersModpSquare:=SetToSequence({x^p : x in Integers(p^2)});

  print "";
  print "Eliminating units in the case 13 does not divide a+b";
  // the set \mathcal{P}
  pairsModpSquare:=[pr : pr in manyPairsModpSquare | (pr[1] + pr[2]) in pthPowersModpSquare];
  print "There are", #pairsModpSquare, "pairs (a,b) mod p^2";

  // The image of the map \phi
  localUnits:={&+[inc[i](Maps[i]((pr[1]+pr[2]*z))) : i in [1..#pIdeals]] : pr in pairsModpSquare};

  // The inverse image under \pi of the image above
  remainingUnitsModpSquare:=[];
  for u in localUnits do
    b, x := HasPreimage(u,QptoC);
    if b then
      Append(~remainingUnitsModpSquare,x);
    end if;
  end for;

  print "There are", #Set(remainingUnitsModpSquare), "units left:";
  [L!psi(u) : u in remainingUnitsModpSquare];


  // We construct the extraneous unit and check that it matches mod p-th powers the unique non-trivial unit that survived the sieve
  k:=GF(p)!(-12)^(-1);
  k:=Integers()!k;
  eps:=psi(remainingUnitsModpSquare[2]);
  eps0:=13^k/(1-z)^(12*k);
  assert IsPower(eps/eps0,p);

  // This checks the explicit formulas given for the case p=5
  if p eq 5 then
   eps1:=-2*z^11 - 4*z^10 - 3*z^9 - 4*z^8 - 2*z^7 - 4*z^5 - 5*z^4 - z^3 - z^2 - 5*z - 4;
   assert Inverse(psi)(eps1) eq remainingUnitsModpSquare[2];
   print "Explicit formulas for surviving units when p = 5:", eps1 eq eps0*(-2*z^11 - 2*z^10 + z^9 - 3*z^8 - z^7 - z^6 - z^5 - z^4 - 3*z^3 + z^2 - 2*z - 2)^5;
  end if;

  print "";
  print "Eliminating units in the case 13 divides a+b";
  // In this case everything goes as above except for the small modification of the set \mathcal{P} and map \phi
  pairsModpSquare:=[pr : pr in manyPairsModpSquare | 13*(pr[1] + pr[2]) in pthPowersModpSquare];
  print "There are", #pairsModpSquare, "pairs (a,b) mod p^2";

  localUnits:={&+[inc[i](Maps[i]((pr[1]+pr[2]*z))) - inc[i]((Maps[i](1-z))) : i in [1..#pIdeals]] : pr in pairsModpSquare};

  remainingUnitsModpSquare:=[];
  for u in localUnits do
    b, x := HasPreimage(u,QptoC);
    if b then
      Append(~remainingUnitsModpSquare,x);
    end if;
  end for;

  print "There are", #Set(remainingUnitsModpSquare), "units left:";
  [L!psi(u) : u in remainingUnitsModpSquare];

  print "--------------------------------------";
end for;

quit;
