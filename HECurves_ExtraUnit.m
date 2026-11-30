/*
Construct hyperelliptic curves C_{p,e} corresponding to solutions (a,b,c) for x^13+y^13=z^p with 13 not dividing c and unit e=(rho(1-rho))^j (occuring after descent over cubic field K); so the case corresponding to the extraneous L-unit. Compute points/2-Selmer ranks for p = 5,7,11, assuming GRH for p>5.
*/

// Basic setup
_<t>:=PolynomialRing(Rationals());
m4:=t^3+t^2-4*t+1; // Minimal polynomial of z+1/z+z^5+1/(z^5), where z is prim. 13th root of unity
K<r>:=NumberField(m4);
_<x>:=PolynomialRing(K);

// Norm L/K of extaneous unit
function e(p);
  j:=Integers()!(GF(p)!(2/3));
  if 2*j gt (p-1) then j:=j-p; end if;
  return (r*(1-r))^j;
end function;

// The curve C_{p,e}
Ce:=func<p | HyperellipticCurve(e(p)*x^p+4^(p-1)*(r^2-r+1)^p/r^2)>;

for p in [5,7,11] do
  print "--------------------------------------";
  print "p =", p;
  Cpe:=Ce(p);
  Rpe:=RationalPoints(Cpe:Bound:=11); 
  print "#C_{p,e}(K) >=", #Rpe; // Should give only the point at infinity
  Jpe:=Jacobian(Cpe);
  if p eq 5 then
    print "Computing 2-Selmer group S_2 of Jacobian J of C_{p,e}"; // unconditional since 5 is first prime p in loop
  else
     SetClassGroupBounds("GRH");
     print "Computing 2-Selmer group S_2 of Jacobian J of C_{p,e}, assuming GRH";
     // TwoSelmerGroup seems infeasible to computed without GRH for p>5
  end if;
  time S2_pe:=TwoSelmerGroup(Jpe);
  print "#S_2 =", #S2_pe; // for p=5,7,11: rank 1,2,1 resp.
  print "#J[2] =", #TwoTorsionSubgroup(Jpe); // trivil 2-torsions
end for;
/*
So for p=5,11 (assuming GRH if p=11):
rank 0 or 1; rank 1, assuming Sha is finite.
Perhaps another point could be found or Selmer Group Chabauty could be applied.

So for p=7 (assuming GRH):
rank 0, 1, or 2 (not rank 1, assuming Sha is finite).
Perhaps more points could be found or Selmer Group Chabauty could be applied.
*/

quit;
