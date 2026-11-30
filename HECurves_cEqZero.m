/*
Construct hyperelliptic curves D_p corresponding to solutions (a,b,c) for x^13+y^13=z^p with 13|c and unit e=1 (occuring after descent over cubic field K); so the case involving the trivial solutions with c=0. Compute points/2-Selmer ranks for p = 5,7,11, assuming GRH throughout.
*/


// Basic setup
_<t>:=PolynomialRing(Rationals());
m4:=t^3+t^2-4*t+1; // Minimal polynomial of z+1/z+z^5+1/(z^5), where z is prim. 13th root of unity
K<r>:=NumberField(m4);
_<x>:=PolynomialRing(K);

// The curve D_p (rescaled from D_p', like C_p is rescaled from C_p'); not integral for p<=11
D:=func<p | HyperellipticCurve((r^2-r+1)*x^p+4^(p-1)*(r^2-r+1)^p/(r^2*13^4))>;

SetClassGroupBounds("GRH");

for p in [5,7,11] do
  print "--------------------------------------";
  print "p =", p;
  Dp:=D(p);
  Rp:=RationalPoints(Dp:Bound:=11); 
  print "#D_p(K) >=", #Rp; // Should give only the point at infinity
  Jp:=Jacobian(Dp);
  print "Computing 2-Selmer group S_2 of Jacobian J of D_p, assuming GRH";
  // TwoSelmerGroup seems infeasible to computed without GRH for p>=5
  time S2_p:=TwoSelmerGroup(Jp);
  print "#S_2 =", #S2_p; // for p=5,7,11: rank 0,0,1 resp.
  print "#J[2] =", #TwoTorsionSubgroup(Jp); // trivil 2-torsions
end for;
/*
So for p=5,7 (assuming GRH):
rank 0.
Checking torsion gives Rp is complete.

So for p=11 (assuming GRH):
rank 0 or 1; rank 1, assuming Sha is finite.
Perhaps another point could be found or Selmer Group Chabauty could be applied.
*/

quit;
