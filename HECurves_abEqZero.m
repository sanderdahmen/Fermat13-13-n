/*
Construct hyperelliptic curves C_p corresponding to solutions (a,b,c) for x^13+y^13=z^p with 13 not dividing c and unit e=1 (occuring after descent over cubic field K); so the case involving the trivial solutions with a*b = 0. Compute points/2-Selmer ranks for p = 5,7,11, assuming GRH for p>5.
*/


// Basic setup
_<t>:=PolynomialRing(Rationals());
m4:=t^3+t^2-4*t+1; // Minimal polynomial of z+1/z+z^5+1/(z^5), where z is prim. 13th root of unity
K<r>:=NumberField(m4);
_<x>:=PolynomialRing(K);

// The curve C_p
C:=func<p | HyperellipticCurve(x^p+4^(p-1)*(r^2-r+1)^p/r^2)>;

// "standard" point (X_0,Y_0) could be definde by:
// P:=func<p | [4*(r^2-r+1),2^(p-1)*(r^2-r+1)^(ExactQuotient(p+1,2))*(r^2+r-5)]>;


p:=5;
print "p =", p;
Cp:=C(p);
Rp:=RationalPoints(Cp:Bound:=11); 
print "#C_p(K) >=", #Rp; // Should give 5 points
Jp:=Jacobian(Cp);
print "Computing 2-Selmer group S_2 of Jacobian J of C_p";
time S2_p:=TwoSelmerGroup(Jp);
print "#S_2 =", #S2_p; // rank 2
print "#J[2] =", #TwoTorsionSubgroup(Jp); // trivil 2-torsions
D1:=Rp[2]-Rp[1];
D2:=Rp[4]-Rp[1];
print "Jacobian has 2 points of order (0 meaning infinite order):";
Order(D1);
Order(D2);
/*
It will be checked later that D1 and D2 are indeed linearly independent.
Then rank 2, genus 2 over cubic field.
Hence NF-Chabauty could apply (which turns out to be the case, showing Rp is complete).
*/

SetClassGroupBounds("GRH");
for p in [7,11] do
  print "--------------------------------------";
  print "p =", p;
  Cp:=C(p);
  Rp:=RationalPoints(Cp:Bound:=11); 
  print "#C_p(K) >=", #Rp; // Should give 3 points
  Jp:=Jacobian(Cp);
  print "Computing 2-Selmer group S_2 of Jacobian J of C_p, assuming GRH";
  // TwoSelmerGroup seems infeasible to computed without GRH for p>5
  time S2_p:=TwoSelmerGroup(Jp);
  print "#S_2 =", #S2_p; // for p=7: rank 1; for p=11: rank 3
  print "#J[2] =", #TwoTorsionSubgroup(Jp); // trivil 2-torsions
  D:=Rp[2]-Rp[1];
  print "Jacobian has point of order (0 meaning infinite order):";
  Order(D);
end for;
/*
So for p=7 (assuming GRH):
rank 1, genus > 1.
Hence "standard" Chabauty should apply (which is indeed the case, showing Rp is complete).

So for p=11 (assuming GRH):
rank 1, 2, or 3 (not rank 2, assuming Sha is finite).
Perhaps more points could be found or Selmer Group Chabauty could be applied.
*/

quit;
