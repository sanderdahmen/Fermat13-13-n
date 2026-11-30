/*
Construct hyperelliptic curves C_5 corresponding to solutions (a,b,c) for x^13+y^13=z^5 with 13 not dividing c and unit e=1 (occuring after descent over cubic field K); so the case involving the trivial solutions with a*b = 0. Applies Samir Siksek's "number field Chabauty" to determine all K-rational pionts on this genus 2 curve (with Jacobian of rank 2).
*/

// Importing Siksek's (slightly updated) number field Chabauty code
ChangeDirectory("chabnf");
load "JSearch.m"; // this also attaches "g2-jac.m" and "add.m"

// Basic setup
_<t>:=PolynomialRing(Rationals());
m4:=t^3+t^2-4*t+1; // Minimal polynomial of z+1/z+z^5+1/(z^5), where z is prim. 13th root of unity
K<r>:=NumberField(m4);
_<x>:=PolynomialRing(K);

// The curve C_5
p:=5;
C:=HyperellipticCurve(x^p+4^(p-1)*(r^2-r+1)^p/r^2);

// Apply number field Chabauty to determine all K-rational points on C
time pts:=ratPointsC(C);
assert #pts eq 5; // asserting there are indeed 5 points

quit;
