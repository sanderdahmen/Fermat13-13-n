/*
Construct the binary forms F,G,H (and constant d) and check the identity (1+d)*H^2 = F+d*G^4, which is the basis for constructing the hyperelliptic curves involved. Also check that the "extra" rational points (X_1, +/- Y_1) on the hyperelliptic curve C_5 do not correspond to solutions of the Generalized Fermat equation we consider (for p=5). 
*/


//Basic setup
_<t>:=PolynomialRing(Rationals());
m4:=t^3+t^2-4*t+1; // Minimal polynomial of z+1/z+z^5+1/(z^5), where z is prim. 13th root of unity
K<r>:=NumberField(m4);
_<X,Y>:=PolynomialRing(K,2); // homogenized version

// The forms F,G,H and constant d
Fac:=Factorization(X^13+Y^13);
F:=Fac[2,1];
assert F eq X^4 + r*X^3*Y + (r^2 + r - 1)*X^2*Y^2 + r*X*Y^3 + Y^4;
d:=1/(4*r^2);
G:=(X+Y);
H:=(X^2 + 1/5*(-2*r^2 + 8)*X*Y + Y^2);
//Checking the identity
print "(1+d)*H^2 = F+d*G^4 holds:";
(1+d)*H^2 eq F+d*G^4;


// Checking that (X_1,+/- Y_1 ) do not yield nontrivial solutions to our GFE (by checking nonexistence of linear factor for associated quartic form)
p:=5;
X0:=4*(r^2-r+1);
Y0:=2^(p-1)*(r^2-r+1)^(ExactQuotient(p+1,2))*(r^2+r-5);
X1:=4*r-4;
Y1:=176*r^2-288*r+96;
c:=(X1/X0)^p/(Y1/Y0)^2;
assert c eq 1/10609*(3080*r^2 + 4357*r - 11757);
print "Factorization of F-(X1/X0)^p/(Y1/Y0)^2*H^2:";
Factorization(F-c*H^2);

quit;
