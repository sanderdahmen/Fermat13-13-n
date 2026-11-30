/*
This file contains the computations to prove Theorem 1.2.
*/


// Basic setup
L<z>:=CyclotomicField(13); // Here z denotes a primitive 13-th root of unity
_<t>:=PolynomialRing(Rationals());
m4:=t^3+t^2-4*t+1; // Minimal polynomial of z+1/z+z^5+1/(z^5), where z is prim. 13th root of unity
K<r>:=NumberField(m4);
OK:=Integers(K);
_,KtoL:=IsSubfield(K,L);


// We define the elliptic curve F/K (as in p. 8669 of "A multi-Frey approach to Fermat equations of signature (r,r,p)"); here K is the cubic subfield of Q(zeta_13).

PL<x,y>:=PolynomialRing(L,2);
PK<x1,y1>:=PolynomialRing(K,2);
PLtoPK := hom< PL -> PK | Inverse(KtoL), [x1, y1] >;

f1:= x^2 + (z + 1/z)*x*y + y^2;
f2:= x^2 + (z^8 + 1/z^8)*x*y + y^2;
alpha:= z^8 + 1/z^8 - z - 1/z;
beta:= 2 - z^8 - 1/z^8;
gamma:= z + 1/z - 2;
A:=alpha*(x+y)^2;
B:=beta*f1;
C:=gamma*f2;

a4:=PLtoPK(3^3*13^2*(A*B + A*C + B*C));
a6:=PLtoPK(-3^3*13^3*(2*A^3 + 3*A^2*B - 3*A*B^2 - 2*B^3));

assert a4 eq (-13689*r^2 - 18252*r - 4563)*x1^4 + (13689*r^2 + 91260*r - 50193)*x1^3*y1 + (-59319*r^2 - 54756*r - 18252)*x1^2*y1^2 + (13689*r^2 + 91260*r - 50193)*x1*y1^3 + (-13689*r^2 - 18252*r - 4563)*y1^4;
assert a6 eq (296595*r^2 + 2254122*r - 652509)*x1^6 + (-6406452*r^2 - 6584409*r + 1601613)*x1^5*y1 + (1779570*r^2 + 25091937*r - 8541936)*x1^4*y1^2 + (-15422940*r^2 - 9253764*r + 1542294)*x1^3*y1^3 + (1779570*r^2 + 25091937*r - 8541936)*x1^2*y1^4 + (-6406452*r^2 - 6584409*r + 1601613)*x1*y1^5 + (296595*r^2 + 2254122*r - 652509)*y1^6;
// The Frey curve F could actually be defined directly using these a4, a6 (with no sanity check)

// The Frey curve F/K
function FreyF(a,b)
	E:=EllipticCurve([Evaluate(a4,[a,b]),Evaluate(a6,[a,b])]);
	return E;
end function;


// Now the elimination part starts

I2:=Factorization(2*OK)[1,1];
I3:=Factorization(3*OK)[1,1];
I13:=Factorization(13*OK)[1,1];

N11:=I2*I13;

print "Computing newforms of level Q2*Q13. Space of dimension", Dimension(NewSubspace(HilbertCuspForms(K,N11)));
time forms11:=Eigenforms(NewSubspace(HilbertCuspForms(K,N11)));
print "There are", #forms11, "newforms to eliminate.";
print "The degrees of the coefficient fields of the forms are ";
[Degree(BaseField(forms11[i])) : i in [1..#forms11]];

// This function is used to eliminate (exponents for) f using the prime q and NORMS of differences of traces
function BoundFormF(q,f,exponents)
    // q is the auxiliary prime
	// f is the form to eliminate
	// exponents should be a set with the prime exponents to eliminate; if no restrictions are known set exponents:={}
    // Note that the ouput is {} iff q does NOT bound any exponent.
    // Moreover, if the ouput is different from {}, then it contains q by construction, but this is harmless for the elimination procedure.
    B:=1;
    factQ:=Factorisation(q*OK);
    for x,y in [0..q-1] do
        if ([x,y] ne [0,0]) and (x le y) then
            Bxy:=0; 
            C:=FreyF(x,y);
            for i in [1..#factQ] do
                Q:=factQ[i,1];
                if LocalInformation(C,Q)[3] eq 0 then
                    // Here C has good reduction at Q
                    diffQ:=Norm(TraceOfFrobenius(C,Q) - HeckeEigenvalue(f,Q));
                else
                    diffQ:=Norm((Norm(Q)+1)^2 - HeckeEigenvalue(f,Q)^2);
                end if;
                Bxy:=Gcd(Bxy,Integers()!diffQ);
            end for;
            if Bxy eq 0 then
            	return {}; // Here p is unbounded
            else
              B:=B*Bxy;
            end if;
        end if;
    end for;
	assert B ne 0;
    Sf:={p : p in Set(PrimeDivisors(B)) | p notin {2,3,13}};
    if exponents ne {} then
      return (Sf meet exponents) join {q};
    else
      return Sf join {q};
    end if;
end function;

// This function is used to eliminate each form in a given space using specified auxiliary primes and NORMS of differences of traces
function BoundF(forms,AuxiliaryPrimes);
	print "Performing standard elimination for", #forms, "form(s) with set of auxiliary primes", AuxiliaryPrimes;
	for i in [1..#forms] do
		f:=forms[i];
		print "";
		print "Checking form no.", i;
		print "";
		Sf:={};
		bool:=0;
        for q in AuxiliaryPrimes do
            if bool eq 0 or Sf ne {} then
                print "Dealing with q =", q;
                Sq:=BoundFormF(q,f,Sf);
                if Sq ne {} then // Here f can be discarded for large enough p
                    if bool eq 0 then
                        print "This form can be eliminated for large enough p !";
                        Sf:=Sq;
                        bool:=1;
                    end if;
                    Sf:=Sf meet Sq;
                    Sf:={p : p in Sf | p notin {2,3,13}};
                end if;
                if Sf ne {} then
                    print "Prime exponent(s) remaining to eliminate =", Sf;
                end if;
            end if;
        end for;
		if bool eq 0 then
		    print "Form no.", i, "not eliminated for large enough p";
        else
            if Sf eq {} then
                print "Form no.", i, "is eliminated";
            else
                print "Form no.", i;
                print "with coefficient field:", CoefficientField(f) ;
                print "is not eliminated for prime(s):", Sf;
            end if;
		end if;
            print "--------------------------------------";
	end for;
	return "";
end function;

print "";
//Performing elimination for the 4 newforms at level Q2*Q13 using auxilliary primes 5,7,11:
BoundF(forms11,[5,7,11]);

print "";
print "There are only two isogeny classes of elliptic curves corresponding to forms i=1,2";
W:=ChangeRing(EllipticCurve("26b1"),K);
assert TraceOfFrobenius(W,3*OK) eq HeckeEigenvalue(forms11[1],3*OK); 
assert TraceOfFrobenius(W,3*OK) ne HeckeEigenvalue(forms11[2],3*OK); 
print "The", W;
print "corresponds to the newform i = 1 via modularity; this is checked by comparing trace of Frobenius at 3.";
print "This curve has a 7-torsion point, so its mod 7 representation is reducible, hence it cannot be congruent to the Frey curve after level lowering.";
assert #TorsionSubgroup(W) mod 7 eq 0;

quit;
