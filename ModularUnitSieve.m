/*
We implement the unit sieve with modular information and perform it for all primes p \neq 13 in the range [5..47]. Thereby eliminating the extraneous unit in this prime range.
*/


//Basic definitions of the 13-th cyclotomic field L, its unique quadratic subfield F = Q(sqrt(13)), together with their rings of integers and unit group of L

L<z>:=CyclotomicField(13); // Here z denotes a primitive 13-th root of unity
OL:=Integers(L);
UL,phi:=UnitGroup(OL);

F<w>:=QuadraticField(13); // Here w denotes a square root of 13
OF:=Integers(F);
_,FtoL:=IsSubfield(F,L);


// We define the elliptic curve E/Q(sqrt(13)) (as in p. 8666 of "A multi-Frey approach to Fermat equations of signature (r,r,p)").

PL<x,y>:=PolynomialRing(L,2);
PF<x1,y1>:=PolynomialRing(F,2);
PLtoPF := hom< PL -> PF | Inverse(FtoL), [x1, y1] >;

f1:= x^2 + (z + 1/z)*x*y + y^2;
f2:= x^2 + (z^3 + 1/z^3)*x*y + y^2;
f3:= x^2 + (z^4 + 1/z^4)*x*y + y^2;
alpha:= z^4 + 1/z^4 - z^3 - 1/z^3;
beta:= z + 1/z - z^4 - 1/z^4;
gamma:= z^3 + 1/z^3 - z - 1/z;
A:=alpha*f1;
B:=beta*f2;
C:=gamma*f3;

a4:=PLtoPF(3^3*(A*B + A*C + B*C));
a6:=PLtoPF(-3^3*(2*A^3 + 3*A^2*B - 3*A*B^2 - 2*B^3));

assert a4 eq 1/2*(27*w - 351)*x1^4 + (-108*w + 351)*x1^3*y1 + (108*w - 702)*x1^2*y1^2 + (-108*w + 351)*x1*y1^3 + 1/2*(27*w - 351)*y1^4;
assert a6 eq (-135*w + 702)*x1^6 + 1/2*(1539*w - 7371)*x1^5*y1 + (-2025*w + 7371)*x1^4*y1^2 + 1/2*(4779*w - 20709)*x1^3*y1^3 + (-2025*w + 7371)*x1^2*y1^4 + 1/2*(1539*w - 7371)*x1*y1^5 + (-135*w + 702)*y1^6;
// The Frey curve E could actually be defined directly using these a4, a6 (with no sanity check)

// The Frey curve E/Q(sqrt(13)):
function FreyE(a,b)
	E:=EllipticCurve([Evaluate(a4,[a,b]),Evaluate(a6,[a,b])]);
	return E;
end function;


/*
list of (p,q) used in the sieve with modular information
p is the exponent in x^13+y^13=z^p 
q is the auxiliary prime that discards the extraneous unit using modular information
*/
ppqq:=[[5,19], [7,11], [7,19], [11,23], [17,103], [19,7], [23,139], [29,233], [31,37], [37,11], [41,163], [43,7], [47,281]];
// Note that for p=7 we check for q=19 (used in the initial exposition in the paper), as well as for q=11 (the smallest q that works for p=7).
 
// Performing the sieve
for pq in ppqq do

	p,q:=Explode(pq);
	k:=Integers()!GF(p)!(-1/12);
	assert (12*k + 1) mod p eq 0;
	print "Working with (p, q) =", [p,q];

	Qp,pi:=UL/(p*UL);
	psi:=Inverse(pi)*phi;

	print "We will elimintate the extraneous unit using information coming from a Frey curve over Q(\sqrt{13}); with modular information at q =", q;
	qIdeals:=Factorisation(q*OL);

	// The set \mathcal{P} at the auxiliary prime q
	pairsModq:=[<a,b> : a,b in [0..(q-1)] | [a mod q, b mod q] ne [0,0] and a le b];
	if (q-1) mod p eq 0 then
		pairsModq2:=[pr : pr in pairsModq | (pr[1] + pr[2]) mod q in {x^p : x in Integers(q)}]; 
		assert #pairsModq ge #pairsModq2;
		pairsModq := pairsModq2;
	end if;

	// The codomain of the maps \phi and \pi at the auxiliary prime q
	ResFieldsq:=[<f,m> where f,m:=quo<OL | I[1]^I[2]> : I in qIdeals];
	MultGroupsq:=[<f,m> where f,m:=MultiplicativeGroup(pair[1]) : pair in ResFieldsq];
	Quotientsq:=[<f,m> where f,m:=MultGroupsq[i,1]/(p*MultGroupsq[i,1]) : i in [1..#qIdeals]];
	Mapsq:=[ResFieldsq[i,2]*Inverse(MultGroupsq[i,2])*Quotientsq[i,2] : i in [1..#qIdeals]];
	Cq,incq,pjq:=DirectSum([pair[1] : pair in Quotientsq]); 
	assert #incq eq #qIdeals;
	imgenq:=[&+[incq[i]((Mapsq[i])(psi(Qp.j))) : i in [1..#qIdeals]] : j in [1..#Generators(Qp)]];
	QptoCq:=hom<Qp -> Cq | imgenq>;

	// The map \phi at the auxiliary prime q 
	function pairToLocalUnits(pr,inc,Maps,pIdeals,z);
		localUnit:=&+[incq[i](Mapsq[i]((pr[1]+pr[2]*z))) : i in [1..#qIdeals]];
		return localUnit;
	end function;

	unitL:=pairToLocalUnits(<13^k,-13^k>,incq,Mapsq,qIdeals,z);
	print "We compute all the mod", q , "pairs giving rise to the extraneous unit.";
	unitLPairs:=[];
	for pr in pairsModq do
		if pairToLocalUnits(pr,incq,Mapsq,qIdeals,z) eq unitL then 
			Append(~unitLPairs,pr);
		end if;
	end for;
	print "The pairs (a,b) modulo", q, "giving rise to the extraneous unit are:";
	unitLPairs;
	print "";

	Sol101:=FreyE(1,0);
	Sol111:=FreyE(1,1);

	print "We check that the traces of the Frey curve evaluated at the pairs that give rise to the extraneous unit are not congruent mod p to the traces of the Frey curves associated with the trivial solution (1,0,1) or with the pseudo solution (1,1,*).";
	qIdeals13:=[I[1] : I in Factorisation(q*OF)]; // primes in Q(\sqrt{13}) above q
	TracesExtraneousUnitPairs:=[<TraceOfFrobenius(FreyE(pr[1],pr[2]),Q) mod p : Q in qIdeals13> : pr in unitLPairs];
	print "Traces of Frobenius modulo p at primes in Q(\sqrt{13}) above q of the Frey curve evaluated at the pairs giving the extraneous unit:";
	SequenceToSet(TracesExtraneousUnitPairs); // Possible speedup above by working projectively
	print "Traces of Frobenius modulo p at primes above q of the Frey curve evaluated at (1,0,1):";
	<TraceOfFrobenius(Sol101,Q) mod p : Q in qIdeals13>;
	print "Traces of Frobenius modulo p at primes above q of the Frey curve evaluated at (1,1,*):";
	<TraceOfFrobenius(Sol111,Q) mod p : Q in qIdeals13>;
	if <TraceOfFrobenius(Sol101,Q) mod p : Q in qIdeals13> notin TracesExtraneousUnitPairs then
		b101:=true; else b101:=false;
	end if;
	if <TraceOfFrobenius(Sol111,Q) mod p : Q in qIdeals13> notin TracesExtraneousUnitPairs then
		b111:=true; else b111:=false;
	end if;
	print "Eliminated extraneous unit for p =", p, ":", b101 and b111;
	print "--------------------------------------";
end for;

quit;
