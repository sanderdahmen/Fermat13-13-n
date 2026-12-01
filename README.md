# On the generalized Fermat equation $x^{13} + y^{13} = z^n$

Below we describe supplementary electronic resources accompanying the paper *On the generalized Fermat equation $x^{13} + y^{13} = z^n$* by Alex J. Best, Sander R. Dahmen, and Nuno Freitas

### For Magma, we have .m files for code and .out files for their output
**Section 2**:
- `FormsIdentityAndFactorization`

**Section 3**:
- `CurveF_elimination`

**Section 4**:
- `UnitSieve` (for the sieve without modular information)
- `ModularUnitSieve` (for the sieve with modular information)

**Section 5**:
- `HECurves_abEqZero` (for the whole section)
- `ApplyNFChabauty13-13-5_abEqZero` (for $p = 5$; the Magma code uses the files in the subdirectory `chabnf`)

**Section 6**:
- `HECurves_cEqZero` (for the curves $D_p$)
- `HECurves_ExtraUnit` (for the curves $C_{p,e}$)

All computations were performed using Magma V2.30-1 on a machine with a 2.4 GHz 8-Core Intel Core i9 processor. At the bottom of each `.out` file, the total time and total memory usage are given.
