# Lean proofs of three parts of the paper

Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679 (`lake-manifest.json` is included). No `sorry`, no `native_decide`, no added axiom, no `set_option`.
`TUAxioms.lean` prints the definitions, the main statements and the axioms used by every theorem: at most `propext`, `Classical.choice`, `Quot.sound`.

"The paper" is A. Canli, "The symmetric Hamiltonian constraint of loop quantum gravity is not essentially self-adjoint: vertices of valence three" (version 2.1,
25 December 2026), in the folder `paper`. The numbers of theorems, lemmas and formulas quoted here are the same in versions 1.0, 2.0 and 2.1.

**These files do not prove the theorem of the paper.** They prove three parts of its proof:

1. the abstract criterion: a flux at infinity that is not zero excludes self-adjointness, and infinitely many independent fluxes of one sign make a deficiency index infinite;
2. the closed forms: the numbers d_N and c_N(M), their bounds and their limit (Lemma 6);
3. the eigenvalue of the Jacobi matrix C_31 near 1.1603562706, and the gap in C_30 and C_32 (Proposition 7), which rests on computer programs in the paper.

## What is not formalised

- The operators themselves: holonomies, volume, the Lorentzian part T, the Euclidean part H^E, the functions on SU(2)^3.
- The expansion of T at large spins (Lemma 3, Lemma 4) and its leading part (Theorem 5). **That d_N and beta_N are the matrix elements of the operator is therefore not proved in Lean**; the files start from the formulas.
- That the solutions in part 3 are the eigenvectors of an operator C_M on the square summable sequences, that C_30 - s_0 and C_32 - s_0 have bounded inverses, and that the eigenvector of C_31 decreases exponentially.
  The first is elementary, because the entries of C_M are bounded by part 2. The paper uses the others in Section 7.
- The fixed ray and its frequencies (Lemma 8, Proposition 9). Proposition 9 rests on two other programs.
- The normal form, the construction of the vectors psi_n and their size (Lemma 10 to Proposition 13), and the value of their flux in the proof of Theorem 15. In part 1 the square summability and the limit of the flux are hypotheses.
- That the exchange of two edges reverses the sign of the operator. In part 1 this is a hypothesis.
- The passage from fixed arcs to the full operator, to all lapse functions and to all other vertices (Lemma 16, Proposition 17, Theorem 1, Corollary 2).
- Sections 13 to 15 of the paper: vertices of higher valence, the whole kinematical space, symmetries (Proposition 18 to Remark 30).

## Files

| file | content |
| --- | --- |
| `TUStatements.lean` | the main statements with all hypotheses written out |
| `TUForm.lean` | boundary form, solutions of T* phi = z phi, the criterion |
| `TUBlock.lean` | symmetric block operators on a Hilbert sum, cut-offs, flux |
| `TUExchange.lean` | a unitary map that takes T to -T |
| `TUNumbers.lean` | d_N, beta_N, o_N, c_N(M) with the formulas of the paper; Lemma 6(a); c_N(M)^2 in terms of fourth roots |
| `TUTail.lean` | Lemma 6(b) and the limit |
| `TUJacobi.lean` | eigenvalues of Jacobi matrices with zero diagonal, without spectral theory |
| `TUInterval.lean` | intervals with natural numbers; enclosures of c_N(M)^2 for N < 64 |
| `TUEigen.lean` | the finite certificate for C_30, C_31, C_32 |
| `TUAxioms.lean`, `check_axioms.py` | printout and test of the axioms |

## Part 1: the criterion

T is a densely defined symmetric operator on a complex Hilbert space (Mathlib's `LinearPMap`), T* its adjoint, B(psi, psi') = (psi, T* psi') - (T* psi, psi').

| statement in words | name in `TUStatements` |
| --- | --- |
| `defect T z` is the space of the solutions of T* phi = z phi | `defect_iff` |
| if B(psi, psi') is not zero for one pair of vectors in the domain of T*, then T is closable and its closure is not self-adjoint (a simple case; the paper needs Lemma 14) | `flux_criterion` |
| **Lemma 14**: if -i B(psi, psi) > 0 on the non-zero vectors of a subspace of infinite dimension, then T* phi = i phi has infinitely many independent solutions; if it is < 0, the same for T* phi = -i phi | `definite_form_pos`, `definite_form_neg` |
| the algebraic dimension of the solutions of T* phi = i phi is at least that of such a subspace (an addition, not used in the paper) | `definite_form_rank` |
| T given by symmetric blocks between the summands of a Hilbert sum, each summand connected with finitely many others, on the finite sums: if two square summable families have square summable formal images, and their flux through finite cut-offs has a limit that is not zero, then the closure of T is not self-adjoint | `blocks_flux_criterion` |
| infinitely many such families with limits c_a i on the diagonal, c_a > 0, and zero off the diagonal: they are linearly independent and T* phi = i phi has infinitely many independent solutions; if a unitary map takes T with its domain to -T, the same holds for T* phi = -i phi | `blocks_infinite_indices` |

*Proof.* Not by von Neumann's decomposition. For psi in the domain of T* and every x in the domain of T, 4 Im(psi, T* psi) <= |(T* + i) psi - (T + i) x|^2. So the flux of psi is not positive
if (T* + i) psi lies in the closure of the range of T + i, and the projection of (T* + i) psi on the solutions of T* phi = i phi is injective on the subspace.
The blocks are Step 2 of the proof of Theorem 15 and the general part of Step 3.

*Infinite.* "Not of finite dimension" is the same as "infinite deficiency index". For infinite dimensions Lean's cardinal number in `definite_form_rank` counts a linear basis, while a deficiency index counts an orthonormal basis. So nothing is said here about the
cardinality of the continuum in Corollary 26.

*The hypotheses and the paper.* A cut-off sequence consists of real functions chi_R on the index set with finite support and values between -1 and 1 that tend to 1 at every index. (So the index set is countable. In the paper it consists of triples of spins.) That the
families and their formal images are square summable is Proposition 13 with Step 1 of the proof of Theorem 15. In the paper the cut-off acts before the transformation of the packets and is not of this form. But for square summable families with square summable images
the flux tends to B for every cut-off sequence (`TU.Blocks.tendsto_flux`). So the value B(psi_n, psi_n') = (i/2) g_0 rho m_0 for n = n', and zero otherwise, that Step 3 computes by hand gives the limits, with c_a = g_0 rho m_0 / 2 > 0. This value is not proved in Lean.

## Part 2: the closed forms

| statement in words | name |
| --- | --- |
| d_N = 2^(1/4) (2N+1)^(1/2) ((N+1)^(1/4) - N^(1/4))^3 > 0, formula (23); **Lemma 6(a)**: d_N >= (2^(1/4)/64) (N+1)^(-7/4) for all N, and d_N <= C N^(-7/4) for N >= 1 with C = 3^(1/2) 2^(1/4)/64 | `d_bounds` |
| c_N(M) = o_N (N+M+1)^(1/2) / (d_N d_(N+1))^(1/2), formula (41), with o_N = 2^(3/4) abs(beta_N), formula (39); beta_N is defined by the formulas (22). This is a definition, written out | `c_formula`, definitions in `TUNumbers.lean` |
| **Lemma 6(b)**: 0 < c_N(M) <= 0.3421 for N >= 64 and M <= 47; for fixed M, c_N(M) tends to 1/4 | `c_bounds` |

All exponents 1/2, 1/4, 3/4, -7/4 are real numbers (the printout of Lean shows `2 ^ (1 / 4)` without the type).

*Proof of (b).* As in the paper with y = 1/(N+1), but with enclosures of the fourth roots by polynomials in y instead of single numbers.

## Part 3: the eigenvalue

An eigenvector of C_M for the real number s is a non-zero complex sequence f with convergent sum of abs(f_N)^2 and c_0 f_1 = s f_0, c_N f_N + c_(N+1) f_(N+2) = s f_(N+1) for all N >= 0.
C_M is not introduced as an operator on the space of square summable sequences.

| statement in words | name |
| --- | --- |
| **Proposition 7**: C_31 has exactly one real eigenvalue s with abs(s - 1.1603562706) <= 10^(-9) | `C31_eigenvalue` |
| it is simple: two eigenvectors for the same number are proportional (all M <= 47) | `C_simple` |
| C_30 and C_32 have no eigenvalue at a distance <= 10^(-6) from it | `C30_C32_gap` |

*Proof.* A continued fraction, as in Program A of the paper, but run from the site 64 downwards, and with no use of Sylvester's law of inertia or of spectral theory. Put
x_N = c_N f_(N+1)/f_N; then x_N (s - x_(N+1)) = c_N^2. If the recursion has an upper solution at a number a >= 9/8, then for every s >= a it has a bounded solution x_2, x_3, ..., and s is an
eigenvalue if and only if (x_2 - s)(c_0^2 - s^2) = s c_1^2. Existence follows from the intermediate value theorem for the truncated recursions and compactness, uniqueness because x_2 does not increase with s.
What remains are inequalities for lists of 63 numbers. All of them are statements on natural numbers (multiples of 10^(-40)) and are evaluated by the kernel of Lean with `decide +kernel`. The tables of
fourth roots, quotients and lists are computed when the file is compiled (`eval%`) and enter the proofs as numbers; nothing is assumed about them. For N >= 64 the bound of Lemma 6(b) is used.

## Build

    lake exe cache get
    lake build
    lake env lean TUAxioms.lean > axioms.txt
    python3 check_axioms.py axioms.txt

The workflow `.github/workflows/lean.yml` does this, searches the files for `sorry`, `native_decide` and `axiom`, and replays every file with proofs through the kernel with `leanchecker`.
The last line of a successful run is `RESULT LEAN ALL PASSED: 227 theorems, among them the 13 main ones, only the three standard axioms`. The number 227 counts all auxiliary statements. The 13 main ones are those of `TUStatements.lean`.
