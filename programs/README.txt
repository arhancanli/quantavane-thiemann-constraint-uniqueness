Programs for "The symmetric Hamiltonian constraint of loop quantum gravity is not essentially self-adjoint: vertices of valence three".
Python 3 with numpy, mpmath and python-flint. Every program prints "ok" or "FAILED" for each statement, contains wrong statements as controls
that have to be rejected, and ends with "RESULT ALL CHECKS PASSED". All of them together need less than a minute on one core.

    pip install numpy mpmath python-flint
    ./run_and_check.sh python3 null_value_a.py        (and so on)

Used in the proof, with rigorous error bounds, each statement by two programs that share no code:

null_value_a.py   Proposition on the null vector: C_31 has exactly one eigenvalue s0 in 1.1603562706 +- 1e-9, it is simple, and C_30, C_32
                  have none within 1.1e-6 of the centre. Ball arithmetic (python-flint), counting of negative pivots.
null_value_b.py   The same with integers of fixed length and test vectors, no pivots, no library.
ray_a.py          Proposition on the ray, for all |l-1.6| <= 1e-9 and |s0-1.1603562706| <= 1e-9: existence, position, three real frequencies.
                  Ball arithmetic, automatic differentiation of the definitions.
ray_b.py          The same for |l-1.6| <= 1e-8 and |s0-1.16035627| <= 1e-6, from closed forms, with the interval arithmetic of mpmath.
The tail of the Jacobi matrices (N >= 64) is estimated by hand in the paper.

Additional checks, not used in the proof:

null_value_c.py   d_N and beta_N for N < 60 from the action of the operators on states, with rigorous error bounds, against the closed forms;
                  another tail bound; the eigenvalue once more by a third method.
cell_matrices.py  Theorem on the leading part, floating point: the whole expression for T with finite matrices at small mu, N <= 3.
cell_spins.py     Theorem on the leading part, floating point: the operator at spins 1000 and 2000, for arcs with l = 0, N <= 2.
ray_weights.py    Floating point, for the sections added in version 2.0: <Phi,Phi> and the time to infinity, the ray for loops with weights and
                  its image under the exchange of two edges, and the rate of the phase with respect to the relative holonomy of tangent edges.

run_and_check.sh  Runs one program and succeeds only if it ends without an error, prints exactly one RESULT line, and this line is
                  "RESULT ALL CHECKS PASSED".
