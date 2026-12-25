"""Last step of the workflow. Reads the output of `lake env lean TUAxioms.lean` and prints one RESULT line.
Exit code 1 if a main theorem is missing, if an axiom other than the three standard ones is used (a proof with `sorry` uses `sorryAx`),
or if the number of answers differs from the number of `#print axioms` lines."""
import os, re, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = """TUStatements.defect_iff TUStatements.flux_criterion TUStatements.definite_form_pos TUStatements.definite_form_neg TUStatements.definite_form_rank
TUStatements.blocks_flux_criterion TUStatements.blocks_infinite_indices TUStatements.d_bounds TUStatements.c_formula TUStatements.c_bounds
TUStatements.C31_eigenvalue TUStatements.C_simple TUStatements.C30_C32_gap""".split()
here = os.path.dirname(os.path.abspath(__file__))
text = " ".join(open(sys.argv[1], encoding="utf-8").read().split())
asked = [l for l in open(os.path.join(here, "TUAxioms.lean"), encoding="utf-8") if l.startswith("#print axioms")]
found = {m[0]: {a.strip() for a in m[1].split(",")} for m in re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", text)}
found.update({name: set() for name in re.findall(r"'(\S+)' does not depend on any axioms", text)})
bad = ["missing: " + t for t in MAIN if t not in found]
bad += [f"{t} uses {', '.join(sorted(a - ALLOWED))}" for t, a in sorted(found.items()) if a - ALLOWED]
if len(found) != len(asked): bad.append(f"{len(asked)} theorems asked for, {len(found)} answers")
for b in bad: print(b)
print("RESULT LEAN " + (f"FAILED ({len(bad)} problems)" if bad else f"ALL PASSED: {len(found)} theorems, among them the {len(MAIN)} main ones, only the three standard axioms"))
sys.exit(1 if bad else 0)
