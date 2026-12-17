module

public import Solution

/-!
# Axiom Audit — Erdős Problem #663 (`growing_k` disproof)

Prints the axioms used by the main theorem and key supporting declarations to verify
that only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) appear
and no `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` is used.
-/

#print axioms Erdos663.erdos_663.variants.growing_k
#print axioms Erdos663.erdos_663_growing_k_false
#print axioms Erdos663.erdos_663_of_growing_k
#print axioms Erdos663Prep.witness
