/-
  OrderedBigBlocks/AxiomAudit.lean

  Audits the exact axioms used by all main theorems of the Lean 4 formalization.
  Run: `lake env lean OrderedBigBlocks/AxiomAudit.lean`
-/
import OrderedBigBlocks

#print axioms OrderedBigBlocks.Exact.O_small_rows
#print axioms OrderedBigBlocks.Exact.prop21_matches_convolution_n1_to_n8
#print axioms OrderedBigBlocks.J2.universal_wronskian_identity
#print axioms OrderedBigBlocks.J2.alexandersson_j2_full
