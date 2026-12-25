# Checks for an independent reader

1. Inspect Diagram.cell, ideal, bound and area. Check that the rank used by Seven.Dyson.rankAt is largest part minus number of parts, including the sign convention for a negative residue. Check both round trips in Bridge.
2. Trace Seven.Dyson.construction through Seven.Exit.Concrete.cutoffs, assembleCuts and completeRows. Check whether any uninstantiated matching argument or oracle intervenes. Inspect the concrete pairings used for all twelve rows.
3. In Threshold and GammaRead check all signs and the cases where the ceiling is zero or negative. The negative interval uses index minus one minus the ordinal. Verify that no endpoint is duplicated.
4. In StripRank and StripDerivative check that deletion at zero and the swap on marked triples preserve the required weight. Distinguish charge-preserving composition from the final projection to weight.
5. Compare Kernel.interpolate0 through interpolate2, the actual nodes in ActualNodes and the six nonzero outputs in SignedRow0 through SignedRow2. Check the repeated 5 and both copies of each mixed product.
6. Audit finite paths at their actual composition points. In particular, check the bound on folded charges and the proof that a successful local search agrees with the circuit boundary. Decide which parts of the mathematical construction rely on classical choice.
7. Assess the Section 4 and Section 7 variants and the signed spectator described in lean/README.md. Compare against the paper and the separate executable. The formal result does not identify their partner functions point by point.
8. Rebuild in a fresh extraction and inspect the final declarations' types, dependencies and axiom reports. Treat the source-order replay and the separate-module replay as distinct tests.
