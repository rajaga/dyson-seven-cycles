# Paper III · Seven-cycles for Dyson rank

The main construction in DysonSeven.lean has no matching or arithmetic hypotheses. For each natural number n, its inputs are Ferrers diagrams with exactly 7n+5 cells. Diagram.rank is the first row width minus the first column length. Bridge.lean proves both round trips between rows and diagrams.

## Results to check

* Seven.Exit.Concrete.cutoffs fills all three fields of Cutoffs for N congruent to 5 modulo 7. Seven.Dyson.construction combines these with the Euler and cubic matchings.
* Seven.Dyson.sevenCycle proves rank advance by one and return precisely at multiples of seven. Seven.Dyson.rankAt and Seven.Dyson.compose give the general iterate and composition laws.
* Seven.Dyson.distinct and Seven.Dyson.exactlyOnce prove that the first seven iterates are distinct and contain exactly one partition of each rank residue.
* Seven.Dyson.equidistribution gives mutually inverse maps between any two rank classes. Seven.Dyson.rankBijection exposes the two inverse laws. Seven.Dyson.sameOrbit identifies the map with a specific iterate of the same cycle.
* Seven.Circuit.search follows the actual local moves with a step budget. Seven.Circuit.localExit proves eventual success for a correct port test. Seven.Circuit.successful proves agreement with the unique boundary mate whenever the search succeeds. Enumeration enters the finiteness proof only. The evaluator receives no listing of the states.

The construction uses classical choice, including selection of proved unique endpoints. The Lean maps are noncomputable. The results certify the mathematical construction with the variants documented below. This package does not certify compilation to an executable, equality to a JavaScript trace or the resource cost of a particular implementation. In particular, different local cancellations can give different orbits.

## Marked cutoff bridge

Threshold rebases the integer index at the ceiling of (rank minus k) divided by seven. StripRank deletes the zero bit with its nonnegative excess index. FoldMark transports charge and marks without a global finiteness assertion for the intermediate infinite cutoff series. StripDerivative swaps the first two charged factors when the mark is on the Euler product. The other branch leaves precisely the marks on the threshold. GammaRead checks both directions and the sign of the actual cutoff label.

LogProduct pairs the marked numerator with the four inverse factors. LogZero retains all four occurrences at node zero, including the repeated negative term. ZeroOnly cancels all but the mark at the zero factor in the other summands, then eliminates the double-zero cases. PackMark, EmitMark and SignedRow0 through SignedRow2 normalize all six surviving terms by explicit checked word paths. CloseCuts composes these paths with fixed-charge interpolation. DysonSeven reads the resulting packets into the three wiring rows, uses the six Euler and three cubic matches, then closes the signed paths and constructs the action.

## Cutoff interpolation

FoldAction proves the affine energy law with an invertible shift by four and extends finiteness to every integral sample. FourAction and CutoffGrid specialize the descent to the three required grids. Kernel constructs the four moving Jacobi series factors. KernelUnits and KernelTerms provide the signed inverse products at the designated node and the zero-factor cancellations elsewhere. AddEval and ActualNodes combine these local paths with Wnode and interpolate at fixed charge. The construction retains repeated entries in the node list. The sample operators use the convention that charge L contributes -14bL to doubled weight.

## Euler bridge

PacketIso, Columns, Normalized and Symbols distribute the multipliers, retain the partition labels modulo seven and apply the word programs to the signed rows. Ports, Emit, Rules and EulerPort realize the required R1, R2, CR3, R4, BR5 and AR6 with their external signs in Wiring.row order. The C expansion uses B then A. Six tensors these matches with the reciprocal XYZ and the negative marked zero-index theta packet before slicing at doubled weight 2N. This is necessary because the D and cutoff endpoints in Exit have no XYZ multiplier. A mere constant weight shift would lose the reciprocal objects. MarkedEnd supplies finite payloads for D times the three marked logarithmic derivatives. The Euler matchings needed by the certificate are discharged for all N. No additional matching hypothesis is used for the Euler rows.

## Cubic update and normalization convention

The manuscript uses j = J / E(Q)^3. The Lean X factors here are normalized single Jacobi series J, with no E(Q) denominator. The Euler identities are homogeneous after the row multipliers. In the final combinations, a low-key term before division by XYZ has net degree two. After division its degree is minus one. The common signed spectator in Concrete.residual is therefore the reciprocal XYZ times the negative marked series at index zero. Keeping that packet explicitly avoids silently setting the derivative of J to minus one. The marked reductions use this same residual packet throughout.

ThreeMarks takes the actual fixed-charge cubic cancellation. It transports total marks into the three-variable product, applies the signed product rule twice and composes at finite weight and charge. DropZero removes just the branches with unmarked zero-index factor. Seven.Exit.Differential.reduced is unconditional for each i from one through three. Opposite combines the pair of derivatives on opposite factors using the actual marks. CombineCubic transports the result back to each five-factor cubic. Nine turns the exceptional pair D(9)+U(9) into -D(2) by cancellation, with no remaining constant. Differential.normalizedMarks constructs a cancellation for each of the three resulting boards. Here U is an unmarked normalized theta factor and D is its marked packet. CubicPlans, CubicShape, Numerators, SignedInputs and CubicReduced apply the reciprocal products to the actual marked coordinates. The twelve verified word programs compare the four factor types in each cubic. SquareC distributes the two copies of C in the order BB, AB, AB, AA, with both mixed occurrences retained. Attached multiplies by the section D_5 and restores the common reciprocal spectator to the low keys. Readout and ReadMarks identify the resulting fixed-weight packets with the certificate's typed occurrences, using the two Rows and Diagram round trips. ThreeLeft supplies all three cubic matchings to completeRows, for N congruent to 5 modulo 7. The eulerRows and cubic matchings use the same sign and object definitions.

## Six cleared Euler rows

Rows7.six constructs a cancellation for each residue i+1 with i in Fin 6. It uses the series-index involution Zero.moves on Euler times partitions in place of the least-part toggle. This can change partners. TripleRows transports this cancellation across the XYZ spectator via cyclic index permutations. ProperRows gives finite alternating paths. Strip removes a leading unit by induction on the available weight, and ClearedRows applies this to the common E(Q) after removing the common shift. The four terms retain the XYZ multiplier. Their positive factor lists in residue-offset order 0,1,2,5 are YYZ, ZZX, XYZ, XXY, with signs +,-,-,+.

Inverse proves finiteness of reciprocal lists and the unit relation. Canonical supplies concrete finite word packets. ExpandC transports the quartic matching to the ordered sum B+A. Normalize executes adjacent exchanges and inverse cancellation through signed paths. Programs checks both reduction paths for each of 24 word identities. The programs match the individual factor strings. The subsequent modules complete the conversion to Wiring.EulerRows.

## Euler section update

The Quint, Sections, Cross, Evaluate and ClearEuler modules give a direct variant for section 7. At total charge r=3n+c+j, c in {0,1}, the short branch has sign parity c+r and doubled cost 3n²+(2c-1)n+j(j-1). At odd r exchange c with 1-c and send n to floor(r/2)-n. At r=2k the Euler index is m=k-2n for c=0 and m=2n+1-k for c=1. The parity of k-m gives the inverse branch. The cost becomes m(3m-1)+k(k-1). This bypasses the opposite-factor argument and can change the resulting matching.

Cross.sectionMatch gives the three denominator-cleared relations with numerator indices 2,3,1. The doubled shifts are 0,2,10 on the left and 4 on the right. Quint.dissection gives the external signs and the central term. These relations enter the assembled Euler rows. Direct, Residual and ShortProduct separately implement the even Euler cancellation and short-product identity, treating the zero-cost object explicitly.

## Wiring

* Leibniz implements the signed product rule on the actual finite mark indices of arbitrary packets. ZeroMark handles the zero-weight optional factor. Dot implements reflection of marked theta terms, zero sums and the two-zero-factor cancellation after the product rule. ShiftMark handles translation by seven with its extra unmarked copy.
* Blocks and FinalRows split a wire into two lists of labelled occurrences and remove the second list by finite alternating paths. The 32 and 34 slots are verified against the explicitly ordered signed Euler combinations. Their target prefixes are negative copies of T.
* MarkRows constructs each difference from the three unscaled lists, the marked cubic combinations and the target. The slot lists are computed from Labels.slots and keep both occurrences of 5. The three wires have 60, 56 and 52 occurrences. Lean checks the partner twice, the key and the sign at each occurrence. Close, ExitSlots, ExitMap and Certificate compose the wires and transport the five or four remaining slots to Diagram.Rest. The second slot conjugates the diagram. The fourth and fifth slots depend on the chosen residue.
* Payload at key 8 is a diagram with label zero. Keys 20 through 22 use actual gamma cutoffs of that diagram. The other keys use the same finite signed auxiliary family throughout. A key (i,a,b) for i below 7 is intended to carry a canonical word with z index i and a copies of A and b copies of B, with common normalization removed. Keys 11 through 13 are intended for the marked D terms. The types enforce shared payloads across equal keys. They do not supply those normalizations.

## Earlier modules


* Lanes, Gaussian, Family and Quartic specialize the descent to signed integer tuples. The quartic reflection for G(7-a,j) uses -j. The index 1-j is used in reflection of the negative argument with its corresponding shift.
* Cubic, CubicCases and ThetaPackets construct the three cubic cancellations at fixed charge, extend the matches to common denominators and transport marks. The product-to-sum matching uses the Jacobi construction.
* Bit, Deleted, Deletion and Reduction handle insertion and deletion, including the section condition on the ordinary partition. In the negative set and the Euler factor a positive part m is stored as m-1. Both lengths contribute to the weight.
* Rays handles the two infinite ranges by reflection and proves finiteness under the stated bound on k. Reindex and Complement transport the exceptional gap by repeated complementation.
* BitsEuler, Units and Sample combine the three Euler cancellations. The unique surviving contribution is an ordinary partition in the specified section with the eta shift.
* Assembled combines the two rays, the deleted terms below b and the exceptional term at b. Its input is already reduced. The packet called value retains the original section predicate. Theorem sectionOf gives the equivalent shifted predicate.

Bounded proves local finiteness for the full reduced packet at each node for k ≤ 2, including the case of an empty lower range.

ChargeLayer recovers the pre-evaluation weights and proves fixed-charge, fixed-weight finiteness for the reduced packet. The node matching need not preserve this charge. Compose formalizes composition by finite alternating paths. Its finishNode requires a matching into the reduced packet.

Four builds the n to n+7 matching on expanded tails for any fixed integer cutoff index. It also cancels the reflected residual sum at fixed total charge. Actual connects positive cutoffs and composes the shift for v ≥ 3. Minus realizes a negative cutoff as a reflected tail. Whole isolates the bilateral cancellation and implements the reflection case. Zero gives a direct Dyson cancellation away from the empty term. Convolution carries the completed cutoff relations to the four-charge shift using their finite endpoints. Iterate gives both directions for every integer number of four-charge shifts.

ProductJ constructs the signed product and series matching in the actual coordinates used for bit deletion. It composes the paths at fixed charge and weight and implements the union over all indices from zero through b.

## Checking this development

The supplied evidence records a clean single-unit check on Lean 4.37.0-rc2. The verifier orders the modules by imports, concatenates their sources and checks that unit in a temporary directory without project object files. The original imports can be checked separately with replay.py.

For a fresh check use Python 3 and the pinned Lean toolchain. Run python3 verify.py in a fresh extraction to compile one dependency-ordered source unit without project objects. Alternatively run python3 replay.py in another fresh extraction to build the modules individually including Audit.lean. Both commands write their own evidence. The checked declarations are the explicit def, abbrev and theorem lines selected by the audit generator. Constructors and automatically generated declarations have no separate count.

## Change to the proof of the bilateral cancellation in Section 4

The formal argument uses Dyson moves for the pentagonal sum. This passage is a proposed replacement in the manuscript. No originality claim is made for it.

Let $p(n)=n(3n+1)$ and $B_a(n,P)=2|P|+p(n)+2an$. These are doubled exponents. At $a=0$, split the integer index into $n=r$ and $n=-1-r$, with $r$ nonnegative. In ordinary exponents the two tails have weights
$$ |P|+p(r)/2,\qquad |P|+p(r)/2+2r+1 $$
and signs $(-1)^r$ and $-(-1)^r$. Apply the existing unilateral Dyson move with cutoff parameters 0 and 2 respectively. The extra unit of weight on the second tail is constant.

The first tail exits at $r=0$ and rank at most 0, the second at $r=0$ and rank at most 2. For a nonempty partition at the first exit, conjugate it to obtain $Q$ of nonnegative rank, then remove its first part $M$, pad the remainder to $M-1$ entries and add one to each. There is room because the length of $Q$ is at most $M$. The result has rank at most 2 and size $|Q|-1$. The inverse subtracts one from each of the $h$ parts, discards zeros, prepends $h+1$ and conjugates. The extra unit on the second tail restores equality of weights. The two maps are inverse even when $M=1$. This pairs all exits except the empty partition of the first tail. See Seven.Zero.spec and Seven.Zero.moves.

For the original parameter $a=k+7v$ with $0\le k\le 2$, reflect $n$ to $-n-t$ if $2a+1=3t$. Otherwise write $2a+1=6d+e$ with $e=\pm1$, then put $j=e(n+d)$. The identity
$$3B_a(n,P)=3B_0(j,P)-a(a+1)$$
transports the matching. The parity shift is constant. If $B_0=0$ and $B_a\equiv10\pmod{14}$, then $7\mid (2a+1)^2$, impossible for the three values of $k$. This handles both signs of $v$. The translated cancellation is Seven.Four.bilateral.

At a negative cutoff $a=-m$, the strictly negative indices have precisely the opposite of the signs of the reflected tail with parameter $m+2$ and offset $m+1$ in ordinary exponents. The inverse rank move with conjugation identifies its terminal objects with rank at most $-m$. The signed path construction first completes this cancellation at fixed $v$ and weight. Seven.Four.expandAll then gives the nonnegative-index expansion of the actual cutoff. Seven.Four.sevenTerms applies the shift by seven to these completed expansions.

## How the four-charge shift is assembled

Write $W_L$ for the charge-$L$ Jacobi sum with the actual section-five cutoff. The three reciprocal Euler factors can be adjoined by the spectator construction. The exponent used in the Lean files is twice the exponent of $q$. At $j$ the cutoff index is $v=L-j$.

First complete the signed relation Seven.Four.sevenTerms at fixed $v$. Only its endpoints enter Seven.Four.conv. The first endpoint costs $7j(j-1)+98j+98v+2|P|$ before the common shift $14(11+k)$. Adding that shift gives $W_L$ plus the debt $14(11+k+7L)$. In the second endpoint put $j'=j+7$. The cutoff index becomes $v-3=L+4-j'$. The common shift leaves exactly $7j'(j'-1)+2|P|$, and the parity reverses. The seven initial indices give the residual packet. Reflection preserves cost at fixed $L$ and reverses sign on that packet.

Seven.Four.shiftFour closes the alternating paths at each weight using finiteW and remnantFinite. This order matters. The proof does not bound the union of the intermediate unilateral tails across all $j$ before the per-cutoff cancellation. Such a bound would need a separate argument and is unnecessary.

## Fixed-charge reduction

GapEnd separates the final deletion gap. InputRel, WSource and SourceFiber relate the two infinite families and the truncated positive series to the actual cutoffs. FixedReduction.fromAnchor composes the finite paths at each charge. EvaluateFold.reduceSample then assembles the completed paths over all charges. The proof uses the explicit bound |L| ≤ evaluated weight + 3000, valid for k from 0 to 2 and b from 0 to 6. Seven.Reduction.evaluateFold constructs the signed matching to the section value at every one of those nodes. The final sample reflection may alter the original charge and occurs only after those paths terminate.
