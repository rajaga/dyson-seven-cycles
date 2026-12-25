# Computing a seven-cycle from one partition

Start with ../paper/main.pdf. This is a new manuscript and implementation. Earlier reviews concerned a different version using four tagged copies and bipartite graph division. They do not certify this version.

## Try one input

Use Node.js 22 or a compatible runtime. Everything runs locally with standard libraries. Supply the positive parts in descending order.

```sh
node direct.cjs orbit 2 2 1
```

The output contains the cycle starting at rank residue zero, and the successor of the input. For this example the successor is [3,1,1]. The orbit command reads no stored witness. It constructs the signed circuits and follows paths for just the requested orbit. An optional cache reuses outputs of previously traversed directed paths. Use --uncached to disable it. The partition generator is used only for batch tests.

## Reproduce the checks

Run these commands in a working copy to regenerate the witness files.

```sh
node direct.cjs 5 --audit
node direct.cjs 12 --audit
node direct.cjs 19 --audit
node regression.cjs
python verify.py
node single.cjs 5 12 19
```

The batch command overwrites cycles-N.json. For each representative it walks each of the three paths forward and backward, checks identical reversed boundary traces, then checks rank, coverage and disjointness. The audit option checks the weight, sign, charge and reverse of every W shift reached on these runs. It may substantially increase runtime. The regression test includes the case where moving a distinct set into a list changes the charge seen by a mark.

The Python checker uses ordinary integer arithmetic. It derives the node labels and final templates independently of the JavaScript code, enumerates partitions separately and checks the recorded paths at their boundaries. It cannot independently prove that the interior of each composite edge follows the manuscript. The single-input test asks the orbit function to reconstruct the same cycle starting from each of its seven entries. The known row is used only for comparison.

## Reading the code

- Sections 1–3 use seq, prod, net, remove, marks, rect, jac, descent, quartic and cubic. The bit returned by a signed map specifies the side of its mate. Same-side returns reverse direction. net pairs opposite copies of identical formal words, transporting all slot contents. Digits are partition sections. X,Y,Z are normalized theta packets, U,V,W their marked index models, E the neutral distinct packet, and x,y,z,e ordered-list inverses.
- Sections 4–5 use tail, cutoff, wshift, sample, markedZero and markW. In the W tuple [l,p,j,u], the code's l is the manuscript's cutoff index v, p is the partition, j the Jacobi index and u three inverse lists. The total charge is l+j.
- Sections 6–7 use fourth, difference, quint, Vprod, Vlink, euler and rows. The three letters p,q,r in the circuit words denote the three signed cutoffs S_0,S_1,S_2. Inside difference the parameter k is the desired rank class r. The two hard-coded tables specify small signed copies of proven matchings. They contain no data about partition counts.
- Section 8 uses walk and orbit. The five boundary ports are ordered as in the paper, starting at zero. The JSON trace for a given cycle contains three lists, for r=1,2,3. Entries at positions 0 and 1, 2 and 3, and so on are the two ends of a composite matching. Intervening steps are the adjacent-cutoff joins. Port 2 stores an ordinary partition. Other ports store an index and a partition. Port 1 stores the conjugated representation. The sign and validity of each vertex can therefore be checked from the trace.

## Scope

There is no claimed practical running-time bound. JavaScript stack, memory and exact integer limits apply to the executable. The all-size claim concerns the mathematical construction. This version addresses a pointwise bijection. It makes no priority claim and gives no bounded collection of local Ferrers moves.

