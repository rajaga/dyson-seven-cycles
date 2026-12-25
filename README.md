# Seven-cycles for Dyson rank from individual partitions

Paper III. The independent module rebuild uses the same pinned compiler and standard library in a separate empty build directory. All 1,921 reports agree with the combined-source run. The two builds share the Lean kernel and source files.

[Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof guide](lean/README.md) · [Review checklist](Review.md) · [JavaScript algorithm](code/README.md)

## Main results

For each partition of 7n+5 the Lean construction advances the Dyson rank by one modulo seven. The first seven iterates are distinct and contain every residue once. The construction gives mutually inverse maps between each pair of rank classes.

Start with [DysonSeven.lean](lean/DysonSeven.lean) and [Pointwise.lean](lean/Pointwise.lean). The input type Diagram represents a Ferrers diagram with exactly the stated number of cells. The diagram and row representations are related in [Bridge.lean](lean/Bridge.lean). No cutoff witness is needed from the caller.

## Scope and evidence

The Lean proof uses classical choice. Its two alternative cancellations and normalization convention are described in the proof guide. The mathematical maps and the JavaScript program may choose different partners. The paper's implementation and complexity claims require separate review.

The clean check uses Lean 4.37.0-rc2 and the standard library. It concatenates 144 project sources in dependency order into an empty build directory and checks 1,921 explicit definitions, abbreviations and theorems with #print axioms. The permitted axioms are propext, Classical.choice and Quot.sound. See [the full log](lean/evidence/Full.log), [ledger](lean/evidence/ledger.json), [module order](lean/evidence/order.json) and [source digests](lean/evidence/sources.json). The count excludes generated declarations, constructors and structure headers.

## Reproduce locally

Use Python 3.10 or newer with assertions enabled. After extracting this archive run the following from its root.

~~~sh
python -B check.py --integrity-only
~~~

For an exact check of an untouched release extraction run
`python3 -B check.py --integrity-only --strict`. This mode rejects every
unlisted file, including local build products and Git metadata. Keep output
logs outside the extraction. Ordinary integrity checks permit additional
local files but require all three cycle fixtures and their verification scripts.

For an actual rebuild, install the pinned Lean toolchain through elan and Node.js 22 or compatible. Run one of these commands.

~~~sh
python -B check.py
python -B check.py --modules
~~~

The first replays the clean combined-source check. The second builds the individual modules and Audit.lean in a fresh directory. Both compare the resulting ledger to the supplied ledger and then run the Python and Node checks. The [module replay](module-replay/build.log) and the combined build use the same sources, toolchain and declaration ledger. Both logs are included. The integrity-only option checks consistency without invoking Lean. It checks both SHA256SUMS files and reconstructs the combined Lean input for the bundle digest. Both full runs also compare all Appendix A pairs with the executable and the two Lean wiring maps. Run this comparison alone with node code/appendix.cjs. A checksum manifest alone cannot attest to the origin of the files.

The Python checks passed for 16, 17 and 16 template pairs. The marked-zero regression passed 11,008 forward and nine reverse cases. Replaying the JavaScript orbit query for every saved input gave the expected 1, 11 and 70 cycles at sizes 5, 12 and 19 respectively. The tests cover 574 positions. They reuse a local cache within each size.

## Citation and licensing

Arun Rajagopalan, Vidai Labs. [ORCID](https://orcid.org/0000-0001-7245-0420). See the manuscript for attribution and AI assistance. The manuscript source and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The MIT license applies to original software, proof sources and accompanying software documentation. Third-party dependencies retain their own licenses.
