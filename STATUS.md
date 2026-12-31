# Proof scope and status

**Independent research preprint · v1.0.0 · Not peer reviewed.**

The [paper](paper/main.pdf) addresses [Chen–Munagala–Sankar, §6, Conjecture 1](https://arxiv.org/pdf/2509.15137v2#page=42) for all three offsets, as well as the preceding exact-balance question for two districts. The argument on paper covers arbitrary aspect ratios. The limit requires the shorter side to grow; the fixed-offset comparison also covers bounded heights. The fairness conclusion is for sufficiently large dimensions, not for all thin strips.

## Lean scope: scoped

Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All 25 modules exited 0 under warnings-as-errors. All 49 axiom reports use only propext, Classical.choice and Quot.sound. The finite switch, repair and entropy arguments, quantitative three-offset comparison from stratum data, and weighted probability comparison are verified. Grid instantiation, asymptotics and use of the smooth theorem are paper arguments. Three independent-check scripts exited 0.

The finite model uses a symmetric loopless adjacency relation and a vertex order. A state specifies a two-coloring and a symmetric set of forest edges. Same-color vertices are connected and each nonempty induced subgraph has a vertex of degree at most one. Both colors must be present. The volume counts red vertices.

| Result | Formal components |
|---|---|
| Leaf moves | [Pair](lean/Pair.lean), [Switch](lean/Switch.lean), [Degree](lean/Degree.lean): preserve the two trees, prove involutivity, locality, degree perturbation and the signed unit volume change. |
| Local repair | [Extend](lean/Extend.lean), [Repair](lean/Repair.lean), [Square](lean/Square.lean): extend an obligatory forest to a spanning forest in the permitted graph. The clipped chart with the nearest-color hypothesis yields a color-preserving installation. |
| Coding | [Injection](lean/Injection.lean), [Join](lean/Join.lean), [Plant](lean/Plant.lean), [Batch](lean/Batch.lean), [Packing](lean/Packing.lean): tree plus marked edge encoding, simultaneous repairs, output-dependent marks, 23 bits of choices versus at most 22 bits of decoding per installation. `Contour.Pair.Packing.discount` gives the resulting counting bound. |
| Concentration | [Tilt](lean/Tilt.lean), [Tail](lean/Tail.lean), [Band](lean/Band.lean): exponential transform on closed families, two signs on a separated class, and the exceptional-set estimate from two such classes. No independence is assumed on a fixed volume layer. |
| Comparison | [Conductance](lean/Conductance.lean), [Layers](lean/Layers.lean), [Stratum](lean/Stratum.lean), [Strip](lean/Strip.lean), [Compare](lean/Compare.lean), [Price](lean/Price.lean), [Assembly](lean/Assembly.lean): exact marked flow balance, error bound, summation, marked window and `Contour.Pair.Data.comparison`. The latter gives interval [1/3,1] and error at most 24a about 1/2 for offsets 1, 2, 3 when a ≤ 1/48 under the stated data. |
| Weighted comparison | [Smooth](lean/Smooth.lean), [Fair](lean/Fair.lean): finite Abel summation and `Contour.Pair.local_law`, a probability comparison with a weighted exception term for a preserved test in the doubled one-sided sum. |
| Additional estimates | [Barrier](lean/Barrier.lean) proves the finite walk escape inequality and the numerical coupling margin. [Squares](lean/Squares.lean) proves a product bound for finite trials with repair maps and bounded codes. |

**Explicit assumptions and remaining paper arguments.** In [Assembly](lean/Assembly.lean), each layer is covered by strata indexed by cut size. Supplied data include the reference-tree bound, window locations, capacity and degree bounds, a missed-tile count, local installation codes, and parameter inequalities. No bound on a neighboring layer's total volume is assumed. The paper supplies these data for actual grids. In particular the planar-dual and Wilson arguments, use of the fixed-edge splitting lemma, tile enumeration, selection of disjoint boxes, placement of the coordinate charts, asymptotic estimates, short-strip construction and translation from named to unnamed counts are paper arguments. The limits, marked observations, color symmetrization and use of the original smooth theorem to obtain exact fairness are not claimed as end-to-end Lean results.

## Independent checks

- [Edge enumeration](verification/enumerate_forests.py) compares the entire colored-volume sequence on six small grids with induced Laplacian cofactors and frontier counts. It checks reversibility, local degree change, orbit binomials and exact marked flux. It also checks old-edge reconstruction after local repairs, including larger deterministic stress samples. The latter are not draws claimed to be uniform.
- [Strip checks](verification/strip_checks.py) verify the harmonic barrier for 128 parameter pairs up to 50 steps, cut geometry on five grids, widening of balanced cuts with opposite pure ends, and disjoint equal-size branches on all 1,296 labeled trees on six vertices.
- [Frontier](verification/frontier.py) computes exact unordered counts from signed connectivity states on boards through 8 × 8. Only the central coefficient is divided by two.

The [outputs](verification/verify.log) are cross-checks, not proofs of asymptotic claims.

## Attribution and disclosure

Yuanhongde Wang is the sole author. AI assistance included development of the arguments, formalization, programming, drafting and editing. See the paper for the antecedents, including the pattern method, the central-edge splitting bound and the smooth separation theorem. No claim of priority is made.
