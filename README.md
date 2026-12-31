# Near balance and exact separation fairness for grid two-forests

[Zenodo archive](https://doi.org/10.5281/zenodo.25842001)

**Yuanhongde Wang · Research preprint · December 2026 · v1.0.0**

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof scope](STATUS.md) · [Lean replay](lean/axioms.log) · [Exact checks](verification/verify.log)

Take a uniform spanning forest with two trees on a rectangular grid of 2m vertices. Write p(s) for the probability that the smaller tree has size s. This is the tree-weighted partition law, **not** a uniform spanning tree with a random edge removed.

**Central masses.** The ratio p(m)/p(m−j) tends to 1/2 for every fixed positive j as the shorter side k grows, with no restriction on aspect ratio. The error is O(j √(log k / k)) for j = o(√(k / log k)). For each fixed j the two probabilities are comparable over all rectangles with m > j. This proves [Conjecture 1, §6, p. 42](https://arxiv.org/pdf/2509.15137v2#page=42) of Chen, Munagala and Sankar. At equality there are two color orders contributing to the same signed volume; at a prescribed positive signed offset there is just one.

**Exact separation fairness.** Under exact balance, every adjacent pair has a probability bounded below by a positive absolute constant of being in the same tree, for sufficiently large dimensions. The proof compares local observations under equality and under any fixed positive exponential penalty for imbalance, then applies the [smooth separation theorem](https://arxiv.org/pdf/2509.15137v2#page=4). The full distributions do not converge to each other. This is a two-district result.

## Argument and sources

- [Chen, Munagala and Sankar, SODA 2026](https://doi.org/10.1137/1.9781611978971.84): the model, conjecture, exact-balance question and fixed-penalty fairness result. We use [the corrected smaller-size index in v2](https://arxiv.org/abs/2509.15137v2).
- [Cannon, Pegden and Tucker-Foltz, Lemma 12](https://arxiv.org/pdf/2310.15152v3#page=11): a fixed central edge splits a uniform tree with polynomial probability. A coupling in a central rectangle gives a bound independent of strip length.
- We locate the random interface and use local tree repairs to produce many switchable leaves. Switches at one checkerboard color admit independent sign choices on each orbit. A reversible normalization compares layers even with marked vertices frozen. The paper discusses the related [pattern method for lattice clusters](https://doi.org/10.1007/BF01608793).

## Replay

Run from the repository root with Lean 4.36.0 and Python 3.11 or later. The [mathlib revision](lean/lakefile.toml) is pinned. The scripts compile local modules in a temporary directory.

```sh
(cd lean && lake update && lake env ./verify.sh)
(cd verification && ./replay.sh)
shasum -a 256 -c SHA256SUMS
```

With compiled mathlib and dependencies on `LEAN_PATH`, use `lean/verify.sh` directly. Python checks use the standard library only. The formal verification is **scoped**: see [STATUS.md](STATUS.md) for the precise hypotheses and paper-only steps.

AI assistance included the arguments, formal proofs, programming, drafting and editing. This is an independent preprint, not a peer-reviewed publication. No priority claim is made. See [LICENSE](LICENSE) for terms.
