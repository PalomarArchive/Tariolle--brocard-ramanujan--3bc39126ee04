# Brocard–Ramanujan · Erdős #398

**Private research checkpoint, 15 December 2026. Work in progress.** The target is to show that for every natural number `n`, the equation `n! + 1 = m²` has a natural-number solution exactly when `n ∈ {4, 5, 7}`. This snapshot does not claim that the full Lean dependency graph and final theorem have been checked.

## What has been checked

- [Conditional.lean](lean/Conditional.lean) reduces the large case to the explicitly stated `Global Shape.Local` inequality. The numerical endpoint and conditional bridge compiled on Lean 4.34.1. Their [axiom reports](lean/axioms.txt) have no dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. A theorem with an explicit premise does **not** establish that premise.
- [BrocardSmall.lean](lean/BrocardSmall.lean) handles `0 ≤ n < 1,000,000`. The sieve soundness argument is checked normally. The survivor list alone uses `native_decide`, so the finite result trusts the Lean compiler and inherits `survivors_eq._native.native_decide.ax_1_1`. The [original Lean 4.19.0 source](lean/original/Brocard.lean) is retained unchanged. [FiniteLink.lean](lean/FiniteLink.lean) relates its factorial to Mathlib's.
- [BrocardBound.lean](lean/BrocardBound.lean) and [Erdos398.lean](lean/Erdos398.lean) are the intended full integration. Treat them as unverified in this snapshot. No compiled dependencies or caches are included.

## Reproduce

Use the pinned [OpenAI Math source](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`). The [blob list](lean/oai-blobs.txt) pins the 806 upstream Lean files in the full graph. The replay script checks the required blobs and writes only to a temporary directory. Give it a Mathlib checkout with its normal package and build caches prepared, e.g. via `lake exe cache get`.

```sh
# Set OAI_LEAN to openai/math's lean directory and MATHLIB to the Mathlib root.
python3 lean/replay.py "$OAI_LEAN" "$MATHLIB"
python3 lean/replay.py "$OAI_LEAN" "$MATHLIB" --full
```

In this snapshot the default command targets the conditional bridge; `--full` also requests the global input and large bound, **not** the final finite link. Inspect each theorem's hypotheses and printed axioms.

## Mathematical notes and separate finite checks

1. [One interval](notes/one-interval/OneInterval.txt): the paper argument uses the preprint's two-layer inequality. It is not a proof of the underlying preprint. The Lean route uses a related formal interface. Run `python3 notes/one-interval/verify.py` for an independent rational-constant and finite-sieve check through 999,999.
2. [Spectral pullback](notes/spectral-pullback/SpectralPullback.txt): an alternative source-pinned reduction with a higher cutoff. Its [C++ checker](notes/spectral-pullback/finite.cpp) covers `0 ≤ n < 2²⁷`; reproduction commands are in §4. Both notes specify their mathematical inputs.

The finite checks are not by themselves a classification for unbounded n. No publication or priority claim is made.
