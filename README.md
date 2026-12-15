# Brocard–Ramanujan · Erdős #398

**Private research checkpoint, 15 December 2026.** The following statements compiled in Lean 4.34.1, with the trust boundary described below. This is not a publication or priority claim.

```lean
erdos_398 : ∀ (n : ℕ), (∃ m, n.factorial + 1 = m ^ 2) ↔ n = 4 ∨ n = 5 ∨ n = 7
erdos_398_isSquare : ∀ (n : ℕ), IsSquare (n.factorial + 1) ↔ n = 4 ∨ n = 5 ∨ n = 7
```

## Verification and trust

- **Large case.** [BrocardBound.lean](lean/BrocardBound.lean) supplies the global inequality used in [Conditional.lean](lean/Conditional.lean). It proves `brocard_bound : ∀ {n m : ℕ}, n.factorial + 1 = m ^ 2 → n < 1000000`. The spectral input, global bridge and this bound report only `propext`, `Classical.choice` and `Quot.sound`.
- **Finite case.** [BrocardSmall.lean](lean/BrocardSmall.lean) covers every `0 ≤ n < 1,000,000`. The sieve soundness argument uses ordinary proofs. **The survivor equality uses `native_decide`**, trusting the Lean compiler for a single computation. The [original Lean 4.19.0 source](lean/original/Brocard.lean) is retained unchanged. [FiniteLink.lean](lean/FiniteLink.lean) identifies the custom factorial with Mathlib's.
- **Composition.** [Erdos398.lean](lean/Erdos398.lean) combines the two without a remaining explicit spectral hypothesis. Both final [axiom reports](lean/axioms.txt) include the additional `Brocard.survivors_eq._native.native_decide.ax_1_1`, for the finite computation. This is **not** a kernel-only verification with just the three standard axioms. The independent Python and C++ runs below do not remove that dependency.

## Reproduce

Use Python 3.10+ and the pinned [OpenAI Math source](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`). The [blob list](lean/oai-blobs.txt) pins the 806 upstream Lean source files compiled in this graph. The [replay script](lean/replay.py) checks the required blobs and writes only to a temporary directory. Give it a Mathlib checkout with its normal package and build caches prepared, e.g. via `lake exe cache get`.

```sh
# Set OAI_LEAN to openai/math's lean directory and MATHLIB to the Mathlib root.
python3 lean/replay.py "$OAI_LEAN" "$MATHLIB" --full
```

Use `--full --skip-sieve` to rebuild only the large bound, without the native input. Without `--full`, the script checks the smaller conditional interface and, by default, the finite link. [FiniteScope.lean](lean/FiniteScope.lean) prints the exact additional axiom. Inspect the printed theorem statements and axioms. The build used cached Mathlib modules, not an independent kernel implementation. No downloaded build outputs or caches are tracked here.

## Mathematical notes and separate finite checks

1. [One interval](notes/one-interval/OneInterval.txt): the paper argument uses the preprint's two-layer inequality. It is not a proof of the underlying preprint. The Lean route uses a related formal interface. Run `python3 notes/one-interval/verify.py` for an independent rational-constant and finite-sieve check through 999,999.
2. [Spectral pullback](notes/spectral-pullback/SpectralPullback.txt): an alternative source-pinned reduction with a higher cutoff. Its [C++ checker](notes/spectral-pullback/finite.cpp) covers `0 ≤ n < 2²⁷`; reproduction commands are in §4. Both notes specify their mathematical inputs.

The finite checks are not by themselves a classification for unbounded n.
