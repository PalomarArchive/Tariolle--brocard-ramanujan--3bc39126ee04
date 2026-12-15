# Brocard–Ramanujan · Erdős #398

[**Research note (PDF)**](notes/erdos-398.pdf) · [LaTeX source](notes/erdos-398.tex) · [BibTeX bibliography](notes/erdos-398.bib)

**Private research checkpoint, 15 December 2026.** This Lean 4.34.1 development classifies the natural numbers `n` for which `n! + 1` is a square. It is not a publication or priority claim.

```lean
erdos_398 : ∀ (n : ℕ), (∃ m, n.factorial + 1 = m ^ 2) ↔ n = 4 ∨ n = 5 ∨ n = 7
erdos_398_isSquare : ∀ (n : ℕ), IsSquare (n.factorial + 1) ↔ n = 4 ∨ n = 5 ∨ n = 7
erdos_398_set : {n | IsSquare (n.factorial + 1)} = {4, 5, 7}
Erdos398.erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7}
```

All four declarations in [Erdos398Pure.lean](lean/Erdos398Pure.lean) and [Erdos398Statement.lean](lean/Erdos398Statement.lean) report exactly `[propext, Classical.choice, Quot.sound]`, with no extra theorem hypothesis, `sorryAx` or compiler-trusted finite decision. A fresh replay of all 860 modules at revision [`72a35d0`](https://github.com/Tariolle/brocard-ramanujan/commit/72a35d0473368e01b87cd0dd2b2bf1409cc1ddaf) included the wrapper with the exact `google-deepmind/formal-conjectures` signature. Its type and axioms are recorded in [the replay output](lean/axioms.txt).

## Argument and trust

1. **Large case.** [BrocardBound.lean](lean/BrocardBound.lean) discharges the global hypothesis in [Conditional.lean](lean/Conditional.lean) via the pinned OpenAI Math Lean spectral inequality. The signed consecutive factors of `n!/4`, the local estimates in both orientations, the prime sums and the [numerical cutoff](lean/BrocardEndpoint.lean) give
   `brocard_bound : ∀ {n m : ℕ}, n.factorial + 1 = m ^ 2 → n < 1000000`.
2. **Finite case.** For each `8 ≤ n < 1000000`, a certificate digit selects a prime `p ≡ 3 mod 4` and a nonzero residue `a` with `n! + 1 + a² ≡ 0 mod p`. A square would make `−1` a square modulo `p`. [KernelSound.lean](lean/KernelSound.lean) proves this argument and the correctness of segment joins. [KernelSmall.lean](lean/KernelSmall.lean) covers the remaining indices below 8 and proves the finite exclusion. Lean reduces every certificate chunk with `decide +kernel`; `BrocardKernel.complete` reports **no axioms**. The generator is not trusted to establish any mathematical assertion.
3. **Replacement.** The previous [native checkpoint](https://github.com/Tariolle/brocard-ramanujan/tree/d7b08e3d5ff536f5f39830d547b6eab9cd64aef4), including the [original finite sieve](https://github.com/Tariolle/brocard-ramanujan/blob/d7b08e3d5ff536f5f39830d547b6eab9cd64aef4/lean/original/Brocard.lean), remains in Git history. It required one `native_decide` axiom, and is not imported by the current development.

## Reproduce

Use Python 3.10+ and the pinned [OpenAI Math source](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`). Set `OAI_LEAN` to the upstream `lean` directory and `MATHLIB` to the Mathlib root. Prepare the usual Mathlib and dependency cache first, for example with `lake exe cache get` in the pinned Mathlib checkout.

```sh
python3 lean/replay.py "$OAI_LEAN" "$MATHLIB" --full --jobs=3
```

[Replay](lean/replay.py) checks the Lean version/commit and the [806 upstream Git blobs](lean/oai-blobs.txt), regenerates the certificate with LF line endings via [make_certificate.py](lean/make_certificate.py), checks [all 43 generated file hashes](lean/certificate-sha256.txt) and builds in a temporary directory. The [base](lean/BrocardKernel/Base.lean) and [join](lean/BrocardKernel/Certificate.lean) files are included for inspection; the 41 numbered data files are generated on demand. A full replay compiles 860 modules including 11 application modules (859 modules up through `Erdos398Pure`). Use `--full --skip-sieve` for the large bound alone or `--finite-only` for the finite theorem. Omitting `--full` does **not** check the final attachment.

Inspect the printed theorem statements and axioms. Note that `replay.py` does not independently verify the user-supplied Mathlib checkout/cache (check `git rev-parse HEAD` against the pinned Mathlib commit first). The verification used cached Mathlib modules, not a second independent kernel implementation. No downloaded build outputs or caches are tracked here.

## Mathematical notes and separate finite checks

1. [One interval](notes/one-interval/OneInterval.txt): the paper argument uses the preprint's two-layer inequality. It is not a proof of the underlying preprint. The Lean route uses a related formal interface. Run `python3 notes/one-interval/verify.py` for an independent rational-constant and finite-sieve check through 999,999.
2. [Spectral pullback](notes/spectral-pullback/SpectralPullback.txt): an alternative source-pinned reduction with a higher cutoff. Its [C++ checker](notes/spectral-pullback/finite.cpp) covers `0 ≤ n < 2²⁷`; reproduction commands are in §4. Both notes specify their mathematical inputs.

The finite checks are not by themselves a classification for unbounded n.
