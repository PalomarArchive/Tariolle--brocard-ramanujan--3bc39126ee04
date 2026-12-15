# Brocard–Ramanujan · Erdős #398 (Palomar package)

This branch packages the Lean proof that `n! + 1` is a square exactly when `n` is 4, 5 or 7 as one Lake project for Lean v4.36.0 and Mathlib v4.36.0, laid out for submission to the [Palomar registry](https://palomar-registry.org/how-to-submit).

```lean
Erdos398.erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7}
```

The statement is the one in [`FormalConjectures/ErdosProblems/398.lean`](https://github.com/google-deepmind/formal-conjectures/blob/24fc04406e4499e8d972cea132361e7fa540a082/FormalConjectures/ErdosProblems/398.lean), unchanged and without extra hypotheses. `#print axioms Erdos398.erdos_398` reports exactly `[propext, Classical.choice, Quot.sound]`. The only `sorry` is the one Comparator expects in `Challenge.lean`; there is no `native_decide` and no custom axiom.

The research note and the original Lean 4.34.1 development live on `main`, for example at commit [`491225c`](https://github.com/Tariolle/brocard-ramanujan/tree/491225cf9fd8034e25cce18759c22d0337097cbb). The note is not part of this tree.

## Layout

| Path | Content |
| --- | --- |
| `Challenge.lean` | The statement, proved by `sorry`, for Comparator |
| `Solution.lean` | The same statement, proved from `Erdos398Pure` |
| `Erdos398Pure.lean` | The classification in three equivalent forms |
| `BrocardBound.lean`, `Conditional.lean`, `BrocardEndpoint.lean`, `LargeReduce.lean`, `PrimeBook.lean`, `LowJets.lean`, `HeightBridge.lean` | Large case: `n < 1000000` |
| `KernelSound.lean`, `KernelSmall.lean`, `BrocardKernel/` | Finite case: kernel-checked certificate and small indices |
| `OAI/` | 806 files from [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), 43 of them ported |
| `provenance/` | Upstream licence and blob hashes, port patch, certificate generator and checks |
| `comparator.json`, `formalization.yaml` | Palomar configuration and metadata |

## Argument

1. **Large case.** `BrocardBound.lean` discharges the global hypothesis in `Conditional.lean` with the OpenAI Math spectral inequality. The signed consecutive factors of `n!/4`, the local estimates in both orientations, the prime sums and the numerical cutoff in `BrocardEndpoint.lean` give `brocard_bound : ∀ {n m : ℕ}, n.factorial + 1 = m ^ 2 → n < 1000000`.
2. **Finite case.** For each `8 ≤ n < 1000000`, a certificate digit selects a prime `p ≡ 3 mod 4` and a nonzero residue `a` with `n! + 1 + a² ≡ 0 mod p`, so a square would make `−1` a square modulo `p`. `KernelSound.lean` proves this argument and the segment joins, and `KernelSmall.lean` handles the indices below 8. Lean reduces every certificate chunk with `decide +kernel`; `BrocardKernel.complete` depends on no axioms.

## Build and check

On Linux or WSL2 with [elan](https://github.com/leanprover/elan):

```sh
lake exe cache get
lake build Challenge Solution
python3 provenance/check_certificates.py
python3 provenance/check_oai_port.py
```

The build prints the axiom report of each main declaration. `check_certificates.py` regenerates the 43 certificate files and compares them with the committed sources. `check_oai_port.py` reverses the port patch and checks the 806 upstream blob hashes.

For the Comparator preflight, install [bubblewrap](https://github.com/containers/bubblewrap) and run `./verify-linux.sh`. Like the Palomar template's `scripts/verify-comparator.sh`, it runs `lake comparator` with the Lean kernel and the nanoda and con-ron kernels bundled with the toolchain.

## Pins

- Lean `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`); every dependency is pinned to a commit in `lake-manifest.json`
- OpenAI Math `d8a83e95f2784780115951f4e26343f0de305676`

## Licence and provenance

The original proof code is licensed under Apache-2.0; see [LICENSE](LICENSE). [NOTICE](NOTICE) lists the third-party material: the OpenAI Math sources under Apache-2.0, with every changed file marked and the full diff in `provenance/oai-port-v4.36.0.patch`, and the Formal Conjectures statement under Apache-2.0. Lake dependencies keep their own licences. The research note is not covered by this licence.

## AI use

Florent Tariolle selected the problem and set the goal of an exact classification, pointed the agents to OpenAI's abc proof and later flagged OpenAI's Beal preprint as a new lead. GPT-6.3 Astra agents found how to apply the spectral inequality to Brocard's equation and formalized the complete proof in Lean. OpenAI attributes the underlying spectral theorem and degree-six construction to an internal model. Claude Opus 5.5, in Claude Code, ported the project to Lean v4.36.0 and prepared this package. The port changes only proofs and imports in upstream files and adds licence and metadata files. See `formalization.yaml` for details.
