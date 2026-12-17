# Disproof of the `growing_k` Variant of Erdős Problem #663

A self-contained Lean 4 (`v4.37.0` / Mathlib `v4.37.0`) formalization and companion mathematical note disproving the `growing_k` variant of Erdős Problem #663 (`Erdos663.erdos_663.variants.growing_k` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f38734212fbfaf2eb2fdfc0f8cee4e0d889fce30/FormalConjectures/ErdosProblems/663.lean)).

## Theorem Statement

For natural numbers $n, k$, let
$$P_k(n) = \prod_{i=1}^{k} (n + i), \qquad q(n, k) = \min\{p \text{ prime} : p \nmid P_k(n)\}.$$

The fixed-$k$ problem of Erdős and Pomerance ([erdosproblems.com/663](https://www.erdosproblems.com/663), \[BEGL96\], \[Er97e\]) asks whether $q(n, k) < (1 + o(1)) \log n$ for every fixed $k \ge 2$. **That fixed-$k$ problem remains open.**

The stronger `growing_k` variant asserts that $q(n, k(n)) < (1 + o(1)) \log n$ holds for every function $k : \mathbb{N} \to \mathbb{N}$ satisfying $k(n) \ge 2$ eventually and $k(n) = o(\log n)$. We prove that this stronger variant is **false**:

```lean
theorem erdos_663.variants.growing_k :
    ¬ ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 2 ≤ k n) →
      (fun n ↦ (k n : ℝ)) =o[atTop] (fun n ↦ Real.log n) →
        ∃ error : ℕ → ℝ, error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
          let P : ℕ := ∏ i ∈ Finset.Icc 1 (k n), (n + i)
          ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
            (q : ℝ) < (1 + error n) * Real.log n
```

## Proof Overview

Set
$$k(n) = \max\left\{2,\; \left\lfloor \frac{30 \log n}{\log \log n} \right\rfloor\right\}.$$
Then $k(n) \ge 2$ for all $n$ and $k(n) = o(\log n)$.

1. **Elementary prime estimates:** Only Chebyshev-type bounds $\theta(y) \ge y/2$ and $\pi(y) \le 4 y / \log y$ for large $y$ are used (derived directly from Mathlib's `Chebyshev.theta_ge'` and `Chebyshev.eventually_primeCounting_le`; no prime number theorem).
2. **Chinese-remainder residue packing:** For large $y$ and $m = \lfloor y / \log y \rfloor$, consider the residue set
   $$A = \{0 \le a < y\# : 1 \le a \bmod p \le m \text{ for all primes } 2m < p \le y\}.$$
   By CRT, $|A| = \prod_{p \le 2m} p \prod_{2m < p \le y} m$, yielding $\log |A| \ge 0.4 y$ for large $y$.
3. **Parity-block pigeonhole:** Partition $[0, y\#)$ into blocks of length $L = \lfloor e^{y/10} \rfloor$ and keep the parity class holding at least $|A|/2$ elements. Since $4L \le |A|$, a pigeonhole argument yields $b_1 < b_2$ in $A$ with $L < b_2 - b_1$ and $(b_2 - b_1)|A| \le 4 L \cdot y\#$.
4. **Shift and divisibility transfer:** Put $n = b_2 - b_1 - m$. Then $y/11 \le \log n \le y/4$, which implies $2m - 1 \le k(n)$, while every prime $p \le y$ divides $\prod_{i=1}^{2m-1}(n + i)$ (using $i = p - (n \bmod p)$ for $p \le 2m$ and $i = (m + b_1 \bmod p) - (b_2 \bmod p)$ for $2m < p \le y$). Hence every prime missing $\prod_{i=1}^{k(n)}(n + i)$ exceeds $y > 2 \log n$ (and in fact $y > 4 \log n$; the companion note also refines the constant to $5 \log n$ and proves $\limsup q(n, k(n)) / \log n = +\infty$ and $\liminf q(n, k(n)) / \log n = 0$ in prose).

## Repository Structure

| Path | Purpose |
|---|---|
| `Challenge.lean` | Standalone Palomar Challenge module (Mathlib-only imports, exact negated `FormalConjectures` statement) |
| `Solution.lean` | Palomar Solution module re-exporting the proved theorem |
| `comparator.json` | Comparator configuration (`Challenge` vs `Solution`, standard axioms only) |
| `formalization.yaml` | `formalization.yaml` v0.4 metadata and provenance |
| `Erdos663.lean` | Root library module |
| `Erdos663/Definitions.lean` | Pure-Mathlib statements matching `FormalConjectures/ErdosProblems/663.lean` |
| `Erdos663/Lemmas.lean` | Chebyshev corollaries, CRT count, parity-block pigeonhole, divisibility transfer, `kfun`, `witness` |
| `Erdos663/MainTheorem.lean` | Main disproof theorems `erdos_663_growing_k_false` and `erdos_663.variants.growing_k` |
| `Audit.lean` | `#print axioms` audit script |
| `scripts/verify_663_witness.py` | Independent Python standard-library verifier for small CRT examples, constants, and numerical bounds |
| `paper/erdos663_growing_k.tex`, `paper/erdos663_growing_k.pdf` | Companion mathematical note and bibliography (`paper/references.bib`) |
| `verify.sh` | End-to-end verification script |

## Verification

Requires [elan / Lean 4](https://leanprover-community.github.io/get_started.html) (`v4.37.0`) and Python $\ge 3.9$.

```sh
lake exe cache get
./verify.sh
```

`./verify.sh` performs all of the following checks and exits `0` iff every check passes:
1. Scans every `.lean` file to verify Lean 4 `module` headers, the 10,000-line per-file cap, and zero `sorry` / `admit` / `native_decide` / `unsafe` / `axiom` in all proof modules (`Erdos663/`, `Solution.lean`, `Audit.lean`), with `Challenge.lean` containing only its single deliberate Comparator theorem stub.
2. Runs `lake build Erdos663 Solution` (requiring zero errors and zero warnings) and `lake build Challenge`.
3. Runs a kernel-level `Challenge` vs `Solution` declaration check verifying exact type and universe-parameter equality for `Erdos663.erdos_663.variants.growing_k` and verifying that `Solution` depends only on `propext`, `Classical.choice`, and `Quot.sound`.
4. Runs `lake env lean Audit.lean` and validates the `#print axioms` output.
5. Runs the independent Python witness verifier `scripts/verify_663_witness.py`.
6. Confirms that `paper/erdos663_growing_k.tex` and `paper/erdos663_growing_k.pdf` are present.

## Provenance & AI Assistance

Authored and maintained by Nicolas Fernando Martini. Gemini 4 Neon, Codex GPT-6.3 Astra, and Claude Opus 5.5 assisted with the mathematical construction, independent reviews, computational checks, Lean 4 formalization, and manuscript preparation. All formal claims are machine-checked by the Lean 4 kernel with standard axioms only.

## License

Copyright 2026 Nicolas Fernando Martini. Licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`).
