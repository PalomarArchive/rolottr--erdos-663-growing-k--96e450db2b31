module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Challenge: Disproof of the `growing_k` Variant of Erdős Problem #663

This module states the negation of `Erdos663.erdos_663.variants.growing_k` from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f38734212fbfaf2eb2fdfc0f8cee4e0d889fce30/FormalConjectures/ErdosProblems/663.lean).

For natural numbers $n, k$, let $q(n, k)$ denote the least prime not dividing
$\prod_{1 \le i \le k} (n + i)$. The fixed-$k$ problem of Erdős and Pomerance
([BEGL96], [Er97e], [erdosproblems.com/663](https://www.erdosproblems.com/663))
asks whether $q(n, k) < (1 + o(1)) \log n$ for every fixed $k \ge 2$; that
fixed-$k$ problem remains open.

The stronger `growing_k` variant asserts that $q(n, k(n)) < (1 + o(1)) \log n$
whenever $k(n) \ge 2$ eventually and $k(n) = o(\log n)$. The theorem below records
that this stronger variant is false: with
$k(n) = \max(2, \lfloor 30 \log n / \log \log n \rfloor)$, there are arbitrarily
large $n$ for which every prime not dividing $\prod_{1 \le i \le k(n)} (n + i)$
exceeds $2 \log n$.

*References:*
- T. F. Bloom, [Erdős Problem #663](https://www.erdosproblems.com/663).
- [BEGL96] S. A. Burr, P. Erdős, R. L. Graham, and W. W.-C. Li,
  *Complete sequences of sets of integer powers*, Acta Arith. **77** (1996), 133–138.
- [Er97e] P. Erdős, *Some of my favourite unsolved problems*,
  Math. Japon. **46** (1997), 527–537.
-/

@[expose] public section

namespace Erdos663

open Filter Asymptotics
open scoped BigOperators

/-- Disproof of the `growing_k` variant of Erdős Problem #663: it is false that
$q(n, k(n)) < (1 + o(1)) \log n$ holds for every function $k : \mathbb{N} \to \mathbb{N}$
satisfying $k(n) \ge 2$ eventually and $k(n) = o(\log n)$.

Matches the exact negation of `Erdos663.erdos_663.variants.growing_k` in
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/663.lean`). -/
theorem erdos_663.variants.growing_k :
    ¬ ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 2 ≤ k n) →
      (fun n ↦ (k n : ℝ)) =o[atTop] (fun n ↦ Real.log n) →
        ∃ error : ℕ → ℝ, error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
          let P : ℕ := ∏ i ∈ Finset.Icc 1 (k n), (n + i)
          ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
            (q : ℝ) < (1 + error n) * Real.log n := by
  sorry

end Erdos663
