module

public import Mathlib

/-!
# Formal Specification of Erdős Problem #663

Pure-Mathlib (`v4.37.0`) specification matching `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/663.lean`) verbatim without external `FormalConjecturesUtil`
dependencies, zero `sorry`, and zero `native_decide`.

*References:*
- [erdosproblems.com/663](https://www.erdosproblems.com/663)
- [BEGL96] Burr, S. A., Erdős, P., Graham, R. L., and Li, W. W.-C.,
  *Complete sequences of sets of integer powers*. Acta Arith. (1996), 133–138.
- [Er97e] Erdős, Paul, *Some of my favourite unsolved problems*.
  Math. Japon. (1997), 527–537.
-/

@[expose] public section

namespace Erdos663

open Filter Asymptotics
open scoped BigOperators

/-- Let $k \geq 2$, and let $q(n,k)$ denote the least prime which does not divide
$\prod_{1 \leq i \leq k}(n+i)$. Is it true that, if $k$ is fixed and $n$ is sufficiently
large, then $q(n,k) < (1+o(1))\log n$?
(Matches `Erdos663.erdos_663` from `FormalConjectures/ErdosProblems/663.lean` verbatim.) -/
def erdos_663_stmt : Prop :=
  ∀ k ≥ 2, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
      let P : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)
      ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
        (q : ℝ) < (1 + error n) * Real.log n

/-- The stronger conjecture is that $q(n,k(n)) < (1+o(1))\log n$ whenever
$k(n) = o(\log n)$ and $k(n) \geq 2$ for all sufficiently large $n$.
(Matches `Erdos663.erdos_663.variants.growing_k` from `FormalConjectures/ErdosProblems/663.lean`
verbatim.) -/
def erdos_663_growing_k_stmt : Prop :=
  ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 2 ≤ k n) →
    (fun n ↦ (k n : ℝ)) =o[atTop] (fun n ↦ Real.log n) →
      ∃ error : ℕ → ℝ, error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
        let P : ℕ := ∏ i ∈ Finset.Icc 1 (k n), (n + i)
        ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
          (q : ℝ) < (1 + error n) * Real.log n

/-- The varying parameter question includes every constant choice of $k \geq 2$.
(Matches `Erdos663.erdos_663_of_growing_k` from `FormalConjectures/ErdosProblems/663.lean`.) -/
theorem erdos_663_of_growing_k (h : erdos_663_growing_k_stmt) : erdos_663_stmt := by
  intro k hk
  exact h (fun _ ↦ k) (Eventually.of_forall fun _ ↦ hk)
    Real.isLittleO_const_log_atTop.natCast_atTop

end Erdos663
