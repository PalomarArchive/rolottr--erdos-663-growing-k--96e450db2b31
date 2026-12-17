module

public import Erdos663.Definitions
import Erdos663.Lemmas

/-!
# Main Theorem — Erdős Problem #663, `growing_k` variant (disproof)

`Erdos663.erdos_663_growing_k_stmt` (stated in `Erdos663/Definitions.lean`, verbatim from
`FormalConjectures/ErdosProblems/663.lean`, `erdos_663.variants.growing_k`) is **false**.

Witness: `k(n) = max 2 ⌊30 log n / log log n⌋ = o(log n)`. For arbitrarily large `n`, every prime
not dividing `∏_{i ≤ k(n)} (n + i)` exceeds `2 log n`. The construction uses a Chinese-remainder
residue set modulo `y#` (`m = ⌊y / log y⌋`), a parity-block pigeonhole at scale `L = ⌊e^{y/10}⌋`,
and only Chebyshev-type prime bounds. The fixed-`k` question `erdos_663_stmt` is untouched.
-/

@[expose] public section

namespace Erdos663

open Filter Asymptotics Finset Erdos663Prep
open scoped BigOperators

/-- **The `growing_k` variant of Erdős Problem 663 is false.** With
`k(n) = max 2 ⌊30 log n / log log n⌋ = o(log n)`, there are arbitrarily large `n` for which every
prime not dividing `∏_{i ≤ k(n)} (n + i)` exceeds `2 log n`. Only Chebyshev-type bounds are used. -/
theorem erdos_663_growing_k_false : ¬ erdos_663_growing_k_stmt := by
  intro h
  obtain ⟨err, herr, hev⟩ :=
    h (kfun 30) (Eventually.of_forall (two_le_kfun 30)) (kfun_isLittleO 30)
  have herr1 : ∀ᶠ n in atTop, err n ≤ 1 := by
    filter_upwards [herr.bound one_pos] with n hn
    have : |err n| ≤ 1 := by simpa using hn
    exact (le_abs_self _).trans this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and herr1)
  obtain ⟨n, hnN, hlog0, hbig⟩ := witness N
  obtain ⟨⟨q, hq, hnd, -, hqlt⟩, herrn⟩ := hN n hnN
  have h1 := hbig q hq hnd
  have h2 : (1 + err n) * Real.log n ≤ 2 * Real.log n := by nlinarith
  linarith

/-- Disproof of the `growing_k` variant of Erdős Problem #663 in the exact upstream
`FormalConjectures/ErdosProblems/663.lean` signature (negated), matching `Challenge.lean`. -/
theorem erdos_663.variants.growing_k :
    ¬ ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 2 ≤ k n) →
      (fun n ↦ (k n : ℝ)) =o[atTop] (fun n ↦ Real.log n) →
        ∃ error : ℕ → ℝ, error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
          let P : ℕ := ∏ i ∈ Finset.Icc 1 (k n), (n + i)
          ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
            (q : ℝ) < (1 + error n) * Real.log n :=
  erdos_663_growing_k_false

end Erdos663
