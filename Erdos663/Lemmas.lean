module

public import Mathlib

/-!
# Erdős Problem #663 — supporting lemmas for the `growing_k` disproof

Pure-kernel lemmas (Mathlib `v4.37.0`; axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. Chebyshev corollaries in eventual form (`θ y ≥ y / 2`, `π ⌊y⌋₊ ≤ 4 y / log y`), derived from
   Mathlib's `Chebyshev.theta_ge'` and `Chebyshev.eventually_primeCounting_le`; no prime number
   theorem.
2. Chinese-remainder residue counting (`card_filter_mod_mem`, `residueSet_card`).
3. Parity-block pigeonhole (`exists_pair_in_window`, `exists_spaced_pair`).
4. Divisibility of products of consecutive integers (`dvd_prod_Icc_of_le`,
   `dvd_prod_Icc_of_residues`, `all_primes_dvd_window`).
5. The window function `kfun C n = max 2 ⌊C log n / log log n⌋₊` with `kfun C =o[atTop] log`.
6. The real-variable side conditions and the assembled `witness`.
-/

@[expose] public section

namespace Erdos663Prep

open Filter Asymptotics Finset Real Chebyshev

/-! ## 1. Chebyshev corollaries -/

/-- `2 √x log x + log (x + 2) + log 2 = o(x)`. -/
theorem chebyshev_error_isLittleO :
    (fun x : ℝ ↦ 2 * √x * Real.log x + Real.log (x + 2) + Real.log 2) =o[atTop] id := by
  -- `√x log x = o(x)`
  have hlog : Real.log =o[atTop] Real.sqrt := by
    have := isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)
    refine this.congr_right fun x ↦ ?_
    rw [Real.sqrt_eq_rpow]
  have h1 : (fun x : ℝ ↦ √x * Real.log x) =o[atTop] (fun x ↦ √x * √x) :=
    (isBigO_refl Real.sqrt atTop).mul_isLittleO hlog
  have h1' : (fun x : ℝ ↦ √x * Real.log x) =o[atTop] id := by
    refine h1.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp [Real.mul_self_sqrt hx]
  have h2 : (fun x : ℝ ↦ 2 * √x * Real.log x) =o[atTop] id := by
    have := h1'.const_mul_left 2
    refine this.congr_left fun x ↦ ?_
    ring
  -- `log (x + 2) = o(x)`
  have h3 : (fun x : ℝ ↦ Real.log (x + 2)) =o[atTop] id := by
    have hc : Tendsto (fun x : ℝ ↦ x + 2) atTop atTop := tendsto_atTop_add_const_right _ 2 tendsto_id
    have hA : (fun x : ℝ ↦ Real.log (x + 2)) =o[atTop] (fun x : ℝ ↦ x + 2) :=
      Real.isLittleO_log_id_atTop.comp_tendsto hc
    have hB : (fun x : ℝ ↦ x + 2) =O[atTop] (id : ℝ → ℝ) :=
      (isBigO_refl (id : ℝ → ℝ) atTop).add (isLittleO_const_id_atTop (2 : ℝ)).isBigO
    exact hA.trans_isBigO hB
  exact (h2.add h3).add (isLittleO_const_id_atTop _)

/-- Elementary Chebyshev lower bound in eventual form: `y / 2 ≤ θ y` for all large `y`.
Derived from Mathlib's `Chebyshev.theta_ge'` (no prime number theorem). -/
theorem theta_ge_half_eventually : ∀ᶠ y : ℝ in atTop, y / 2 ≤ θ y := by
  have hε : (0 : ℝ) < Real.log 2 - 1 / 2 := by linarith [Real.log_two_gt_d9]
  filter_upwards [chebyshev_error_isLittleO.bound hε, eventually_ge_atTop (1 : ℝ)] with y hy h1
  have hθ := theta_ge' h1
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hsq : 0 ≤ 2 * √y * Real.log y := by
    have : 0 ≤ Real.log y := Real.log_nonneg h1
    positivity
  have hl2 : 0 ≤ Real.log (y + 2) := Real.log_nonneg (by linarith)
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg hy0] at hy
  nlinarith

/-- Elementary Chebyshev upper bound in eventual form: `π ⌊y⌋₊ ≤ 4 y / log y` for all large `y`.
Derived from Mathlib's `Chebyshev.eventually_primeCounting_le` (no prime number theorem). -/
theorem primeCounting_le_four_eventually :
    ∀ᶠ y : ℝ in atTop, (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 4 * y / Real.log y := by
  have hlog4 : Real.log 4 < 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  have := eventually_primeCounting_le (ε := 4 - Real.log 4) (by linarith)
  filter_upwards [this] with y hy
  simpa using hy

/-! ## 2. Chinese remainder counting -/

/-- For a finite set `P` of primes and residue sets `S p ⊆ range p`, the number of
`a < ∏ p ∈ P, p` with `a % p ∈ S p` for every `p ∈ P` is `∏ p ∈ P, #(S p)`. -/
theorem card_filter_mod_mem (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (S : ℕ → Finset ℕ)
    (hS : ∀ p ∈ P, S p ⊆ range p) :
    ((range (∏ p ∈ P, p)).filter (fun a ↦ ∀ p ∈ P, a % p ∈ S p)).card =
      ∏ p ∈ P, (S p).card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hq ih =>
    have hqp : q.Prime := hP q (mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp ↦ hP p (mem_insert_of_mem hp)
    have hS' : ∀ p ∈ P, S p ⊆ range p := fun p hp ↦ hS p (mem_insert_of_mem hp)
    have hSq : S q ⊆ range q := hS q (mem_insert_self q P)
    set M := ∏ p ∈ P, p with hMdef
    have hMpos : 0 < M := prod_pos fun p hp ↦ (hP' p hp).pos
    have hcop : Nat.Coprime q M := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact (Nat.coprime_primes hqp (hP' p hp)).mpr (fun h ↦ hq (h ▸ hp))
    rw [prod_insert hq, prod_insert hq, ← ih hP' hS', ← card_product]
    refine card_bij (fun a _ ↦ (a % q, a % M)) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_range, mem_insert, forall_eq_or_imp] at ha
      simp only [mem_product, mem_filter, mem_range]
      refine ⟨ha.2.1, Nat.mod_lt _ hMpos, fun p hp ↦ ?_⟩
      rw [Nat.mod_mod_of_dvd a (dvd_prod_of_mem _ hp)]
      exact ha.2.2 p hp
    · intro a ha b hb hab
      simp only [mem_filter, mem_range] at ha hb
      simp only [Prod.mk.injEq] at hab
      have h1 : a ≡ b [MOD q * M] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hab.1, hab.2⟩
      exact h1.eq_of_lt_of_lt ha.1 hb.1
    · rintro ⟨r, c⟩ hrc
      simp only [mem_product, mem_filter, mem_range] at hrc
      obtain ⟨hr, hc, hcP⟩ := hrc
      have hrq : r < q := mem_range.mp (hSq hr)
      set a : ℕ := (Nat.chineseRemainder hcop r c : ℕ) with ha_def
      have hspec := (Nat.chineseRemainder hcop r c).2
      have haq : a % q = r := by
        have := hspec.1
        unfold Nat.ModEq at this
        rw [this, Nat.mod_eq_of_lt hrq]
      have haM : a % M = c := by
        have := hspec.2
        unfold Nat.ModEq at this
        rw [this, Nat.mod_eq_of_lt hc]
      refine ⟨a, ?_, ?_⟩
      · simp only [mem_filter, mem_range, mem_insert, forall_eq_or_imp]
        refine ⟨Nat.chineseRemainder_lt_mul hcop r c hqp.ne_zero hMpos.ne', ?_, fun p hp ↦ ?_⟩
        · rw [haq]; exact hr
        · rw [← Nat.mod_mod_of_dvd a (show p ∣ M from dvd_prod_of_mem _ hp), haM]
          exact hcP p hp
      · simp [haq, haM]

/-- Specialisation used in the `growing_k` construction: residues are unrestricted modulo
primes `p ≤ 2m` and restricted to `[1, m]` modulo primes `2m < p ≤ y`. -/
theorem card_residue_set (y m : ℕ) :
    ((range (primorial y)).filter (fun a ↦ ∀ p ∈ (range (y + 1)).filter Nat.Prime,
        a % p ∈ (if p ≤ 2 * m then range p else Icc 1 m))).card =
      ∏ p ∈ (range (y + 1)).filter Nat.Prime, (if p ≤ 2 * m then p else m) := by
  have h := card_filter_mod_mem ((range (y + 1)).filter Nat.Prime)
    (fun p hp ↦ (mem_filter.mp hp).2)
    (fun p ↦ if p ≤ 2 * m then range p else Icc 1 m)
    (by
      intro p _
      split_ifs with h
      · exact Subset.refl _
      · intro x hx
        simp only [mem_Icc] at hx
        simp only [mem_range]
        omega)
  rw [show primorial y = ∏ p ∈ (range (y + 1)).filter Nat.Prime, p from rfl, h]
  refine prod_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-! ## 3. Parity-block pigeonhole -/

/-- Two numbers whose `L`-block indices are distinct but have the same parity are more than
`L` apart. -/
theorem lt_sub_of_block_parity {L x y : ℕ} (hL : 0 < L) (hxy : x < y)
    (hne : x / L ≠ y / L) (hpar : (x / L) % 2 = (y / L) % 2) : L < y - x := by
  have hle : x / L ≤ y / L := Nat.div_le_div_right hxy.le
  have h2 : x / L + 2 ≤ y / L := by omega
  have hmul : L * (x / L + 2) ≤ L * (y / L) := Nat.mul_le_mul_left L h2
  have hx := Nat.div_add_mod x L
  have hy := Nat.div_add_mod y L
  have hxm := Nat.mod_lt x hL
  rw [mul_add] at hmul
  omega

/-- Core window pigeonhole. If every element of `T ⊆ [0, M)` lies in an `L`-block of a fixed
parity `e`, and `L * ⌈M / W⌉ < #T`, then two elements of `T` are more than `L` apart but less
than `W` apart. -/
theorem exists_pair_in_window (T : Finset ℕ) (L W M e : ℕ) (hL : 0 < L) (hW : 0 < W)
    (hT : ∀ x ∈ T, x < M) (hpar : ∀ x ∈ T, (x / L) % 2 = e)
    (hcard : L * ((M + W - 1) / W) < T.card) :
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ L < y - x ∧ y - x < W := by
  classical
  by_contra hcon
  push Not at hcon
  -- Each window `x / W = b` meets `T` inside a single `L`-block.
  have hfib : ∀ b ∈ T.image (· / W), (T.filter (fun x ↦ x / W = b)).card ≤ L := by
    intro b _
    set F := T.filter (fun x ↦ x / W = b) with hF
    rcases F.eq_empty_or_nonempty with hFe | ⟨x0, hx0⟩
    · simp [hFe]
    have hsame : ∀ x ∈ F, x / L = x0 / L := by
      intro x hx
      simp only [hF, mem_filter] at hx hx0
      by_contra hne
      have hwin : ∀ u v : ℕ, u / W = b → v / W = b → u < v → v - u < W := by
        intro u v hu hv _
        have := Nat.div_add_mod u W
        have := Nat.div_add_mod v W
        have := Nat.mod_lt u hW
        have := Nat.mod_lt v hW
        rw [hu] at *
        rw [hv] at *
        omega
      rcases lt_trichotomy x x0 with h | h | h
      · have hgap := lt_sub_of_block_parity hL h hne (by rw [hpar x hx.1, hpar x0 hx0.1])
        have := hcon x hx.1 x0 hx0.1 h hgap
        have := hwin x x0 hx.2 hx0.2 h
        omega
      · exact hne (h ▸ rfl)
      · have hgap := lt_sub_of_block_parity hL h (Ne.symm hne)
          (by rw [hpar x hx.1, hpar x0 hx0.1])
        have := hcon x0 hx0.1 x hx.1 h hgap
        have := hwin x0 x hx0.2 hx.2 h
        omega
    have hsub : F ⊆ Ico (L * (x0 / L)) (L * (x0 / L) + L) := by
      intro x hx
      have h1 := hsame x hx
      have := Nat.div_add_mod x L
      have := Nat.mod_lt x hL
      rw [h1] at *
      simp only [mem_Ico]
      omega
    calc F.card ≤ (Ico (L * (x0 / L)) (L * (x0 / L) + L)).card := card_le_card hsub
      _ = L := by simp
  have himg : (T.image (· / W)).card ≤ (M + W - 1) / W := by
    have hsub : T.image (· / W) ⊆ range ((M + W - 1) / W) := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      have hxM := hT x hx
      simp only [mem_range]
      have h1 : x / W ≤ (M - 1) / W := Nat.div_le_div_right (by omega)
      have h2 : (M + W - 1) / W = (M - 1) / W + 1 := by
        rw [show M + W - 1 = (M - 1) + W by omega, Nat.add_div_right _ hW]
      omega
    simpa using card_le_card hsub
  have := card_le_mul_card_image T L hfib
  have := Nat.mul_le_mul_left L himg
  omega

/-- Spaced pair from a large set. If `S ⊆ [0, M)`, `L ≥ 1` and `4 L ≤ #S`, then two elements
`x < y` of `S` satisfy `L < y - x` and `(y - x) * #S ≤ 4 L M`. -/
theorem exists_spaced_pair (S : Finset ℕ) (L M : ℕ) (hL : 0 < L) (hS : ∀ x ∈ S, x < M)
    (hcard : 4 * L ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ L < y - x ∧ (y - x) * S.card ≤ 4 * L * M := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, S.card = s := ⟨_, rfl⟩
  rw [hs] at hcard ⊢
  have hspos : 0 < s := by omega
  obtain ⟨W, hWdef⟩ : ∃ W, W = 4 * L * M / s + 1 := ⟨_, rfl⟩
  have hWpos : 0 < W := by rw [hWdef]; exact Nat.succ_pos _
  have hsW : 4 * L * M < W * s := by
    refine (Nat.div_lt_iff_lt_mul hspos).mp ?_
    rw [hWdef]; exact Nat.lt_succ_self _
  obtain ⟨c, hc⟩ : ∃ c, c = (M + W - 1) / W := ⟨_, rfl⟩
  have hcW : c * W ≤ M + W - 1 := by rw [hc]; exact Nat.div_mul_le_self _ _
  have hMpos : 0 < M := by
    obtain ⟨x, hx⟩ := card_pos.mp (hs ▸ hspos : 0 < S.card)
    exact lt_of_le_of_lt (Nat.zero_le x) (hS x hx)
  -- key bound `2 L c < s`
  have hkey : 2 * L * c < s := by
    rcases Nat.eq_zero_or_pos c with h0 | hcpos
    · rw [h0]; omega
    · have h1 : (c - 1) * W + W = c * W := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hcpos]
      have h2 : (c - 1) * W ≤ M - 1 := by omega
      have h3 : 4 * L * ((c - 1) * W) ≤ 4 * L * (M - 1) := Nat.mul_le_mul_left _ h2
      have h4 : 4 * L * (M - 1) < 4 * L * M :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h5 : 4 * L * (c - 1) * W < s * W := by
        calc 4 * L * (c - 1) * W = 4 * L * ((c - 1) * W) := by ring
          _ < W * s := by omega
          _ = s * W := by ring
      have h6 : 4 * L * (c - 1) < s := Nat.lt_of_mul_lt_mul_right h5
      have h7 : 4 * L * (c - 1) + 4 * L = 4 * L * c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hcpos]
      have h8 : 2 * (2 * L * c) = 4 * L * c := by ring
      omega
  -- split by block parity
  have hsplit : (S.filter (fun x ↦ (x / L) % 2 = 0)).card +
      (S.filter (fun x ↦ ¬ (x / L) % 2 = 0)).card = s := by
    rw [card_filter_add_card_filter_not, hs]
  have hfin : ∀ (T : Finset ℕ) (e : ℕ), T ⊆ S → (∀ x ∈ T, (x / L) % 2 = e) → s ≤ 2 * T.card →
      ∃ x ∈ S, ∃ y ∈ S, x < y ∧ L < y - x ∧ (y - x) * s ≤ 4 * L * M := by
    intro T e hTS hTe hTc
    have hTcard : L * ((M + W - 1) / W) < T.card := by
      rw [← hc]
      have h9 : 2 * (L * c) = 2 * L * c := by ring
      omega
    obtain ⟨x, hx, y, hy, hxy, hL', hW'⟩ :=
      exists_pair_in_window T L W M e hL hWpos (fun x hx ↦ hS x (hTS hx)) hTe hTcard
    refine ⟨x, hTS hx, y, hTS hy, hxy, hL', ?_⟩
    have : y - x ≤ 4 * L * M / s := by omega
    exact (Nat.le_div_iff_mul_le hspos).mp this
  by_cases he : s ≤ 2 * (S.filter (fun x ↦ (x / L) % 2 = 0)).card
  · exact hfin _ 0 (filter_subset _ _) (fun x hx ↦ (mem_filter.mp hx).2) he
  · refine hfin (S.filter (fun x ↦ ¬ (x / L) % 2 = 0)) 1 (filter_subset _ _)
      (fun x hx ↦ ?_) (by omega)
    have := (mem_filter.mp hx).2
    omega

/-! ## 4. Divisibility of products of consecutive integers -/

/-- Any `k` consecutive integers `n + 1, …, n + k` contain a multiple of each `p` with
`0 < p ≤ k`. -/
theorem dvd_prod_Icc_of_le {p k : ℕ} (n : ℕ) (hp : 0 < p) (hpk : p ≤ k) :
    p ∣ ∏ i ∈ Icc 1 k, (n + i) := by
  have hmod := Nat.mod_lt n hp
  have hmem : p - n % p ∈ Icc 1 k := by
    simp only [mem_Icc]; omega
  refine dvd_trans ?_ (dvd_prod_of_mem _ hmem)
  have hdecomp := Nat.div_add_mod n p
  have : n + (p - n % p) = p * (n / p + 1) := by
    rw [mul_add, mul_one]; omega
  rw [this]
  exact dvd_mul_right _ _

/-- Residue-matched primes. If `b₁ % p` and `b₂ % p` both lie in `[1, m]` and `m ≤ b₂ - b₁`,
then `p` divides one of the `2m - 1` consecutive integers `b₂ - b₁ - m + i`, `1 ≤ i ≤ 2m - 1`. -/
theorem dvd_prod_Icc_of_residues {p m b₁ b₂ : ℕ}
    (h₁ : b₁ % p ∈ Icc 1 m) (h₂ : b₂ % p ∈ Icc 1 m) (hm : m ≤ b₂ - b₁) :
    p ∣ ∏ i ∈ Icc 1 (2 * m - 1), (b₂ - b₁ - m + i) := by
  simp only [mem_Icc] at h₁ h₂
  have hmem : m + b₁ % p - b₂ % p ∈ Icc 1 (2 * m - 1) := by
    simp only [mem_Icc]; omega
  refine dvd_trans ?_ (dvd_prod_of_mem _ hmem)
  have e₁ := Nat.div_add_mod b₁ p
  have e₂ := Nat.div_add_mod b₂ p
  have hval : b₂ - b₁ - m + (m + b₁ % p - b₂ % p) = p * (b₂ / p) - p * (b₁ / p) := by
    omega
  rw [hval]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- The product over a longer window is divisible by the product over a shorter one. -/
theorem prod_Icc_dvd_of_le (n : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    ∏ i ∈ Icc 1 k, (n + i) ∣ ∏ i ∈ Icc 1 k', (n + i) :=
  prod_dvd_prod_of_subset _ _ _ (Icc_subset_Icc le_rfl hk)

/-- If every prime `p ≤ y` divides `P`, then every prime not dividing `P` exceeds `y`. -/
theorem lt_of_not_dvd_of_forall_dvd {P y q : ℕ} (hall : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ P)
    (hq : q.Prime) (hnd : ¬ q ∣ P) : y < q := by
  by_contra h
  exact hnd (hall q hq (not_lt.mp h))

/-! ## 5. Assembly for the residue set -/

/-- The residue set of the construction: `a < y#` with `a % p ∈ [1, m]` for primes `2m < p ≤ y`
(and no condition for primes `p ≤ 2m`). Its cardinality is `card_residue_set`. -/
def residueSet (y m : ℕ) : Finset ℕ :=
  (range (primorial y)).filter (fun a ↦ ∀ p ∈ (range (y + 1)).filter Nat.Prime,
    a % p ∈ (if p ≤ 2 * m then range p else Icc 1 m))

theorem residueSet_card (y m : ℕ) :
    (residueSet y m).card =
      ∏ p ∈ (range (y + 1)).filter Nat.Prime, (if p ≤ 2 * m then p else m) :=
  card_residue_set y m

theorem lt_primorial_of_mem_residueSet {y m a : ℕ} (ha : a ∈ residueSet y m) : a < primorial y :=
  mem_range.mp (mem_filter.mp ha).1

theorem mod_mem_Icc_of_mem_residueSet {y m a p : ℕ} (ha : a ∈ residueSet y m) (hp : p.Prime)
    (hpy : p ≤ y) (hmp : 2 * m < p) : a % p ∈ Icc 1 m := by
  have h := (mem_filter.mp ha).2 p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
  simpa [show ¬ p ≤ 2 * m by omega] using h

/-- For `m ≥ 2`, every prime `p ≤ 2m` is at most `2m - 1` (since `2m ≥ 4` is even). -/
theorem prime_le_two_mul_sub_one {p m : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hpm : p ≤ 2 * m) :
    p ≤ 2 * m - 1 := by
  by_contra h
  have hpe : p = 2 * m := by omega
  have h2 : 2 ∣ p := ⟨m, hpe⟩
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
  omega

/-- Main assembly. For `b₁, b₂` in the residue set with `m ≥ 2` and `m ≤ b₂ - b₁`, every prime
`p ≤ y` divides the product of the `2m - 1` consecutive integers following `n = b₂ - b₁ - m`. -/
theorem all_primes_dvd_window {y m b₁ b₂ : ℕ} (hm : 2 ≤ m)
    (h₁ : b₁ ∈ residueSet y m) (h₂ : b₂ ∈ residueSet y m) (hd : m ≤ b₂ - b₁) :
    ∀ p : ℕ, p.Prime → p ≤ y → p ∣ ∏ i ∈ Icc 1 (2 * m - 1), (b₂ - b₁ - m + i) := by
  intro p hp hpy
  by_cases hpm : p ≤ 2 * m
  · exact dvd_prod_Icc_of_le _ hp.pos (prime_le_two_mul_sub_one hm hp hpm)
  · push Not at hpm
    exact dvd_prod_Icc_of_residues (mod_mem_Icc_of_mem_residueSet h₁ hp hpy hpm)
      (mod_mem_Icc_of_mem_residueSet h₂ hp hpy hpm) hd

/-- Consequence: the least prime not dividing the window product of length `k ≥ 2m - 1`
exceeds `y`. -/
theorem lt_of_not_dvd_window {y m b₁ b₂ k q : ℕ} (hm : 2 ≤ m)
    (h₁ : b₁ ∈ residueSet y m) (h₂ : b₂ ∈ residueSet y m) (hd : m ≤ b₂ - b₁)
    (hk : 2 * m - 1 ≤ k) (hq : q.Prime)
    (hnd : ¬ q ∣ ∏ i ∈ Icc 1 k, (b₂ - b₁ - m + i)) : y < q := by
  refine lt_of_not_dvd_of_forall_dvd (fun p hp hpy ↦ ?_) hq hnd
  exact dvd_trans (all_primes_dvd_window hm h₁ h₂ hd p hp hpy) (prod_Icc_dvd_of_le _ hk)

/-! ## 6. An admissible slowly growing window function -/

/-- Candidate window function `k(n) = max 2 ⌊C log n / log log n⌋`. -/
noncomputable def kfun (C : ℝ) (n : ℕ) : ℕ :=
  max 2 ⌊C * Real.log n / Real.log (Real.log n)⌋₊

theorem two_le_kfun (C : ℝ) (n : ℕ) : 2 ≤ kfun C n := le_max_left _ _

/-- `k(n) = o(log n)` for every constant `C`, using only `log log n → ∞`. -/
theorem kfun_isLittleO (C : ℝ) :
    (fun n : ℕ ↦ (kfun C n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log n) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  -- `|C| / log log n → 0`
  have hratio : (fun n : ℕ ↦ |C| / Real.log (Real.log n)) =o[atTop] (fun _ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_const_nhds.div_atTop hloglog)
  have hmain : (fun n : ℕ ↦ Real.log n * (|C| / Real.log (Real.log n))) =o[atTop]
      (fun n : ℕ ↦ Real.log n * 1) :=
    (isBigO_refl (fun n : ℕ ↦ Real.log n) atTop).mul_isLittleO hratio
  have hmain' : (fun n : ℕ ↦ Real.log n * (|C| / Real.log (Real.log n))) =o[atTop]
      (fun n : ℕ ↦ Real.log n) := by simpa using hmain
  have hconst : (fun _ : ℕ ↦ (2 : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log n) :=
    isLittleO_const_left.mpr (Or.inr (tendsto_abs_atTop_atTop.comp hlog))
  have hsum := hconst.add hmain'
  refine IsBigO.trans_isLittleO ?_ hsum
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hloglog.eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with n hll hl
  have hk0 : (0 : ℝ) ≤ kfun C n := Nat.cast_nonneg _
  have hfl : (⌊C * Real.log n / Real.log (Real.log n)⌋₊ : ℝ) ≤
      Real.log n * (|C| / Real.log (Real.log n)) := by
    rcases le_or_gt (C * Real.log n / Real.log (Real.log n)) 0 with h | h
    · rw [Nat.floor_eq_zero.mpr (by linarith)]
      simp only [Nat.cast_zero]; positivity
    · refine (Nat.floor_le h.le).trans ?_
      rw [mul_div_assoc', mul_comm (Real.log n) |C|]
      gcongr
      exact le_abs_self C
  have hkle : (kfun C n : ℝ) ≤ 2 + Real.log n * (|C| / Real.log (Real.log n)) := by
    unfold kfun
    rcases le_total 2 ⌊C * Real.log n / Real.log (Real.log n)⌋₊ with h | h
    · rw [max_eq_right h]; have : (0 : ℝ) ≤ 2 := by norm_num
      linarith
    · rw [max_eq_left h]; push_cast
      have : 0 ≤ Real.log n * (|C| / Real.log (Real.log n)) := by positivity
      linarith
  have hpos : 0 ≤ 2 + Real.log n * (|C| / Real.log (Real.log n)) := by positivity
  rw [Real.norm_of_nonneg hk0, Real.norm_of_nonneg hpos, one_mul]
  exact hkle

/-! ## 7. End-to-end assembly -/

/-- Integer core of the construction: a single `n` with a large lower bound, an upper bound
through the residue-set cardinality, and the covering property for every window `k ≥ 2m - 1`. -/
theorem core_window {y m L : ℕ} (hm : 2 ≤ m) (hmL : m ≤ L) (hL : 0 < L)
    (hcard : 4 * L ≤ (residueSet y m).card) :
    ∃ n : ℕ, L - m < n ∧ n * (residueSet y m).card ≤ 4 * L * primorial y ∧
      ∀ k, 2 * m - 1 ≤ k → ∀ q, q.Prime → ¬ q ∣ ∏ i ∈ Icc 1 k, (n + i) → y < q := by
  obtain ⟨b₁, hb₁, b₂, hb₂, _, hgap, hbound⟩ :=
    exists_spaced_pair (residueSet y m) L (primorial y) hL
      (fun x hx ↦ lt_primorial_of_mem_residueSet hx) hcard
  refine ⟨b₂ - b₁ - m, by omega, ?_, ?_⟩
  · calc (b₂ - b₁ - m) * (residueSet y m).card ≤ (b₂ - b₁) * (residueSet y m).card :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ 4 * L * primorial y := hbound
  · intro k hk q hq hnd
    exact lt_of_not_dvd_window hm hb₁ hb₂ (by omega) hk hq hnd

/-- Counting lower bound: `y# · m ^ π(y) ≤ #A · y ^ π(y)` whenever `m ≤ y`. -/
theorem card_residueSet_mul_pow_ge {y m : ℕ} (hmy : m ≤ y) :
    primorial y * m ^ Nat.primeCounting y ≤
      (residueSet y m).card * y ^ Nat.primeCounting y := by
  rw [residueSet_card, ← Nat.primesLE_card_eq_primeCounting]
  have hP : (range (y + 1)).filter Nat.Prime = Nat.primesLE y := rfl
  rw [hP]
  calc primorial y * m ^ (Nat.primesLE y).card = ∏ p ∈ Nat.primesLE y, (p * m) := by
        rw [prod_mul_distrib, prod_const]; rfl
    _ ≤ ∏ p ∈ Nat.primesLE y, ((if p ≤ 2 * m then p else m) * y) := by
        refine prod_le_prod fun p hp ↦ ?_
        have hpy : p ≤ y := (Nat.mem_primesLE.mp hp).1
        split_ifs
        · exact Nat.mul_le_mul_left _ hmy
        · rw [mul_comm]; exact Nat.mul_le_mul_left _ hpy
    _ = (∏ p ∈ Nat.primesLE y, (if p ≤ 2 * m then p else m)) * y ^ (Nat.primesLE y).card := by
        rw [prod_mul_distrib, prod_const]

/-- All real-variable side conditions hold for every sufficiently large `Y`. -/
theorem eventually_good (N : ℕ) : ∀ᶠ Y : ℝ in atTop,
    Y / 2 ≤ θ Y ∧ (Nat.primeCounting ⌊Y⌋₊ : ℝ) ≤ 4 * Y / Real.log Y ∧
    40 * Real.log (2 * Real.log Y) ≤ Real.log Y ∧ Real.log Y ≤ Y / 2 ∧ 1000 ≤ Y ∧
    (N : ℝ) ≤ Real.exp (Y / 10) / 2 ∧ Y + 1 ≤ Real.exp (Y / 10) / 2 ∧
    4 ≤ Real.exp (3 * Y / 10) := by
  have hu : ∀ᶠ u : ℝ in atTop, 40 * Real.log (2 * u) ≤ u := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 80 by norm_num),
      eventually_ge_atTop (80 : ℝ)] with u hu hu80
    have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    simp only [Real.norm_eq_abs, id] at hu
    rw [abs_of_nonneg hlu, abs_of_nonneg (by linarith)] at hu
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_two_lt_d9]
  have hE3 := Real.tendsto_log_atTop.eventually hu
  have hE8 : ∀ᶠ Y : ℝ in atTop, Real.log Y ≤ Y / 2 := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 2 by norm_num),
      eventually_ge_atTop (1 : ℝ)] with Y hY hY1
    have hl : 0 ≤ Real.log Y := Real.log_nonneg hY1
    simp only [Real.norm_eq_abs, id] at hY
    rw [abs_of_nonneg hl, abs_of_nonneg (by linarith)] at hY
    linarith
  have hE10 : ∀ᶠ Y : ℝ in atTop, (N : ℝ) ≤ Real.exp (Y / 10) / 2 := by
    filter_upwards [eventually_ge_atTop (20 * (N : ℝ))] with Y hY
    have := Real.add_one_le_exp (Y / 10)
    linarith
  have hE5 : ∀ᶠ Y : ℝ in atTop, Y + 1 ≤ Real.exp (Y / 10) / 2 := by
    filter_upwards [eventually_ge_atTop (1000 : ℝ)] with Y hY
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ Y / 10 by linarith)
    nlinarith
  have hE4 : ∀ᶠ Y : ℝ in atTop, 4 ≤ Real.exp (3 * Y / 10) := by
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with Y hY
    have := Real.add_one_le_exp (3 * Y / 10)
    linarith
  filter_upwards [theta_ge_half_eventually, primeCounting_le_four_eventually, hE3, hE8,
    eventually_ge_atTop (1000 : ℝ), hE10, hE5, hE4] with Y h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Facts about `m = ⌊Y / log Y⌋`. -/
theorem m_facts {Y : ℝ} (hY : 1000 ≤ Y) (hlogY : Real.log Y ≤ Y / 2) :
    1 ≤ Real.log Y ∧ 2 ≤ ⌊Y / Real.log Y⌋₊ ∧ (⌊Y / Real.log Y⌋₊ : ℝ) ≤ Y / Real.log Y ∧
    (⌊Y / Real.log Y⌋₊ : ℝ) ≤ Y ∧ Y ≤ 2 * Real.log Y * ⌊Y / Real.log Y⌋₊ := by
  have hYpos : 0 < Y := by linarith
  have hlogY1 : 1 ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hYpos]; linarith [Real.exp_one_lt_d9]
  have hlog0 : Real.log Y ≠ 0 := by positivity
  have hr0 : 0 ≤ Y / Real.log Y := by positivity
  have hm_le : (⌊Y / Real.log Y⌋₊ : ℝ) ≤ Y / Real.log Y := Nat.floor_le hr0
  have hm_gt : Y / Real.log Y < ⌊Y / Real.log Y⌋₊ + 1 := Nat.lt_floor_add_one _
  have hr2 : 2 ≤ Y / Real.log Y := by rw [le_div_iff₀ (by linarith)]; linarith
  have hm2 : 2 ≤ ⌊Y / Real.log Y⌋₊ := Nat.le_floor (by exact_mod_cast hr2)
  have hm2r : (2 : ℝ) ≤ ⌊Y / Real.log Y⌋₊ := by exact_mod_cast hm2
  refine ⟨hlogY1, hm2, hm_le, hm_le.trans (div_le_self hYpos.le hlogY1), ?_⟩
  have hr : Y / Real.log Y ≤ 2 * ⌊Y / Real.log Y⌋₊ := by linarith
  calc Y = (Y / Real.log Y) * Real.log Y := by field_simp
    _ ≤ (2 * ⌊Y / Real.log Y⌋₊) * Real.log Y := by gcongr
    _ = 2 * Real.log Y * ⌊Y / Real.log Y⌋₊ := by ring

/-- Facts about `L = ⌊exp (Y / 10)⌋`. -/
theorem L_facts (Y : ℝ) :
    (⌊Real.exp (Y / 10)⌋₊ : ℝ) ≤ Real.exp (Y / 10) ∧
      Real.exp (Y / 10) < ⌊Real.exp (Y / 10)⌋₊ + 1 :=
  ⟨Nat.floor_le (Real.exp_pos _).le, Nat.lt_floor_add_one _⟩

/-- Loss bound: `#A > 0` and `log y# - log #A ≤ y / 10`. -/
theorem loss_bound {y m : ℕ} (hm : 0 < m) (hmy : m ≤ y) (hlogY1 : 1 ≤ Real.log y)
    (hπ : (Nat.primeCounting y : ℝ) ≤ 4 * y / Real.log y)
    (hYm : (y : ℝ) ≤ 2 * Real.log y * m)
    (hll : 40 * Real.log (2 * Real.log y) ≤ Real.log y) :
    0 < (residueSet y m).card ∧
      Real.log (primorial y) - Real.log (residueSet y m).card ≤ (y : ℝ) / 10 := by
  have hcnt := card_residueSet_mul_pow_ge (y := y) (m := m) hmy
  have hprim : 0 < primorial y := primorial_pos y
  have hcpos : 0 < (residueSet y m).card := by
    rcases Nat.eq_zero_or_pos (residueSet y m).card with h0 | h0
    · exfalso
      rw [h0, zero_mul] at hcnt
      have : 0 < primorial y * m ^ Nat.primeCounting y := Nat.mul_pos hprim (pow_pos hm _)
      omega
    · exact h0
  refine ⟨hcpos, ?_⟩
  have hYpos : (0 : ℝ) < y := by exact_mod_cast (lt_of_lt_of_le hm hmy)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcposr : (0 : ℝ) < (residueSet y m).card := by exact_mod_cast hcpos
  have hprimr : (0 : ℝ) < primorial y := by exact_mod_cast hprim
  have hlogcnt : Real.log (primorial y) + Nat.primeCounting y * Real.log m ≤
      Real.log (residueSet y m).card + Nat.primeCounting y * Real.log y := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcnt
    push_cast at h
    have := Real.log_le_log (mul_pos hprimr (pow_pos hmpos _)) h
    rwa [Real.log_mul hprimr.ne' (pow_pos hmpos _).ne',
      Real.log_mul hcposr.ne' (pow_pos hYpos _).ne', Real.log_pow, Real.log_pow] at this
  have hdiff : Real.log y - Real.log m ≤ Real.log (2 * Real.log y) := by
    rw [← Real.log_div hYpos.ne' hmpos.ne']
    exact Real.log_le_log (div_pos hYpos hmpos) (by rwa [div_le_iff₀ hmpos])
  have hll0 : 0 ≤ Real.log (2 * Real.log y) := Real.log_nonneg (by linarith)
  have hs0 : (0 : ℝ) ≤ Nat.primeCounting y := Nat.cast_nonneg _
  have h1 : (Nat.primeCounting y : ℝ) * (Real.log y - Real.log m) ≤
      Nat.primeCounting y * Real.log (2 * Real.log y) := mul_le_mul_of_nonneg_left hdiff hs0
  have h2 : (Nat.primeCounting y : ℝ) * Real.log (2 * Real.log y) ≤
      (4 * y / Real.log y) * Real.log (2 * Real.log y) := mul_le_mul_of_nonneg_right hπ hll0
  have h3 : (4 * (y : ℝ) / Real.log y) * Real.log (2 * Real.log y) ≤ y / 10 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ y / 10)
    linarith
  have h4 : (Nat.primeCounting y : ℝ) * (Real.log y - Real.log m) =
      Nat.primeCounting y * Real.log y - Nat.primeCounting y * Real.log m := by ring
  linarith

/-- `4 L ≤ #A` from `log #A ≥ 0.4 Y` and `L ≤ e^{Y/10}`. -/
theorem four_L_le {Y : ℝ} {L c : ℕ} (hL : (L : ℝ) ≤ Real.exp (Y / 10))
    (h4 : 4 ≤ Real.exp (3 * Y / 10)) (hc : 0 < c) (hlogc : 4 * Y / 10 ≤ Real.log c) :
    4 * L ≤ c := by
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have : (4 * L : ℝ) ≤ c := by
    calc (4 * L : ℝ) ≤ 4 * Real.exp (Y / 10) := by linarith
      _ ≤ Real.exp (3 * Y / 10) * Real.exp (Y / 10) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (4 * Y / 10) := by rw [← Real.exp_add]; ring_nf
      _ ≤ c := (Real.le_log_iff_exp_le hcr).mp hlogc
  exact_mod_cast this

/-- Lower bound on `log n`. -/
theorem logn_lower {Y n : ℝ} (hY : 1000 ≤ Y) (h : Real.exp (Y / 10) / 2 < n) :
    Y / 11 ≤ Real.log n := by
  have h1 : Real.log (Real.exp (Y / 10) / 2) ≤ Real.log n :=
    Real.log_le_log (by positivity) h.le
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
  linarith [Real.log_two_lt_d9]

/-- Upper bound on `log n`. -/
theorem logn_upper {Y n c L M : ℝ} (hY : 1000 ≤ Y) (hn : 0 < n) (hc : 0 < c) (hL : 0 < L)
    (hM : 0 < M) (h : n * c ≤ 4 * L * M) (hLe : L ≤ Real.exp (Y / 10))
    (hloss : Real.log M - Real.log c ≤ Y / 10) : Real.log n ≤ Y / 4 := by
  have := Real.log_le_log (mul_pos hn hc) h
  rw [Real.log_mul hn.ne' hc.ne', Real.log_mul (by positivity) hM.ne',
    Real.log_mul (by norm_num) hL.ne'] at this
  have hlogL : Real.log L ≤ Y / 10 := by
    have := Real.log_le_log hL hLe
    rwa [Real.log_exp] at this
  have hlog4 : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  linarith

/-- The window `kfun 30 n` covers `2m - 1`. -/
theorem window_ok {Y : ℝ} {m n : ℕ} (hY : 1000 ≤ Y) (hlogY1 : 1 ≤ Real.log Y)
    (hm : (m : ℝ) ≤ Y / Real.log Y) (hm2 : 2 ≤ m)
    (hlo : Y / 11 ≤ Real.log n) (hhi : Real.log n ≤ Y / 4) : 2 * m - 1 ≤ kfun 30 n := by
  have hloglogpos : 0 < Real.log (Real.log n) := Real.log_pos (by linarith)
  have hloglog_le : Real.log (Real.log n) ≤ Real.log Y :=
    Real.log_le_log (by linarith) (by linarith)
  have hreal : ((2 * m - 1 : ℕ) : ℝ) ≤ 30 * Real.log n / Real.log (Real.log n) := by
    have h1 : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * Y / Real.log Y := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have : 2 * (m : ℝ) ≤ 2 * Y / Real.log Y := by rw [mul_div_assoc]; linarith
      linarith
    have h2 : 2 * Y / Real.log Y ≤ 30 * Real.log n / Real.log (Real.log n) := by
      rw [div_le_div_iff₀ (by linarith) hloglogpos]
      have e1 := mul_le_mul_of_nonneg_left hloglog_le (by linarith : (0 : ℝ) ≤ 2 * Y)
      have e2 := mul_le_mul_of_nonneg_right hlo (by linarith : (0 : ℝ) ≤ Real.log Y)
      nlinarith
    linarith
  unfold kfun
  exact le_trans (Nat.le_floor hreal) (le_max_right _ _)

/-- **Witness.** For every `N` there is `n ≥ N` such that every prime not dividing
`∏_{i ≤ kfun 30 n} (n + i)` exceeds `2 log n`. -/
theorem witness (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ 0 ≤ Real.log n ∧
    ∀ q : ℕ, q.Prime → ¬ q ∣ ∏ i ∈ Icc 1 (kfun 30 n), (n + i) → 2 * Real.log n < q := by
  obtain ⟨y, hθ, hπ, hll, hlogY, hY, hNexp, hYexp, h4exp⟩ :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_good N)).exists
  have hfl : ⌊(y : ℝ)⌋₊ = y := Nat.floor_natCast y
  rw [hfl] at hπ
  rw [theta_eq_log_primorial, hfl] at hθ
  obtain ⟨hlogY1, hm2, hm_le, hmY, hYm⟩ := m_facts hY hlogY
  obtain ⟨hL_le, hL_gt⟩ := L_facts (y : ℝ)
  have hmy : ⌊(y : ℝ) / Real.log y⌋₊ ≤ y := by exact_mod_cast hmY
  have hmL : ⌊(y : ℝ) / Real.log y⌋₊ ≤ ⌊Real.exp ((y : ℝ) / 10)⌋₊ := by
    exact_mod_cast (by linarith : ((⌊(y : ℝ) / Real.log y⌋₊ : ℕ) : ℝ) ≤ ⌊Real.exp ((y : ℝ) / 10)⌋₊)
  have hLpos : 0 < ⌊Real.exp ((y : ℝ) / 10)⌋₊ := by
    exact_mod_cast (by linarith : (0 : ℝ) < ⌊Real.exp ((y : ℝ) / 10)⌋₊)
  obtain ⟨hcpos, hloss⟩ := loss_bound (by omega) hmy hlogY1 hπ hYm hll
  have hlogc : 4 * (y : ℝ) / 10 ≤ Real.log (residueSet y ⌊(y : ℝ) / Real.log y⌋₊).card := by
    linarith
  have h4L := four_L_le hL_le h4exp hcpos hlogc
  obtain ⟨n, hnL, hnc, hcover⟩ := core_window hm2 hmL hLpos h4L
  have hn_real : (⌊Real.exp ((y : ℝ) / 10)⌋₊ : ℝ) - ⌊(y : ℝ) / Real.log y⌋₊ < n := by
    have : ((⌊Real.exp ((y : ℝ) / 10)⌋₊ - ⌊(y : ℝ) / Real.log y⌋₊ : ℕ) : ℝ) < n := by
      exact_mod_cast hnL
    rwa [Nat.cast_sub hmL] at this
  have hn_big : Real.exp ((y : ℝ) / 10) / 2 < n := by linarith
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn_big
  have hlo := logn_lower hY hn_big
  have hhi : Real.log n ≤ (y : ℝ) / 4 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnc
    push_cast at h
    exact logn_upper hY hnpos (by exact_mod_cast hcpos) (by exact_mod_cast hLpos)
      (by exact_mod_cast primorial_pos y) h hL_le hloss
  have hk := window_ok hY hlogY1 hm_le hm2 hlo hhi
  refine ⟨n, by exact_mod_cast (by linarith : (N : ℝ) ≤ n), by linarith, fun q hq hnd ↦ ?_⟩
  have hyq := hcover (kfun 30 n) hk q hq hnd
  have : (y : ℝ) < q := by exact_mod_cast hyq
  linarith

end Erdos663Prep
