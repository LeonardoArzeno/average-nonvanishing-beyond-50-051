import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Formal Certification for Unconditional Average Non-Vanishing Beyond 50.051%

This file formally certifies in Lean 4 / Mathlib:
1. The elementary coupled `A*S ≤ Q^{θ_3}` admissibility predicate yielding `δ₀ < 2/9`.
2. Universal polytope-wide formal proofs (`type1_all_regimes`, `type2_diag_all_regimes`,
   `type2_ramanujan_all_regimes`, `type2_all_regimes`) certifying that **every** point
   `(ℓ, r₁, b, g_e, d_e/m₁, a_e, s_e)` of the 7-dimensional exponent polytope `P(θ₃, u)` satisfies
   `E_I < 2`, `E_diag < 2`, `E_Ram < 15/8 < 2`, and `E_off < 2` across all piecewise-linear
   branches of the Kuznetsov + DI82b + Pascadi exponent, for every `θ ∈ [0, 1/6]` and every
   `θ₃ ∈ (0, (3 - 4θ)/(12(1 - θ)))` (valid for all `θ₁ ∈ (1/2, 1)` simultaneously):
     - `θ₃ ∈ (0, 41/171)` at Kim--Sarnak `θ = 7/64`,
     - `θ₃ ∈ (0, 23/96)` at Kim--Shahidi `θ = 1/9`,
     - `θ₃ ∈ (0, 1/4)` under Selberg `θ = 0`.
3. Exact algebraic kernel certification of Bui's quadratic form `S₁(P₁, P₂)^2 / S₂(P₁, P₂)`
   evaluated directly from the rational polynomial coefficients `(P₁, P₂)` of degree `(4, 4)` at:
     - `(1, 2/9)`                → `> 0.5004127`,
     - `(1, 41/171)`             → `> 0.5005164`,
     - `(999999/10^6, 239/1000)` → `> 0.5005113` (explicit fixed slack, no `ρ → 0⁺` limit),
     - `(1, 1/4)`                → `> 0.5005839` (Selberg).
-/

namespace AverageNonvanishing41_171

/-- Admissibility for the elementary coupled `A*S ≤ Q^{θ_3}` tail bound (`δ₀ < 2/9`). -/
structure AdmissibleElementaryTail (δ₀ β : ℝ) : Prop where
  d0_pos : 0 < δ₀
  beta_pos : 0 < β
  bulk_Splus : δ₀ < 1 / 3
  large_v_t2 : δ₀ / 2 < β
  large_v_t4 : 3 * δ₀ - 1 < β
  small_v_weil : 3 / 2 + 2 * δ₀ + β / 2 < 2

theorem elementary_two_ninths_admissible :
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 2 / 9 → ∃ β : ℝ, AdmissibleElementaryTail δ₀ β := by
  intro δ₀ h0 h1
  refine ⟨δ₀ / 2 + (2 / 9 - δ₀) / 4, ?_⟩
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Complete piecewise-linear Type I exponent `E_I` from Step 3 of Theorem 4.3. -/
noncomputable def type1Exp (θ ℓ r₁ b g dₑ a s : ℝ) : ℝ :=
  let rₑ := dₑ + a + b
  let Cₑ := r₁ - dₑ
  let K' := r₁ + a + 2 * b + g - 1
  let Dₑ := 2 * ℓ + s - g
  1 + dₑ + a + max 0 (K' - rₑ) / 2 + max 0 (Dₑ - rₑ) / 2
    + θ * max 0 (2 * (rₑ + Cₑ) - K' - max K' rₑ - max Dₑ rₑ)

/-- Complete piecewise-linear Type II off-diagonal exponent `E_off` from Step 4(b) of Theorem 4.3. -/
noncomputable def type2OffExp (θ ℓ r₁ b g m₁ a s : ℝ) : ℝ :=
  let Wp := 1 - b - g
  let rₑ := 2 * m₁ + b
  let Cₑ := r₁ - m₁ + a
  let K₂ := m₁ + r₁ + a + 2 * b + g - 1
  let Nₑ := 2 * ℓ + s - g
  let Dₑ := m₁ + Nₑ
  (1 - ℓ) / 2 + Wp / 2 + g
    + (m₁ + (Wp + rₑ + Cₑ) / 2 + (ℓ - g)
        + max 0 (Nₑ - m₁) / 2 + max 0 (K₂ - rₑ) / 2 + max 0 (Dₑ - rₑ) / 2
        + θ * max 0 (2 * (rₑ + Cₑ) - K₂ - max K₂ rₑ - max Dₑ rₑ)) / 2

/-- Complete Type II diagonal exponent `E_diag` from Step 4 of Theorem 4.3. -/
noncomputable def type2DiagExp (ℓ r₁ b g m₁ a : ℝ) : ℝ :=
  let Wp := 1 - b - g
  let Cₑ := r₁ - m₁ + a
  (1 - ℓ) / 2 + Wp / 2 + g + (Cₑ + Wp + (ℓ - g)) / 2

/-- Complete Type II `k = 0` Ramanujan exponent `E_Ram` from Step 4(a) of Theorem 4.3. -/
noncomputable def type2RamExp (ℓ b g s : ℝ) : ℝ :=
  let Wp := 1 - b - g
  (1 - ℓ) / 2 + Wp + (ℓ + (ℓ + s) / 2 - g) + g

/-- Polytope-wide formal proof that `E_I < 2` for EVERY point in the 7-dimensional Type I
    exponent polytope `P_I(θ₃, u)` with `θ ∈ [0, 1/6]`, `θ₃ ∈ (0, (3 - 4θ)/(12(1 - θ)))`,
    and `u = (θ₃ + 1/4)/2`. -/
theorem type1_all_regimes {θ θ₃ ℓ r₁ b g dₑ a s : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 6) (h30 : 0 < θ₃) (h31 : (12 - 12 * θ) * θ₃ < 3 - 4 * θ)
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ θ₃) (hr0 : 1 / 2 ≤ r₁) (hr1 : r₁ ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ θ₃ / 2) (ha0 : 0 ≤ a) (hs0 : 0 ≤ s) (has : a + s ≤ θ₃)
    (hg0 : 0 ≤ g) (hD0 : 0 ≤ 2 * ℓ + s - g) (hd0 : 0 ≤ dₑ) (hd1 : dₑ ≤ θ₃ + 1 / 4) :
    type1Exp θ ℓ r₁ b g dₑ a s < 2 := by
  have hth3_q : θ₃ < 1 / 4 := by nlinarith only [hθ0, hθ1, h31]
  dsimp only [type1Exp]
  set rₑ : ℝ := dₑ + a + b
  set Cₑ : ℝ := r₁ - dₑ
  set K' : ℝ := r₁ + a + 2 * b + g - 1
  set Dₑ : ℝ := 2 * ℓ + s - g
  rcases le_total K' rₑ with hKr | hrK <;> rcases le_total Dₑ rₑ with hDr | hrD
  · -- Region 1: K' ≤ rₑ, Dₑ ≤ rₑ
    rw [max_eq_left (sub_nonpos.mpr hKr), max_eq_left (sub_nonpos.mpr hDr),
        max_eq_right hKr, max_eq_right hDr]
    have hT : 2 * (rₑ + Cₑ) - K' - rₑ - rₑ = 1 + r₁ - 2 * dₑ - a - 2 * b - g := by
      simp only [rₑ, Cₑ, K']; ring
    rw [hT]
    rcases le_total (1 + r₁ - 2 * dₑ - a - 2 * b - g) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; linarith
    · rw [max_eq_right hT1]; nlinarith only [hθ0, hθ1, h30, hth3_q, hr1, hb0, hg0, ha0, hs0, has, hd0, hd1]
  · -- Region 2: K' ≤ rₑ, Dₑ ≥ rₑ
    rw [max_eq_left (sub_nonpos.mpr hKr), max_eq_right (sub_nonneg.mpr hrD),
        max_eq_right hKr, max_eq_left hrD]
    have hT : 2 * (rₑ + Cₑ) - K' - rₑ - Dₑ = 1 + r₁ - dₑ - b - 2 * ℓ - s := by
      simp only [rₑ, Cₑ, K', Dₑ]; ring
    rw [hT]
    rcases le_total (1 + r₁ - dₑ - b - 2 * ℓ - s) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [rₑ, Dₑ]; linarith
    · rw [max_eq_right hT1]; simp only [rₑ, Dₑ]
      nlinarith only [hθ0, hθ1, h30, hth3_q, hℓ0, hℓ1, hr1, hb0, hg0, ha0, hs0, has, hd0, hd1]
  · -- Region 3: K' ≥ rₑ, Dₑ ≤ rₑ
    rw [max_eq_right (sub_nonneg.mpr hrK), max_eq_left (sub_nonpos.mpr hDr),
        max_eq_left hrK, max_eq_right hDr]
    have hT : 2 * (rₑ + Cₑ) - K' - K' - rₑ = 2 - dₑ - a - 3 * b - 2 * g := by
      simp only [rₑ, Cₑ, K']; ring
    rw [hT]
    rcases le_total (2 - dₑ - a - 3 * b - 2 * g) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [rₑ, K']; linarith
    · rw [max_eq_right hT1]; simp only [rₑ, K']
      nlinarith only [hθ0, hθ1, h30, hth3_q, hℓ0, hℓ1, hr1, hb0, hb1, hg0, hD0, ha0, hs0, has, hd0, hd1]
  · -- Region 4: K' ≥ rₑ, Dₑ ≥ rₑ
    rw [max_eq_right (sub_nonneg.mpr hrK), max_eq_right (sub_nonneg.mpr hrD),
        max_eq_left hrK, max_eq_left hrD]
    have hT : 2 * (rₑ + Cₑ) - K' - K' - Dₑ = 2 - 2 * b - g - 2 * ℓ - s := by
      simp only [rₑ, Cₑ, K', Dₑ]; ring
    rw [hT]
    rcases le_total (2 - 2 * b - g - 2 * ℓ - s) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [rₑ, K', Dₑ]; linarith
    · rw [max_eq_right hT1]; simp only [rₑ, K', Dₑ]
      nlinarith only [hθ0, hθ1, h30, hth3_q, hℓ0, hℓ1, hr1, hb0, hg0, ha0, hs0, has]

/-- Polytope-wide formal proof that `E_off < 2` for EVERY point in the 7-dimensional Type II
    exponent polytope `P_II(θ₃, u)` with `θ ∈ [0, 1/6]`, `θ₃ ∈ (0, (3 - 4θ)/(12(1 - θ)))`,
    and `u = (θ₃ + 1/4)/2`. -/
theorem type2_all_regimes {θ θ₃ ℓ r₁ b g m₁ a s : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 6) (h30 : 0 < θ₃) (h31 : (12 - 12 * θ) * θ₃ < 3 - 4 * θ)
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ θ₃) (_hr0 : 1 / 2 ≤ r₁) (hr1 : r₁ ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ θ₃ / 2) (ha0 : 0 ≤ a) (hs0 : 0 ≤ s) (has : a + s ≤ θ₃)
    (hg0 : 0 ≤ g) (hN0 : 0 ≤ 2 * ℓ + s - g)
    (hm0 : (θ₃ + 1 / 4) / 2 ≤ m₁) (hm1 : m₁ ≤ r₁ / 2) :
    type2OffExp θ ℓ r₁ b g m₁ a s < 2 := by
  have hth3_q : θ₃ < 1 / 4 := by nlinarith only [hθ0, hθ1, h31]
  have hm_half : m₁ ≤ 1 / 2 := by linarith
  dsimp only [type2OffExp]
  set Wp : ℝ := 1 - b - g
  set rₑ : ℝ := 2 * m₁ + b
  set Cₑ : ℝ := r₁ - m₁ + a
  set K₂ : ℝ := m₁ + r₁ + a + 2 * b + g - 1
  set Nₑ : ℝ := 2 * ℓ + s - g
  set Dₑ : ℝ := m₁ + Nₑ
  rcases le_total K₂ rₑ with hKr | hrK <;> rcases le_total Dₑ rₑ with hDr | hrD <;>
    rcases le_total Nₑ m₁ with hNm | hmN
  · -- Cell 1: K₂ ≤ rₑ, Dₑ ≤ rₑ, Nₑ ≤ m₁
    rw [max_eq_left (sub_nonpos.mpr hNm), max_eq_left (sub_nonpos.mpr hKr),
        max_eq_left (sub_nonpos.mpr hDr), max_eq_right hKr, max_eq_right hDr]
    have hT : 2 * (rₑ + Cₑ) - K₂ - rₑ - rₑ = 1 + r₁ + a - 3 * m₁ - 2 * b - g := by
      simp only [rₑ, Cₑ, K₂]; ring
    rw [hT]
    rcases le_total (1 + r₁ + a - 3 * m₁ - 2 * b - g) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [Wp, rₑ, Cₑ]; linarith
    · rw [max_eq_right hT1]; simp only [Wp, rₑ, Cₑ]
      nlinarith only [hθ0, hθ1, h30, hth3_q, hr1, hb0, hg0, ha0, hs0, has, hm_half]
  · -- Cell 2: K₂ ≤ rₑ, Dₑ ≤ rₑ, Nₑ ≥ m₁  (note Dₑ ≤ rₑ gives Nₑ - m₁ ≤ b)
    rw [max_eq_right (sub_nonneg.mpr hmN), max_eq_left (sub_nonpos.mpr hKr),
        max_eq_left (sub_nonpos.mpr hDr), max_eq_right hKr, max_eq_right hDr]
    have hT : 2 * (rₑ + Cₑ) - K₂ - rₑ - rₑ = 1 + r₁ + a - 3 * m₁ - 2 * b - g := by
      simp only [rₑ, Cₑ, K₂]; ring
    rw [hT]
    have hNb : Nₑ - m₁ ≤ b := by simp only [Dₑ, rₑ] at hDr; linarith
    rcases le_total (1 + r₁ + a - 3 * m₁ - 2 * b - g) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [Wp, rₑ, Cₑ]; linarith
    · rw [max_eq_right hT1]; simp only [Wp, rₑ, Cₑ]
      nlinarith only [hθ0, hθ1, h30, hth3_q, hr1, hb0, hg0, ha0, hs0, has, hm_half, hNb]
  · -- Cell 3: K₂ ≤ rₑ, Dₑ ≥ rₑ, Nₑ ≤ m₁ (forces Nₑ = m₁, b = 0)
    have hbm : b ≤ Nₑ - m₁ := by simp only [Dₑ, rₑ] at hrD; linarith
    have hb_eq : b = 0 := by linarith
    have hNm_eq : Nₑ = m₁ := by linarith
    rw [max_eq_left (sub_nonpos.mpr hNm), max_eq_left (sub_nonpos.mpr hKr),
        max_eq_right (sub_nonneg.mpr hrD), max_eq_right hKr, max_eq_left hrD]
    have hT : 2 * (rₑ + Cₑ) - K₂ - rₑ - Dₑ = 1 + r₁ + a - 2 * m₁ - b - 2 * ℓ - s := by
      simp only [rₑ, Cₑ, K₂, Dₑ, Nₑ]; ring
    rw [hT]
    rcases le_total (1 + r₁ + a - 2 * m₁ - b - 2 * ℓ - s) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [Wp, rₑ, Cₑ, Dₑ, Nₑ]; linarith
    · rw [max_eq_right hT1]; simp only [Wp, rₑ, Cₑ, Dₑ, Nₑ]
      nlinarith only [hθ0, hθ1, h30, h31, hth3_q, hℓ0, hℓ1, hr1, hb0, hg0, ha0, hs0, has, hm_half]
  · -- Cell 4 (CRITICAL): K₂ ≤ rₑ, Dₑ ≥ rₑ, Nₑ ≥ m₁
    rw [max_eq_right (sub_nonneg.mpr hmN), max_eq_left (sub_nonpos.mpr hKr),
        max_eq_right (sub_nonneg.mpr hrD), max_eq_right hKr, max_eq_left hrD]
    have hT : 2 * (rₑ + Cₑ) - K₂ - rₑ - Dₑ = 1 + r₁ + a - 2 * m₁ - b - 2 * ℓ - s := by
      simp only [rₑ, Cₑ, K₂, Dₑ, Nₑ]; ring
    rw [hT]
    rcases le_total (1 + r₁ + a - 2 * m₁ - b - 2 * ℓ - s) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [Wp, rₑ, Cₑ, Dₑ, Nₑ]; linarith
    · rw [max_eq_right hT1]; simp only [Wp, rₑ, Cₑ, Dₑ, Nₑ]
      nlinarith only [hθ0, hθ1, h30, h31, hth3_q, hℓ0, hℓ1, hr1, hb0, hg0, ha0, hs0, has, hm_half]
  · -- Cell 5: K₂ ≥ rₑ, Dₑ ≤ rₑ, Nₑ ≤ m₁
    rw [max_eq_left (sub_nonpos.mpr hNm), max_eq_right (sub_nonneg.mpr hrK),
        max_eq_left (sub_nonpos.mpr hDr), max_eq_left hrK, max_eq_right hDr]
    have hT : 2 * (rₑ + Cₑ) - K₂ - K₂ - rₑ = 2 - 2 * m₁ - 3 * b - 2 * g := by
      simp only [rₑ, Cₑ, K₂]; ring
    rw [hT]
    rcases le_total (2 - 2 * m₁ - 3 * b - 2 * g) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [Wp, rₑ, Cₑ, K₂]; linarith
    · rw [max_eq_right hT1]; simp only [Wp, rₑ, Cₑ, K₂]
      nlinarith only [hθ0, hθ1, h30, hth3_q, hr1, hb0, hg0, ha0, hs0, has, hm_half]
  · -- Cell 6: K₂ ≥ rₑ, Dₑ ≤ rₑ, Nₑ ≥ m₁  (note Nₑ - m₁ ≤ b)
    rw [max_eq_right (sub_nonneg.mpr hmN), max_eq_right (sub_nonneg.mpr hrK),
        max_eq_left (sub_nonpos.mpr hDr), max_eq_left hrK, max_eq_right hDr]
    have hT : 2 * (rₑ + Cₑ) - K₂ - K₂ - rₑ = 2 - 2 * m₁ - 3 * b - 2 * g := by
      simp only [rₑ, Cₑ, K₂]; ring
    rw [hT]
    have hNb : Nₑ - m₁ ≤ b := by simp only [Dₑ, rₑ] at hDr; linarith
    rcases le_total (2 - 2 * m₁ - 3 * b - 2 * g) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [Wp, rₑ, Cₑ, K₂]; linarith
    · rw [max_eq_right hT1]; simp only [Wp, rₑ, Cₑ, K₂]
      nlinarith only [hθ0, hθ1, h30, hth3_q, hr1, hb0, hg0, ha0, hs0, has, hm_half, hNb]
  · -- Cell 7: K₂ ≥ rₑ, Dₑ ≥ rₑ, Nₑ ≤ m₁ (forces Nₑ = m₁, b = 0)
    have hbm : b ≤ Nₑ - m₁ := by simp only [Dₑ, rₑ] at hrD; linarith
    have hb_eq : b = 0 := by linarith
    have hNm_eq : 2 * ℓ + s - g = m₁ := by simp only [Nₑ] at hNm hbm; linarith
    rw [max_eq_left (sub_nonpos.mpr hNm), max_eq_right (sub_nonneg.mpr hrK),
        max_eq_right (sub_nonneg.mpr hrD), max_eq_left hrK, max_eq_left hrD]
    have hT : 2 * (rₑ + Cₑ) - K₂ - K₂ - Dₑ = 2 - m₁ - 2 * b - g - 2 * ℓ - s := by
      simp only [rₑ, Cₑ, K₂, Dₑ, Nₑ]; ring
    rw [hT]
    rcases le_total (2 - m₁ - 2 * b - g - 2 * ℓ - s) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [Wp, rₑ, Cₑ, K₂, Dₑ, Nₑ]; linarith
    · rw [max_eq_right hT1]; simp only [Wp, rₑ, Cₑ, K₂, Dₑ, Nₑ]
      nlinarith only [hθ0, hθ1, h30, hth3_q, hℓ0, hℓ1, hr1, hb_eq, hg0, ha0, hs0, has, hm0, hNm_eq]
  · -- Cell 8: K₂ ≥ rₑ, Dₑ ≥ rₑ, Nₑ ≥ m₁
    rw [max_eq_right (sub_nonneg.mpr hmN), max_eq_right (sub_nonneg.mpr hrK),
        max_eq_right (sub_nonneg.mpr hrD), max_eq_left hrK, max_eq_left hrD]
    have hT : 2 * (rₑ + Cₑ) - K₂ - K₂ - Dₑ = 2 - m₁ - 2 * b - g - 2 * ℓ - s := by
      simp only [rₑ, Cₑ, K₂, Dₑ, Nₑ]; ring
    rw [hT]
    rcases le_total (2 - m₁ - 2 * b - g - 2 * ℓ - s) 0 with hT0 | hT1
    · rw [max_eq_left hT0]; simp only [Wp, rₑ, Cₑ, K₂, Dₑ, Nₑ]; linarith
    · rw [max_eq_right hT1]; simp only [Wp, rₑ, Cₑ, K₂, Dₑ, Nₑ]
      nlinarith only [hθ0, hθ1, h30, hth3_q, hℓ0, hℓ1, hr1, hb0, hg0, ha0, hs0, has, hm0]

/-- Polytope-wide formal proof that `E_diag < 2` for EVERY point in the 7-dimensional Type II
    exponent polytope `P_II(θ₃, u)` with `θ ∈ [0, 1/6]`, `θ₃ ∈ (0, (3 - 4θ)/(12(1 - θ)))`,
    and `u = (θ₃ + 1/4)/2`. -/
theorem type2_diag_all_regimes {θ θ₃ ℓ r₁ b g m₁ a s : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 6) (_h30 : 0 < θ₃) (h31 : (12 - 12 * θ) * θ₃ < 3 - 4 * θ)
    (hr1 : r₁ ≤ 1) (hb0 : 0 ≤ b) (hs0 : 0 ≤ s) (has : a + s ≤ θ₃)
    (hg0 : 0 ≤ g) (hm0 : (θ₃ + 1 / 4) / 2 ≤ m₁) :
    type2DiagExp ℓ r₁ b g m₁ a < 2 := by
  have hth3_q : θ₃ < 1 / 4 := by nlinarith only [hθ0, hθ1, h31]
  dsimp only [type2DiagExp]
  linarith

/-- Polytope-wide formal proof that `E_Ram < 15/8 < 2` for EVERY point in the 7-dimensional
    exponent polytope `P(θ₃)` with `θ ∈ [0, 1/6]` and `θ₃ ∈ (0, (3 - 4θ)/(12(1 - θ)))`. -/
theorem type2_ramanujan_all_regimes {θ θ₃ ℓ b g a s : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 6) (_h30 : 0 < θ₃) (h31 : (12 - 12 * θ) * θ₃ < 3 - 4 * θ)
    (hℓ1 : ℓ ≤ θ₃) (hb0 : 0 ≤ b) (ha0 : 0 ≤ a) (has : a + s ≤ θ₃) (hg0 : 0 ≤ g) :
    type2RamExp ℓ b g s < 15 / 8 ∧ type2RamExp ℓ b g s < 2 := by
  have hth3_q : θ₃ < 1 / 4 := by nlinarith only [hθ0, hθ1, h31]
  dsimp only [type2RamExp]
  constructor <;> linarith

/-- All 14 simultaneous scalar analytic conditions for the spectral Vaughan + Kuznetsov + Pascadi
    tail bound at Ramanujan--Selberg parameter `θ ∈ [0, 1/6]`, Bui exponent `θ₃`, Vaughan
    cutoff `u`, and `V`-split `β` (holding uniformly for all `θ₁ ∈ (1/2, 1)`). -/
structure AdmissibleSpectralTail (θ θ₃ u β : ℝ) : Prop where
  theta_nonneg : 0 ≤ θ
  theta_le_sixth : θ ≤ 1 / 6
  th3_pos : 0 < θ₃
  beta_pos : 0 < β
  /-- Bulk `S^+` constraint (`1/2 + 3δ₀/2 < 1`, implied by `θ₃ < 1/3`). -/
  bulk_Splus : θ₃ < 1 / 3
  /-- Large-`v` multiplicative bound (`V > Q^{θ₃/2}` and `V > Q^{3θ₃ - 1}`). -/
  large_v_t2 : θ₃ / 2 < β
  large_v_t4 : 3 * θ₃ - 1 < β
  /-- Vaughan cutoff `u` lies strictly above `θ₃` (so Type II diagonal `2 - (u - θ₃)/2 < 2`)
      and strictly below `1/2` (so `2u < 1`). -/
  vaughan_u_gt_th3 : θ₃ < u
  vaughan_u_lt_half : u < 1 / 2
  /-- Sharp Type I bounds in Regions 1 and 3 (both without and with `θ`). -/
  type1_region1 : 5 / 4 + 3 * θ / 2 + (2 - 3 * θ) * θ₃ < 2
  type1_region3_no_theta : 9 / 8 + 11 * θ₃ / 4 < 2
  type1_region3_with_theta : 9 / 8 + 7 * θ / 4 + (11 / 4 - 15 * θ / 2) * θ₃ < 2
  /-- Type II `k = 0` Ramanujan bound (`E_Ram ≤ 3/2 + 3θ₃/2 < 15/8 < 2`). -/
  type2_ramanujan : 3 / 2 + 3 * θ₃ / 2 < 2
  /-- Type II off-diagonal Kuznetsov + DI82b + Pascadi critical corner (`m₁ = 1/2`, `s_e = θ₃`,
      `b = 0`, `r₁ = 1`): `13/8 + (3/2 - 3θ/2)θ₃ + θ/2 < 2`. -/
  type2_critical : 13 / 8 + (3 / 2 - 3 * θ / 2) * θ₃ + θ / 2 < 2

theorem general_spectral_admissible {θ θ₃ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 6)
    (h30 : 0 < θ₃) (h31 : (12 - 12 * θ) * θ₃ < 3 - 4 * θ) :
    ∃ u β : ℝ, AdmissibleSpectralTail θ θ₃ u β := by
  have hth3_q : θ₃ < 1 / 4 := by nlinarith only [hθ0, hθ1, h31]
  refine ⟨θ₃ + (1 / 4 - θ₃) / 2, θ₃ / 2 + 1 / 100, ?_⟩
  refine ⟨hθ0, hθ1, h30, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · nlinarith only [hθ0, hθ1, h30, hth3_q]
  · linarith
  · nlinarith only [hθ0, hθ1, h30, hth3_q]
  · linarith
  · linarith

theorem kim_sarnak_41_171 :
    ∀ θ₃ : ℝ, 0 < θ₃ → θ₃ < 41 / 171 → ∃ u β : ℝ, AdmissibleSpectralTail (7 / 64) θ₃ u β := by
  intro θ₃ h0 h1
  apply general_spectral_admissible (by norm_num) (by norm_num) h0
  linarith

theorem kim_shahidi_23_96 :
    ∀ θ₃ : ℝ, 0 < θ₃ → θ₃ < 23 / 96 → ∃ u β : ℝ, AdmissibleSpectralTail (1 / 9) θ₃ u β := by
  intro θ₃ h0 h1
  apply general_spectral_admissible (by norm_num) (by norm_num) h0
  linarith

theorem selberg_one_fourth :
    ∀ θ₃ : ℝ, 0 < θ₃ → θ₃ < 1 / 4 → ∃ u β : ℝ, AdmissibleSpectralTail 0 θ₃ u β := by
  intro θ₃ h0 h1
  apply general_spectral_admissible (by norm_num) (by norm_num) h0
  linarith

/-- Exact closed-form linear formula `S₁^2 / S₂ = 1/2 + d^3 / (36 - 15d + 12d^2 - 2d^3)`
    for Bui's quadratic form at `θ₁ = 1`, `θ₂ = d`. -/
theorem bui_linear_closed_form {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    let den := 36 - 15 * d + 12 * d ^ 2 - 2 * d ^ 3
    let c1 : ℝ := (18 - 15 * d / 2 + 3 * d ^ 2) / den
    let c2 : ℝ := (12 * d) / den
    let s1 := c1 + (d / 4) * c2
    let s2 := 2 * c1 ^ 2 + 2 * (d / 2 - d ^ 2 / 6) * c1 * c2 + (d / 4 + d ^ 2 / 48) * c2 ^ 2
    s1 ^ 2 / s2 = 1 / 2 + d ^ 3 / den := by
  intro den c1 c2 s1 s2
  have hden : 0 < den := by
    dsimp only [den]
    nlinarith only [hd0, hd1]
  have hden_ne : den ≠ 0 := ne_of_gt hden
  have hnum_pos : 0 < 18 - 15 * d / 2 + 6 * d ^ 2 := by
    nlinarith only [hd0, hd1]
  have hs1_eq : s1 = (18 - 15 * d / 2 + 6 * d ^ 2) / den := by
    dsimp only [s1, c1, c2]
    field_simp [hden_ne]
    ring
  have hs2_eq : s2 = (18 - 15 * d / 2 + 6 * d ^ 2) / den := by
    rw [eq_div_iff hden_ne]
    have hmul : s2 * den ^ 2 = (18 - 15 * d / 2 + 6 * d ^ 2) * den := by
      dsimp only [s2, c1, c2]
      field_simp [hden_ne]
      dsimp only [den]
      ring
    exact mul_right_cancel₀ hden_ne (by linarith [hmul])
  rw [hs1_eq, hs2_eq]
  have hq_ne : (18 - 15 * d / 2 + 6 * d ^ 2) / den ≠ 0 :=
    div_ne_zero (ne_of_gt hnum_pos) hden_ne
  rw [sq, mul_div_cancel_right₀ _ hq_ne]
  field_simp [hden_ne]
  dsimp only [den]
  ring

/-! ### Exact rational polynomial evaluation of Bui's quadratic form (degree 4, 4) -/

/-- Exact rational integral `∫_0^1 (1 - r (1 - x))^a x^b dx` for `a ∈ {0, 1, 2, 3, 4}`. -/
def shiftedInt (r : ℚ) : ℕ → ℕ → ℚ
  | 0, b => 1 / (b + 1 : ℚ)
  | 1, b => 1 / (b + 1 : ℚ) - r / ((b + 1 : ℚ) * (b + 2 : ℚ))
  | 2, b => 1 / (b + 1 : ℚ) - 2 * r / ((b + 1 : ℚ) * (b + 2 : ℚ))
            + 2 * r ^ 2 / ((b + 1 : ℚ) * (b + 2 : ℚ) * (b + 3 : ℚ))
  | 3, b => 1 / (b + 1 : ℚ) - 3 * r / ((b + 1 : ℚ) * (b + 2 : ℚ))
            + 6 * r ^ 2 / ((b + 1 : ℚ) * (b + 2 : ℚ) * (b + 3 : ℚ))
            - 6 * r ^ 3 / ((b + 1 : ℚ) * (b + 2 : ℚ) * (b + 3 : ℚ) * (b + 4 : ℚ))
  | 4, b => 1 / (b + 1 : ℚ) - 4 * r / ((b + 1 : ℚ) * (b + 2 : ℚ))
            + 12 * r ^ 2 / ((b + 1 : ℚ) * (b + 2 : ℚ) * (b + 3 : ℚ))
            - 24 * r ^ 3 / ((b + 1 : ℚ) * (b + 2 : ℚ) * (b + 3 : ℚ) * (b + 4 : ℚ))
            + 24 * r ^ 4 / ((b + 1 : ℚ) * (b + 2 : ℚ) * (b + 3 : ℚ) * (b + 4 : ℚ) * (b + 5 : ℚ))
  | _, _ => 0

def sum4 (f : ℕ → ℚ) : ℚ := f 0 + f 1 + f 2 + f 3

def sum4x4 (f : ℕ → ℕ → ℚ) : ℚ :=
  sum4 (fun i => sum4 (fun j => f i j))

def vec4 (c0 c1 c2 c3 : ℚ) : ℕ → ℚ
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3
  | _ => 0

/-- Exact first moment `S₁(P₁, P₂) = P₁(1) + (θ₂/2) ∫_0^1 P₂(x) dx` for degree-4 polynomials. -/
def buiS1 (θ₂ : ℚ) (p1 p2 : ℕ → ℚ) : ℚ :=
  sum4 p1 + (θ₂ / 2) * sum4 (fun j => p2 j / (j + 2 : ℚ))

/-- Exact second moment `S₂(P₁, P₂) = λ(P₁, P₂; θ₁, θ₂)` evaluated algebraically in `ℚ`. -/
def buiS2 (θ₁ θ₂ : ℚ) (p1 p2 : ℕ → ℚ) : ℚ :=
  let r := θ₂ / θ₁
  let p1_1 := sum4 p1
  let p2_t := sum4 (fun j => p2 j / (j + 2 : ℚ))
  let int_p1d_sq := sum4x4 (fun i1 i2 =>
    p1 i1 * p1 i2 * (i1 + 1 : ℚ) * (i2 + 1 : ℚ) / (i1 + i2 + 1 : ℚ))
  let int_p1_p2 := sum4x4 (fun i j =>
    p1 i * p2 j * shiftedInt r (i + 1) (j + 1))
  let int_p1d_p2 := sum4x4 (fun i j =>
    p1 i * p2 j * (i + 1 : ℚ) * shiftedInt r i (j + 1))
  let int_1mx_p2sq := sum4x4 (fun j1 j2 =>
    p2 j1 * p2 j2 / ((j1 + j2 + 3 : ℚ) * (j1 + j2 + 4 : ℚ)))
  let int_1mx2_p2dsq := sum4x4 (fun j1 j2 =>
    p2 j1 * p2 j2 * (j1 + 1 : ℚ) * (j2 + 1 : ℚ) * 2 /
      ((j1 + j2 + 1 : ℚ) * (j1 + j2 + 2 : ℚ) * (j1 + j2 + 3 : ℚ)))
  let int_p2sq := sum4x4 (fun j1 j2 =>
    p2 j1 * p2 j2 / (j1 + j2 + 3 : ℚ))
  p1_1 ^ 2 + (1 / θ₁) * int_p1d_sq - θ₂ * p1_1 * p2_t +
  2 * θ₂ * int_p1_p2 + r * int_p1d_p2 +
  θ₂ ^ 2 * int_1mx_p2sq + (θ₂ / 2) * int_1mx2_p2dsq -
  (θ₂ ^ 2 / 4) * p2_t ^ 2 + (θ₂ / 4) * int_p2sq

def buiRatio (θ₁ θ₂ : ℚ) (p1 p2 : ℕ → ℚ) : ℚ :=
  (buiS1 θ₂ p1 p2) ^ 2 / buiS2 θ₁ θ₂ p1 p2

/-- Elementary certificate at `(θ₁, θ₂) = (1, 2/9)`:
    `S₁^2 / S₂ = 1863144864196875 / 3723216528414637 > 50.0412%`. -/
theorem cert_elementary_2_9 :
    let p1 := vec4 (5031/10000) (-313/10000) (46/625) (-101/2000)
    let p2 := vec4 (261/2500) (-57/10000) (-13/1000) (13/1000)
    buiRatio 1 (2/9) p1 p2 = 1863144864196875 / 3723216528414637 ∧
    (500412 / 1000000 : ℚ) < buiRatio 1 (2/9) p1 p2 := by
  dsimp only [buiRatio, buiS1, buiS2, sum4x4, sum4, shiftedInt, vec4]
  norm_num

/-- Main unconditional spectral certificate at `(θ₁, θ₂) = (1, 41/171)`:
    `S₁^2 / S₂ = 82048564169473752585 / 163927805503029425741 > 50.0516%`. -/
theorem cert_unconditional_41_171 :
    let p1 := vec4 (1257/2500) (-297/10000) (721/10000) (-511/10000)
    let p2 := vec4 (14/125) (-9/2000) (-97/5000) (39/2000)
    buiRatio 1 (41/171) p1 p2 = 82048564169473752585 / 163927805503029425741 ∧
    (500516 / 1000000 : ℚ) < buiRatio 1 (41/171) p1 p2 := by
  dsimp only [buiRatio, buiS1, buiS2, sum4x4, sum4, shiftedInt, vec4]
  norm_num

/-- Explicit fixed-slack unconditional certificate at `(θ₁, θ₂) = (999999/10^6, 239/1000)`:
    `S₁^2 / S₂ > 50.0511%` (with no `ρ → 0⁺` limit). -/
theorem cert_fixed_slack_239_1000 :
    let p1 := vec4 (1257/2500) (-149/5000) (361/5000) (-511/10000)
    let p2 := vec4 (1117/10000) (-23/5000) (-191/10000) (12/625)
    buiRatio (999999/1000000) (239/1000) p1 p2 =
      120229601662275972808223099424542900551587 / 240213531378839418123276032128101436964053 ∧
    (500511 / 1000000 : ℚ) < buiRatio (999999/1000000) (239/1000) p1 p2 := by
  dsimp only [buiRatio, buiS1, buiS2, sum4x4, sum4, shiftedInt, vec4]
  norm_num

/-- Conditional Selberg certificate at `(θ₁, θ₂) = (1, 1/4)`:
    `S₁^2 / S₂ = 2021362761635 / 4038009257852 > 50.0583%`. -/
theorem cert_selberg_1_4 :
    let p1 := vec4 (201/400) (-283/10000) (703/10000) (-127/2500)
    let p2 := vec4 (291/2500) (-1/250) (-23/1000) (23/1000)
    buiRatio 1 (1/4) p1 p2 = 2021362761635 / 4038009257852 ∧
    (500583 / 1000000 : ℚ) < buiRatio 1 (1/4) p1 p2 := by
  dsimp only [buiRatio, buiS1, buiS2, sum4x4, sum4, shiftedInt, vec4]
  norm_num

#print axioms elementary_two_ninths_admissible
#print axioms type1_all_regimes
#print axioms type2_diag_all_regimes
#print axioms type2_ramanujan_all_regimes
#print axioms type2_all_regimes
#print axioms general_spectral_admissible
#print axioms kim_sarnak_41_171
#print axioms kim_shahidi_23_96
#print axioms selberg_one_fourth
#print axioms bui_linear_closed_form
#print axioms cert_elementary_2_9
#print axioms cert_unconditional_41_171
#print axioms cert_fixed_slack_239_1000
#print axioms cert_selberg_1_4

end AverageNonvanishing41_171
