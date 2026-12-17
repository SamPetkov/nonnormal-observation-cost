import NonnormalObservationCost.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Analytical, spectral, and positive-operator inequalities (Sections 5, 6, and 9)

This module proves the core analytical and matrix-algebraic lemmas underlying Sections 5, 6,
and 9 of Samuil Petkov's paper:

* `abs_rpow_sub_one_le`: `|x^p - 1| ≤ |x - 1|` for `x ≥ 0`, `0 < p ≤ 1` (Section 5);
* `exp_neg_le_one_sub_add_half_sq` and `aux_lag_gap_lower`: the auxiliary-lag gap lower bound
  `Δ = 1 - e^{-bs} - (γ*/λ)(1 - e^{-λs}) ≥ (b - γ*)² / (2b²) > 0` (Sections 5, 6, and 9);
* `exp_convex_two_point` and `weighted_am_gm_score`: termwise exponential convexity and
  weighted AM--GM inequalities used in Lemma 6.1 and Theorem 9.1;
* `young_sqrt_bound`: `Z √D ≤ (Z²/Δ) D + Δ/4` (Lemma 6.1 and Theorem 9.1);
* `Gp_ineq`: `(1 - x^p)² ≤ 2 G_p(x)` for `x ≥ 0`, `0 < p ≤ 1` (Section 9, Theorem 9.1(ii));
* Positive-operator tilt scalar bounds (Lemma 6.2 and Lemma 9.3):
  `one_sub_sq_le_one_sub`, `one_sub_sq_le_two_one_sub`, `mul_exp_neg_two_le_one_sub_exp`,
  `exp_taylor_bound`, `six_add_two_sqrt_two_lt_ten`, and `tilt_quadratic_bound`;
* Reversible Doob-`h` transform `R^g` (Lemma 6.2): exact reversibility, vanishing logarithmic
  jump-rate sum, escape-rate identity `= ⟨g, H g⟩_μ`, endpoint weight-change Cauchy--Schwarz
  bound, and quadratic tilted-transfer bound `⟨h, T_θ h⟩_μ ≤ e^{32θ²}`.
-/

namespace NonnormalObservationCost

section ScalarExponentialBounds

/-- For `x ≥ 0` and `0 < p ≤ 1`, `|x^p - 1| ≤ |x - 1|` (Section 5 slow-mode saturation). -/
theorem abs_rpow_sub_one_le {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    |x ^ p - 1| ≤ |x - 1| := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Real.zero_rpow (ne_of_gt hp0)]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    by_cases hx1 : x ≤ 1
    · have hlow : x ≤ x ^ p := by
        calc
          x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ p := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hp1
      have hhigh : x ^ p ≤ 1 := by
        calc
          x ^ p ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (le_of_lt hp0)
          _ = 1 := Real.rpow_zero x
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have hxgt : 1 ≤ x := le_of_not_ge hx1
      have hlow : 1 ≤ x ^ p := by
        calc
          (1 : ℝ) = x ^ (0 : ℝ) := (Real.rpow_zero x).symm
          _ ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le hxgt (le_of_lt hp0)
      have hhigh : x ^ p ≤ x := by
        calc
          x ^ p ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxgt hp1
          _ = x := Real.rpow_one x
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- Second-order upper bound `e^{-x} ≤ 1 - x + x² / 2` for `x ≥ 0`. -/
theorem exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t * t / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s * s / 2) ((1 * t + t * 1) / 2) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    have h4 : HasDerivAt f ((0 - 1 + (1 * t + t * 1) / 2) - Real.exp (-t) * (-1)) t :=
      (h1.add h2).sub h3
    have heq : (0 - 1 + (1 * t + t * 1) / 2) - Real.exp (-t) * (-1) = -1 + t + Real.exp (-t) := by
      ring
    rwa [heq] at h4
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    ((((continuous_const.sub continuous_id).add
      ((continuous_id.mul continuous_id).div_const 2)).sub
      (Real.continuous_exp.comp continuous_neg)).continuousOn)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont ?_ ?_
    · intro t _
      exact (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hf_deriv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have hle : f 0 ≤ f x := hf_mono (Set.self_mem_Ici) hx hx
  dsimp only [f] at hle
  rw [neg_zero, Real.exp_zero] at hle
  have hsq : x * x = x ^ 2 := (sq x).symm
  rw [hsq] at hle
  linarith

/-- Auxiliary-lag gap bound (Sections 5, 6, and 9):
for `λ > 0`, `0 ≤ γ* < b`, and `s = (b - γ*) / b²`,
`1 - e^{-bs} - (γ*/λ)(1 - e^{-λs}) ≥ (b - γ*)² / (2 b²) > 0`. -/
theorem aux_lag_gap_lower {lam gs b : ℝ}
    (hlam : 0 < lam) (hgs : 0 ≤ gs) (hgb : gs < b) :
    let s := (b - gs) / b ^ 2
    (b - gs) ^ 2 / (2 * b ^ 2) ≤ 1 - Real.exp (-b * s) - (gs / lam) * (1 - Real.exp (-lam * s)) ∧
    0 < 1 - Real.exp (-b * s) - (gs / lam) * (1 - Real.exp (-lam * s)) := by
  intro s
  have hb : 0 < b := lt_of_le_of_lt hgs hgb
  have hbne : b ≠ 0 := ne_of_gt hb
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hgb) (sq_pos_of_pos hb)
  have hbs_nn : 0 ≤ b * s := mul_nonneg (le_of_lt hb) (le_of_lt hs_pos)
  have h1 : Real.exp (-(b * s)) ≤ 1 - b * s + (b * s) ^ 2 / 2 :=
    exp_neg_le_one_sub_add_half_sq hbs_nn
  have h2 : 1 - lam * s ≤ Real.exp (-(lam * s)) := by
    linarith [Real.add_one_le_exp (-(lam * s))]
  have h3 : (gs / lam) * (1 - Real.exp (-(lam * s))) ≤ gs * s := by
    have hmul : (gs / lam) * (1 - Real.exp (-(lam * s))) ≤ (gs / lam) * (lam * s) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hgs (le_of_lt hlam))
    have hc : (gs / lam) * (lam * s) = gs * s := by
      calc
        gs / lam * (lam * s) = (gs / lam * lam) * s := by ring
        _ = gs * s := by rw [div_mul_cancel₀ _ (ne_of_gt hlam)]
    linarith
  have hrew1 : -b * s = -(b * s) := by ring
  have hrew2 : -lam * s = -(lam * s) := by ring
  rw [hrew1, hrew2]
  have halg : (b - gs) * s - b ^ 2 * s ^ 2 / 2 = (b - gs) ^ 2 / (2 * b ^ 2) := by
    dsimp only [s]
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hbne
    have h2b2 : 2 * b ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hb2
    rw [eq_div_iff h2b2]
    have hc1 : (b - gs) / b ^ 2 * b ^ 2 = b - gs := div_mul_cancel₀ _ hb2
    calc
      ((b - gs) * ((b - gs) / b ^ 2) - b ^ 2 * ((b - gs) / b ^ 2) ^ 2 / 2) * (2 * b ^ 2)
          = 2 * (b - gs) * ((b - gs) / b ^ 2 * b ^ 2) - ((b - gs) / b ^ 2 * b ^ 2) ^ 2 := by
              ring
      _ = 2 * (b - gs) * (b - gs) - (b - gs) ^ 2 := by rw [hc1]
      _ = (b - gs) ^ 2 := by ring
  have hlow : (b - gs) ^ 2 / (2 * b ^ 2) ≤
      1 - Real.exp (-(b * s)) - gs / lam * (1 - Real.exp (-(lam * s))) := by
    have hsq : (b * s) ^ 2 = b ^ 2 * s ^ 2 := by ring
    linarith
  have hpos : 0 < (b - gs) ^ 2 / (2 * b ^ 2) :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hgb)) (mul_pos (by norm_num) (sq_pos_of_pos hb))
  exact ⟨hlow, lt_of_lt_of_le hpos hlow⟩

/-- Elementary two-point convexity of `Real.exp` (via `1 + x ≤ e^x`). -/
theorem exp_convex_two_point {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : ℝ) :
    Real.exp ((1 - p) * u + p * v) ≤ (1 - p) * Real.exp u + p * Real.exp v := by
  set t := u - v
  have h1 : p * t + 1 ≤ Real.exp (p * t) := Real.add_one_le_exp (p * t)
  have h2 : -(1 - p) * t + 1 ≤ Real.exp (-(1 - p) * t) := Real.add_one_le_exp (-(1 - p) * t)
  have hcomb : 1 ≤ (1 - p) * Real.exp (p * t) + p * Real.exp (-(1 - p) * t) := by
    have ha := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1)
    have hb := mul_le_mul_of_nonneg_left h2 hp0
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos ((1 - p) * u + p * v)))
  rw [mul_one, mul_add] at hmul
  have he1 : Real.exp ((1 - p) * u + p * v) * ((1 - p) * Real.exp (p * t)) =
      (1 - p) * Real.exp u := by
    calc
      Real.exp ((1 - p) * u + p * v) * ((1 - p) * Real.exp (p * t))
          = (1 - p) * (Real.exp ((1 - p) * u + p * v) * Real.exp (p * t)) := by ring
      _ = (1 - p) * Real.exp ((1 - p) * u + p * v + p * t) := by rw [← Real.exp_add]
      _ = (1 - p) * Real.exp u := by congr 2; dsimp only [t]; ring
  have he2 : Real.exp ((1 - p) * u + p * v) * (p * Real.exp (-(1 - p) * t)) =
      p * Real.exp v := by
    calc
      Real.exp ((1 - p) * u + p * v) * (p * Real.exp (-(1 - p) * t))
          = p * (Real.exp ((1 - p) * u + p * v) * Real.exp (-(1 - p) * t)) := by ring
      _ = p * Real.exp ((1 - p) * u + p * v + -(1 - p) * t) := by rw [← Real.exp_add]
      _ = p * Real.exp v := by congr 2; dsimp only [t]; ring
  rw [he1, he2] at hmul
  exact hmul

/-- Termwise spectral Jensen + weighted AM--GM inequality used in Lemma 6.1 and Theorem 9.1:
for `0 ≤ p ≤ 1`, `s = p τ`, and every `r ∈ ℝ`,
`e^{-sr} ≤ (1 - p) e^{-bs} + p e^{b(τ - s)} e^{-τr}`. -/
theorem spectral_exp_linear_bound {p b s τ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : s = p * τ) (r : ℝ) :
    Real.exp (-s * r) ≤ (1 - p) * Real.exp (-b * s) + p * Real.exp (b * (τ - s)) * Real.exp (-τ * r) := by
  have h := exp_convex_two_point hp0 hp1 (-b * s) (b * (τ - s) - τ * r)
  have harg : (1 - p) * (-b * s) + p * (b * (τ - s) - τ * r) = -s * r := by
    rw [hs]; ring
  have hrhs : Real.exp (b * (τ - s) - τ * r) = Real.exp (b * (τ - s)) * Real.exp (-τ * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [harg, hrhs] at h
  linarith

/-- Young's inequality `Z √D ≤ (Z² / Δ) D + Δ / 4` for `Δ > 0`, `D ≥ 0` (Lemma 6.1 / Theorem 9.1). -/
theorem young_sqrt_bound {Z Δ D : ℝ} (hΔ : 0 < Δ) (hD : 0 ≤ D) :
    Z * Real.sqrt D ≤ (Z ^ 2 / Δ) * D + Δ / 4 := by
  have hmul : 0 ≤ Δ * ((Z ^ 2 / Δ) * D + Δ / 4 - Z * Real.sqrt D) := by
    have hc : Δ * (Z ^ 2 / Δ) = Z ^ 2 := by
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hΔ)]
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
    have heq : Δ * ((Z ^ 2 / Δ) * D + Δ / 4 - Z * Real.sqrt D) =
        (Z * Real.sqrt D - Δ / 2) ^ 2 := by
      calc
        Δ * ((Z ^ 2 / Δ) * D + Δ / 4 - Z * Real.sqrt D)
            = (Δ * (Z ^ 2 / Δ)) * D + Δ ^ 2 / 4 - Δ * Z * Real.sqrt D := by ring
        _ = Z ^ 2 * Real.sqrt D ^ 2 + Δ ^ 2 / 4 - Δ * Z * Real.sqrt D := by rw [hc, hsq]
        _ = (Z * Real.sqrt D - Δ / 2) ^ 2 := by ring
    rw [heq]
    exact sq_nonneg _
  nlinarith

end ScalarExponentialBounds

section GeneralGpInequality

/-- Auxiliary spectral function `G_p(x) = 1 - (1 + 1/p) x + x^{1+p} / p` from Theorem 9.1(ii). -/
noncomputable def Gp (p x : ℝ) : ℝ :=
  1 - (1 + 1 / p) * x + x ^ (1 + p) / p

/-- **Theorem 9.1(ii) core spectral inequality:**
for `0 < p ≤ 1` and `x ≥ 0`, `(1 - x^p)² ≤ 2 G_p(x)` and `0 ≤ G_p(x)`. -/
theorem Gp_ineq {p x : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    (1 - x ^ p) ^ 2 ≤ 2 * Gp p x ∧ 0 ≤ Gp p x := by
  have hmain : (1 - x ^ p) ^ 2 ≤ 2 * Gp p x := by
    have hpne : p ≠ 0 := ne_of_gt hp0
    by_cases hx0 : x = 0
    · subst hx0
      unfold Gp
      rw [Real.zero_rpow (ne_of_gt hp0), Real.zero_rpow (by linarith)]
      norm_num
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      by_cases hx1 : x ≤ 1
      · -- Case 0 < x ≤ 1: prove 2 G_p(x) ≥ (1 + p)(1 - x)² ≥ (1 - x)² ≥ (1 - x^p)²
        let m : ℝ → ℝ := fun t => t ^ p - 1 + p * (1 - t)
        have hm_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
            HasDerivAt m (p * t ^ (p - 1) - p) t := by
          intro t ht
          rw [interior_Icc] at ht
          have htne : t ≠ 0 := ne_of_gt ht.1
          have h1 : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t :=
            Real.hasDerivAt_rpow_const (p := p) (Or.inl htne)
          have h2 : HasDerivAt (fun s : ℝ => p * (1 - s)) (p * (0 - 1)) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul p
          have h3 : HasDerivAt m ((p * t ^ (p - 1) - 0) + p * (0 - 1)) t :=
            (h1.sub (hasDerivAt_const t (1 : ℝ))).add h2
          have heq : (p * t ^ (p - 1) - 0) + p * (0 - 1) = p * t ^ (p - 1) - p := by ring
          rwa [heq] at h3
        have hm_cont : ContinuousOn m (Set.Icc 0 1) :=
          (((continuous_id.rpow_const (fun _ => Or.inr (le_of_lt hp0))).sub continuous_const).add
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
        have hm_mono : MonotoneOn m (Set.Icc 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hm_cont ?_ ?_
          · intro t ht; exact (hm_deriv t ht).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hm_deriv t ht).deriv]
            rw [interior_Icc] at ht
            have hge : 1 ≤ t ^ (p - 1) := by
              calc
                (1 : ℝ) = t ^ (0 : ℝ) := (Real.rpow_zero t).symm
                _ ≤ t ^ (p - 1) :=
                    Real.rpow_le_rpow_of_exponent_ge ht.1 (le_of_lt ht.2) (by linarith)
            nlinarith
        have hm_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, m t ≤ 0 := by
          intro t ht
          have hle := hm_mono ht (Set.right_mem_Icc.mpr (by norm_num)) ht.2
          dsimp only [m] at hle
          rw [Real.one_rpow] at hle
          linarith
        let k : ℝ → ℝ := fun t => 2 * Gp p t - (1 + p) * (1 - t) ^ 2
        have hk_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
            HasDerivAt k ((2 * (1 + p) / p) * m t) t := by
          intro t ht
          rw [interior_Icc] at ht
          have htne : t ≠ 0 := ne_of_gt ht.1
          have h1 : HasDerivAt (fun s : ℝ => s ^ (1 + p)) ((1 + p) * t ^ ((1 + p) - 1)) t :=
            Real.hasDerivAt_rpow_const (p := 1 + p) (Or.inl htne)
          have h2 : HasDerivAt (fun s : ℝ => 1 - (1 + 1 / p) * s) (0 - (1 + 1 / p) * 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (1 + 1 / p))
          have hG : HasDerivAt (fun s : ℝ => Gp p s)
              (-(1 + 1 / p) + (1 + p) * t ^ p / p) t := by
            have h3 : HasDerivAt (fun s : ℝ => Gp p s)
                ((0 - (1 + 1 / p) * 1) + (1 + p) * t ^ ((1 + p) - 1) / p) t :=
              h2.add (h1.div_const p)
            have hexp : (1 + p) - 1 = p := by ring
            have heq : (0 - (1 + 1 / p) * 1) + (1 + p) * t ^ ((1 + p) - 1) / p =
                -(1 + 1 / p) + (1 + p) * t ^ p / p := by
              rw [hexp]; ring
            rwa [heq] at h3
          have hsq : HasDerivAt (fun s : ℝ => (1 - s) * (1 - s))
              ((-1) * (1 - t) + (1 - t) * (-1)) t := by
            have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
              have h0 : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
                (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
              have heq : (0 : ℝ) - 1 = -1 := by ring
              rwa [heq] at h0
            exact hlin.mul hlin
          have hk' : HasDerivAt (fun s : ℝ => 2 * Gp p s - (1 + p) * ((1 - s) * (1 - s)))
              (2 * (-(1 + 1 / p) + (1 + p) * t ^ p / p) -
                (1 + p) * ((-1) * (1 - t) + (1 - t) * (-1))) t :=
            (hG.const_mul 2).sub (hsq.const_mul (1 + p))
          have hfun : k = fun s : ℝ => 2 * Gp p s - (1 + p) * ((1 - s) * (1 - s)) := by
            funext s; dsimp only [k]; rw [sq]
          rw [hfun]
          have hmul : (1 + 1 / p) * p = 1 + p := by
            calc
              (1 + 1 / p) * p = p + 1 / p * p := by ring
              _ = p + 1 := by rw [div_mul_cancel₀ _ hpne]
              _ = 1 + p := by ring
          have heq : 2 * (-(1 + 1 / p) + (1 + p) * t ^ p / p) -
              (1 + p) * ((-1) * (1 - t) + (1 - t) * (-1)) =
              (2 * (1 + p) / p) * m t := by
            dsimp only [m]
            apply mul_right_cancel₀ hpne
            have hc1 : (1 + p) * t ^ p / p * p = (1 + p) * t ^ p := div_mul_cancel₀ _ hpne
            have hc2 : 2 * (1 + p) / p * p = 2 * (1 + p) := div_mul_cancel₀ _ hpne
            calc
              (2 * (-(1 + 1 / p) + (1 + p) * t ^ p / p) -
                  (1 + p) * ((-1) * (1 - t) + (1 - t) * (-1))) * p
                  = -2 * ((1 + 1 / p) * p) + 2 * ((1 + p) * t ^ p / p * p) +
                      2 * (1 + p) * p * (1 - t) := by ring
              _ = -2 * (1 + p) + 2 * ((1 + p) * t ^ p) + 2 * (1 + p) * p * (1 - t) := by
                    rw [hmul, hc1]
              _ = 2 * (1 + p) * (t ^ p - 1 + p * (1 - t)) := by ring
              _ = (2 * (1 + p) / p * p) * (t ^ p - 1 + p * (1 - t)) := by rw [hc2]
              _ = 2 * (1 + p) / p * (t ^ p - 1 + p * (1 - t)) * p := by ring
          rwa [heq] at hk'
        have hk_cont : ContinuousOn k (Set.Icc 0 1) := by
          have hGp_cont : Continuous (fun s : ℝ => Gp p s) :=
            ((continuous_const.sub (continuous_const.mul continuous_id)).add
              ((continuous_id.rpow_const (fun _ => Or.inr (by linarith))).div_const p))
          exact ((continuous_const.mul hGp_cont).sub
            (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).continuousOn
        have hk_anti : AntitoneOn k (Set.Icc 0 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hk_cont ?_ ?_
          · intro t ht; exact (hk_deriv t ht).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hk_deriv t ht).deriv]
            have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
            exact mul_nonpos_of_nonneg_of_nonpos
              (div_nonneg (by linarith) (le_of_lt hp0)) (hm_nonpos t htIcc)
        have hk_ge : k 1 ≤ k x := hk_anti ⟨hx, hx1⟩ (Set.right_mem_Icc.mpr (by norm_num)) hx1
        have hk1 : k 1 = 0 := by
          dsimp only [k, Gp]
          rw [Real.one_rpow]
          ring
        rw [hk1] at hk_ge
        have hxp_ge : x ≤ x ^ p := by
          calc
            x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
            _ ≤ x ^ p := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hp1
        have hxp_le : x ^ p ≤ 1 := by
          calc
            x ^ p ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (le_of_lt hp0)
            _ = 1 := Real.rpow_zero x
        have hsq_le : (1 - x ^ p) ^ 2 ≤ (1 - x) ^ 2 := by
          nlinarith
        have h1p : (1 - x) ^ 2 ≤ (1 + p) * (1 - x) ^ 2 := by
          nlinarith [sq_nonneg (1 - x)]
        dsimp only [k] at hk_ge
        linarith
      · -- Case x ≥ 1: h(t) = 2 G_p(t) - (1 - t^p)² is monotone increasing on [1, ∞)
        have hxge : 1 ≤ x := le_of_not_ge hx1
        let h : ℝ → ℝ := fun t => 2 * Gp p t - (1 - t ^ p) ^ 2
        have hh_deriv : ∀ t ∈ interior (Set.Ici (1 : ℝ)),
            HasDerivAt h (2 * ((1 + p) / p - p * t ^ (p - 1)) * (t ^ p - 1)) t := by
          intro t ht
          rw [interior_Ici] at ht
          have htne : t ≠ 0 := ne_of_gt (lt_trans (by norm_num) ht)
          have h1 : HasDerivAt (fun s : ℝ => s ^ (1 + p)) ((1 + p) * t ^ ((1 + p) - 1)) t :=
            Real.hasDerivAt_rpow_const (p := 1 + p) (Or.inl htne)
          have h2 : HasDerivAt (fun s : ℝ => 1 - (1 + 1 / p) * s) (0 - (1 + 1 / p) * 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (1 + 1 / p))
          have hG : HasDerivAt (fun s : ℝ => Gp p s)
              (-(1 + 1 / p) + (1 + p) * t ^ p / p) t := by
            have h3 : HasDerivAt (fun s : ℝ => Gp p s)
                ((0 - (1 + 1 / p) * 1) + (1 + p) * t ^ ((1 + p) - 1) / p) t :=
              h2.add (h1.div_const p)
            have hexp : (1 + p) - 1 = p := by ring
            have heq : (0 - (1 + 1 / p) * 1) + (1 + p) * t ^ ((1 + p) - 1) / p =
                -(1 + 1 / p) + (1 + p) * t ^ p / p := by
              rw [hexp]; ring
            rwa [heq] at h3
          have hrp : HasDerivAt (fun s : ℝ => 1 - s ^ p) (-(p * t ^ (p - 1))) t := by
            have h0 : HasDerivAt (fun s : ℝ => 1 - s ^ p) (0 - p * t ^ (p - 1)) t :=
              (hasDerivAt_const t (1 : ℝ)).sub
                (Real.hasDerivAt_rpow_const (p := p) (Or.inl htne))
            have heq : (0 : ℝ) - p * t ^ (p - 1) = -(p * t ^ (p - 1)) := by ring
            rwa [heq] at h0
          have hsq : HasDerivAt (fun s : ℝ => (1 - s ^ p) * (1 - s ^ p))
              ((-(p * t ^ (p - 1))) * (1 - t ^ p) + (1 - t ^ p) * (-(p * t ^ (p - 1)))) t :=
            hrp.mul hrp
          have hh' : HasDerivAt (fun s : ℝ => 2 * Gp p s - (1 - s ^ p) * (1 - s ^ p))
              (2 * (-(1 + 1 / p) + (1 + p) * t ^ p / p) -
                ((-(p * t ^ (p - 1))) * (1 - t ^ p) + (1 - t ^ p) * (-(p * t ^ (p - 1))))) t :=
            (hG.const_mul 2).sub hsq
          have hfun : h = fun s : ℝ => 2 * Gp p s - (1 - s ^ p) * (1 - s ^ p) := by
            funext s; dsimp only [h]; rw [sq]
          rw [hfun]
          have hmul : (1 + 1 / p) * p = 1 + p := by
            calc
              (1 + 1 / p) * p = p + 1 / p * p := by ring
              _ = p + 1 := by rw [div_mul_cancel₀ _ hpne]
              _ = 1 + p := by ring
          have heq :
              2 * (-(1 + 1 / p) + (1 + p) * t ^ p / p) -
                ((-(p * t ^ (p - 1))) * (1 - t ^ p) + (1 - t ^ p) * (-(p * t ^ (p - 1)))) =
              2 * ((1 + p) / p - p * t ^ (p - 1)) * (t ^ p - 1) := by
            symm
            apply mul_right_cancel₀ hpne
            have hc1 : (1 + p) / p * p = 1 + p := div_mul_cancel₀ _ hpne
            have hc2 : (1 + p) * t ^ p / p * p = (1 + p) * t ^ p := div_mul_cancel₀ _ hpne
            calc
              2 * ((1 + p) / p - p * t ^ (p - 1)) * (t ^ p - 1) * p
                  = 2 * ((1 + p) / p * p) * (t ^ p - 1) -
                      2 * p * t ^ (p - 1) * (t ^ p - 1) * p := by ring
              _ = 2 * (1 + p) * (t ^ p - 1) - 2 * p * t ^ (p - 1) * (t ^ p - 1) * p := by rw [hc1]
              _ = -2 * (1 + p) + 2 * ((1 + p) * t ^ p) -
                    2 * p * t ^ (p - 1) * (t ^ p - 1) * p := by ring
              _ = -2 * ((1 + 1 / p) * p) + 2 * ((1 + p) * t ^ p / p * p) -
                    ((-(p * t ^ (p - 1))) * (1 - t ^ p) + (1 - t ^ p) * (-(p * t ^ (p - 1)))) * p := by
                    rw [hmul, hc2]; ring
              _ = (2 * (-(1 + 1 / p) + (1 + p) * t ^ p / p) -
                    ((-(p * t ^ (p - 1))) * (1 - t ^ p) + (1 - t ^ p) * (-(p * t ^ (p - 1))))) * p := by
                    ring
          rwa [heq] at hh'
        have hh_cont : ContinuousOn h (Set.Ici 1) := by
          have hGp_cont : Continuous (fun s : ℝ => Gp p s) :=
            ((continuous_const.sub (continuous_const.mul continuous_id)).add
              ((continuous_id.rpow_const (fun _ => Or.inr (by linarith))).div_const p))
          have htp_cont : Continuous (fun s : ℝ => (1 - s ^ p) ^ 2) :=
            (continuous_const.sub (continuous_id.rpow_const (fun _ => Or.inr (le_of_lt hp0)))).pow 2
          exact ((continuous_const.mul hGp_cont).sub htp_cont).continuousOn
        have hh_mono : MonotoneOn h (Set.Ici 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hh_cont ?_ ?_
          · intro t ht; exact (hh_deriv t ht).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hh_deriv t ht).deriv]
            rw [interior_Ici] at ht
            have h1 : 0 ≤ t ^ p - 1 := by
              have hle : (1 : ℝ) ≤ t ^ p := by
                calc
                  (1 : ℝ) = t ^ (0 : ℝ) := (Real.rpow_zero t).symm
                  _ ≤ t ^ p := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (le_of_lt hp0)
              linarith
            have h2 : t ^ (p - 1) ≤ 1 := by
              calc
                t ^ (p - 1) ≤ t ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)
                _ = 1 := Real.rpow_zero t
            have h3 : p * t ^ (p - 1) ≤ (1 + p) / p := by
              have ha : p * t ^ (p - 1) ≤ p := by nlinarith
              have hb : p ≤ (1 + p) / p := by
                rw [le_div_iff₀ hp0]
                nlinarith
              linarith
            exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h1
        have hh_ge : h 1 ≤ h x := hh_mono Set.self_mem_Ici hxge hxge
        have hh1 : h 1 = 0 := by
          dsimp only [h, Gp]
          rw [Real.one_rpow, Real.one_rpow]
          ring
        rw [hh1] at hh_ge
        dsimp only [h] at hh_ge
        linarith
  exact ⟨hmain, by nlinarith [sq_nonneg (1 - x ^ p)]⟩

end GeneralGpInequality

section PositiveOperatorBounds

lemma one_sub_sq_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ 2 ≤ 1 - t := by
  nlinarith

lemma one_sub_sq_le_half_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ 2 ≤ 1 - (t + t ^ 2) / 2 := by
  nlinarith

lemma one_sub_sq_le_two_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ^ 2 ≤ 2 * (1 - t) := by
  have _ := ht0
  nlinarith

lemma mul_exp_neg_two_le_one_sub_exp {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (-2 * x) ≤ 1 - Real.exp (-x) := by
  have h1 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have h2 : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-x)))
    have he : (Real.exp x - 1) * Real.exp (-x) = 1 - Real.exp (-x) := by
      rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have h3 : Real.exp (-2 * x) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (by linarith)
  have h4 : x * Real.exp (-2 * x) ≤ x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left h3 hx
  linarith

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Taylor remainder bound `e^{θr} ≤ 1 + θr + (e/2) θ²` for `|r| ≤ 1`, `0 ≤ θ ≤ 1` (Lemma 6.2). -/
theorem exp_taylor_bound {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : |r| ≤ 1) :
    Real.exp (θ * r) ≤ 1 + θ * r + (Real.exp 1 / 2) * θ ^ 2 := by
  have hmain : ∀ y : ℝ, y ≤ 1 → Real.exp y ≤ 1 + y + (Real.exp 1 / 2) * y ^ 2 := by
    intro y hy
    let g : ℝ → ℝ := fun t => 1 + t + (Real.exp 1 / 2) * (t * t) - Real.exp t
    let g' : ℝ → ℝ := fun t => 1 + Real.exp 1 * t - Real.exp t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => (Real.exp 1 / 2) * (s * s))
          ((Real.exp 1 / 2) * (1 * t + t * 1)) t :=
        ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (Real.exp 1 / 2)
      have h3 : HasDerivAt g ((0 + 1 + Real.exp 1 / 2 * (1 * t + t * 1)) - Real.exp t) t :=
        (h1.add h2).sub (Real.hasDerivAt_exp t)
      have heq : (0 + 1 + Real.exp 1 / 2 * (1 * t + t * 1)) - Real.exp t = g' t := by
        dsimp only [g']; ring
      rwa [heq] at h3
    have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (Real.exp 1 - Real.exp t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 + Real.exp 1 * s) (0 + Real.exp 1 * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (Real.exp 1))
      have h2 : HasDerivAt g' ((0 + Real.exp 1 * 1) - Real.exp t) t :=
        h1.sub (Real.hasDerivAt_exp t)
      have heq : (0 + Real.exp 1 * 1) - Real.exp t = Real.exp 1 - Real.exp t := by ring
      rwa [heq] at h2
    have hg'_mono : MonotoneOn g' (Set.Iic 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic 1) ?_ ?_ ?_
      · exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
          Real.continuous_exp).continuousOn
      · intro t _; exact (hg'_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg'_deriv t).deriv]
        rw [interior_Iic] at ht
        linarith [Real.exp_le_exp.mpr (le_of_lt ht)]
    have hg'_zero : g' 0 = 0 := by dsimp only [g']; rw [Real.exp_zero]; ring
    have hg_cont : Continuous g :=
      (((continuous_const.add continuous_id).add
        (continuous_const.mul (continuous_id.mul continuous_id))).sub Real.continuous_exp)
    have hg_nonneg : 0 ≤ g y := by
      by_cases hy0 : y ≤ 0
      · have hg_anti : AntitoneOn g (Set.Iic 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hg_cont.continuousOn ?_ ?_
          · intro t _; exact (hg_deriv t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hg_deriv t).deriv]
            rw [interior_Iic] at ht
            have ht1 : t ≤ 1 := by linarith [Set.mem_Iio.mp ht]
            have hle := hg'_mono ht1 (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt ht)
            linarith
        have hle := hg_anti hy0 Set.self_mem_Iic hy0
        dsimp only [g] at hle ⊢
        rw [Real.exp_zero] at hle
        linarith
      · have hypos : 0 ≤ y := le_of_not_ge hy0
        have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont.continuousOn ?_ ?_
          · intro t _; exact (hg_deriv t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hg_deriv t).deriv]
            rw [interior_Icc] at ht
            have hle := hg'_mono (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt ht.2) (le_of_lt ht.1)
            linarith
        have hle := hg_mono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hypos, hy⟩ hypos
        dsimp only [g] at hle ⊢
        rw [Real.exp_zero] at hle
        linarith
    dsimp only [g] at hg_nonneg
    have hsq : y * y = y ^ 2 := (sq y).symm
    rw [hsq] at hg_nonneg
    linarith
  have hy1 : θ * r ≤ 1 := by
    have hr1 : r ≤ 1 := (abs_le.mp hr).2
    nlinarith
  have h1 := hmain (θ * r) hy1
  have hr2 : r ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg r]
  have hsq : (θ * r) ^ 2 ≤ θ ^ 2 := by
    have heq : (θ * r) ^ 2 = θ ^ 2 * r ^ 2 := by ring
    rw [heq]
    nlinarith [sq_nonneg θ]
  have hepos : 0 ≤ Real.exp 1 / 2 := by linarith [Real.exp_pos 1]
  nlinarith

lemma six_add_two_sqrt_two_lt_ten : 6 + 2 * Real.sqrt 2 < 10 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Quadratic tilt completion bound of Lemma 6.2 (lines 487--488):
`1 - d + 10 θ √d + (e/2) θ² ≤ 1 + (25 + e/2) θ² ≤ e^{32 θ²}` for `d ≥ 0`. -/
theorem tilt_quadratic_bound {d θ : ℝ} (hd : 0 ≤ d) :
    1 - d + 10 * θ * Real.sqrt d + (Real.exp 1 / 2) * θ ^ 2 ≤
      1 + (25 + Real.exp 1 / 2) * θ ^ 2 ∧
    1 + (25 + Real.exp 1 / 2) * θ ^ 2 ≤ Real.exp (32 * θ ^ 2) := by
  constructor
  · have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
    have hnn : 0 ≤ (Real.sqrt d - 5 * θ) ^ 2 := sq_nonneg _
    nlinarith
  · have he4 : Real.exp 1 ≤ 4 := exp_one_le_four
    have h1 : 1 + (25 + Real.exp 1 / 2) * θ ^ 2 ≤ 1 + 32 * θ ^ 2 := by
      nlinarith [sq_nonneg θ]
    have h2 : 1 + 32 * θ ^ 2 ≤ Real.exp (32 * θ ^ 2) := by
      linarith [Real.add_one_le_exp (32 * θ ^ 2)]
    linarith

end PositiveOperatorBounds

section DoobTransformAndTilt

/-- Reversible Doob-`h` transform `R^g_{xy} = R_{xy} g_y / g_x` (`x ≠ y`) of Lemma 6.2. -/
noncomputable def doobTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (g : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y =>
    if x = y then
      -(∑ z : ι, if z ≠ x then R x z * (g z / g x) else 0)
    else
      R x y * (g y / g x)

/-- Reweighted stationary law `ν_x = μ_x g_x²` of Lemma 6.2. -/
def doobMeasure {ι : Type*} (μ g : ι → ℝ) (x : ι) : ℝ :=
  μ x * g x ^ 2

lemma doobMeasure_isProbVec {ι : Type*} [Fintype ι] {μ g : ι → ℝ}
    (hμ : IsProbVec μ) (hg : ∀ x, 0 < g x) (hnorm : piNormSq μ g = 1) :
    IsProbVec (doobMeasure μ g) := by
  constructor
  · intro x; exact mul_pos (hμ.1 x) (sq_pos_of_pos (hg x))
  · unfold doobMeasure
    have heq : (∑ x : ι, μ x * g x ^ 2) = piNormSq μ g := by
      unfold piNormSq piInner
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [heq, hnorm]

/-- The Doob-transformed generator `R^g` is genuinely `ν`-reversible (Lemma 6.2, line 461). -/
theorem doobTransform_isReversible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ g : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsReversibleGenerator μ R) (hg : ∀ x, 0 < g x) :
    IsReversibleGenerator (doobMeasure μ g) (doobTransform R g) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    unfold doobTransform
    simp only [Matrix.of_apply, hxy, ite_false]
    exact mul_nonneg (hR.1.1 x y hxy) (le_of_lt (div_pos (hg y) (hg x)))
  · intro x
    unfold doobTransform
    simp only [Matrix.of_apply]
    have hsplit :
        ∀ y : ι,
          (if x = y then -(∑ z : ι, if z ≠ x then R x z * (g z / g x) else 0)
            else R x y * (g y / g x)) =
          (if x = y then -(∑ z : ι, if z ≠ x then R x z * (g z / g x) else 0) else 0) +
            (if y ≠ x then R x y * (g y / g x) else 0) := by
      intro y
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  · intro x y
    unfold doobMeasure doobTransform
    simp only [Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ite_false]
      have hgx : g x ≠ 0 := ne_of_gt (hg x)
      have hgy : g y ≠ 0 := ne_of_gt (hg y)
      have hc1 : g x ^ 2 * (g y / g x) = g x * g y := by
        calc
          g x ^ 2 * (g y / g x) = g x * (g y / g x * g x) := by ring
          _ = g x * g y := by rw [div_mul_cancel₀ _ hgx]
      have hc2 : g y ^ 2 * (g x / g y) = g x * g y := by
        calc
          g y ^ 2 * (g x / g y) = g y * (g x / g y * g y) := by ring
          _ = g x * g y := by rw [div_mul_cancel₀ _ hgy]; ring
      calc
        μ x * g x ^ 2 * (R x y * (g y / g x))
            = (μ x * R x y) * (g x ^ 2 * (g y / g x)) := by ring
        _ = (μ y * R y x) * (g x * g y) := by rw [hR.2 x y, hc1]
        _ = (μ y * R y x) * (g y ^ 2 * (g x / g y)) := by rw [hc2]
        _ = μ y * g y ^ 2 * (R y x * (g x / g y)) := by ring

/-- Exact escape-rate difference identity of Lemma 6.2 (line 467):
`∑_x ν_x ∑_{y ≠ x} R_{xy} (1 - g_y / g_x) = ⟨g, -R g⟩_μ`. -/
theorem doob_escape_rate_eq_dirichlet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ g : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsRowGenerator R) (hg : ∀ x, g x ≠ 0) :
    (∑ x : ι, doobMeasure μ g x *
        ∑ y : ι, if y ≠ x then R x y * (1 - g y / g x) else 0) =
      dirichletForm μ R g g := by
  have hdrop : ∀ x : ι,
      (∑ y : ι, if y ≠ x then R x y * (1 - g y / g x) else 0) =
        ∑ y : ι, R x y * (1 - g y / g x) := by
    intro x
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hyx : y = x
    · subst hyx
      simp [div_self (hg y)]
    · simp [hyx]
  simp_rw [hdrop]
  unfold doobMeasure dirichletForm piInner
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hgx := hg x
  have hmul :
      μ x * g x ^ 2 * ∑ y : ι, R x y * (1 - g y / g x) =
        ∑ y : ι, (μ x * g x ^ 2 * R x y - μ x * g x * (R x y * g y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hc : g x ^ 2 * (g y / g x) = g x * g y := by
      calc
        g x ^ 2 * (g y / g x) = g x * (g y / g x * g x) := by ring
        _ = g x * g y := by rw [div_mul_cancel₀ _ hgx]
    calc
      μ x * g x ^ 2 * (R x y * (1 - g y / g x))
          = μ x * g x ^ 2 * R x y - μ x * R x y * (g x ^ 2 * (g y / g x)) := by ring
      _ = μ x * g x ^ 2 * R x y - μ x * g x * (R x y * g y) := by rw [hc]; ring
  rw [hmul, Finset.sum_sub_distrib, ← Finset.mul_sum, hR.2 x, mul_zero, zero_sub,
      ← Finset.mul_sum, mul_neg]

/-- Vanishing logarithmic jump-rate contribution under stationary reversible `R^g` (Lemma 6.2, line 466). -/
theorem doob_log_jump_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ g : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsReversibleGenerator μ R) (hg : ∀ x, 0 < g x) :
    (∑ x : ι, ∑ y : ι,
      if x ≠ y then doobMeasure μ g x * doobTransform R g x y * Real.log (g y / g x) else 0) = 0 := by
  have hrev := (doobTransform_isReversible hR hg).2
  set S := ∑ x : ι, ∑ y : ι,
      if x ≠ y then doobMeasure μ g x * doobTransform R g x y * Real.log (g y / g x) else 0
  have hneg : S = -S := by
    calc
      S = ∑ y : ι, ∑ x : ι,
            if x ≠ y then doobMeasure μ g x * doobTransform R g x y * Real.log (g y / g x) else 0 :=
          Finset.sum_comm
      _ = ∑ y : ι, ∑ x : ι,
            -(if y ≠ x then doobMeasure μ g y * doobTransform R g y x * Real.log (g x / g y) else 0) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases hxy : x = y
          · subst hxy; simp
          · have hyx : y ≠ x := Ne.symm hxy
            simp only [hxy, hyx, ne_eq, not_false_eq_true, ite_true]
            rw [hrev x y, Real.log_div (ne_of_gt (hg y)) (ne_of_gt (hg x)),
                Real.log_div (ne_of_gt (hg x)) (ne_of_gt (hg y))]
            ring
      _ = -S := by
          simp only [Finset.sum_neg_distrib]
          rfl
  linarith

/-- Endpoint weight-change Cauchy--Schwarz bound of Lemma 6.2 (lines 471--472):
for symmetric nonnegative pair weights `J x y = J y x` with marginals `∑ y, J x y = μ x` and
unit `L²(μ)` function `g`,
`∑_{x,y} J x y |g x| |g y - g x| ≤ √(2 (1 - ∑_{x,y} J x y g x g y))`. -/
theorem endpoint_weight_change_le {ι : Type*} [Fintype ι]
    {μ g : ι → ℝ} {J : ι → ι → ℝ}
    (hJ_nn : ∀ x y, 0 ≤ J x y)
    (hJ_symm : ∀ x y, J x y = J y x)
    (hJ_row : ∀ x, ∑ y, J x y = μ x)
    (hnorm : ∑ x : ι, μ x * g x ^ 2 = 1) :
    (∑ x : ι, ∑ y : ι, J x y * |g x| * |g y - g x|) ^ 2 ≤
      2 * (1 - ∑ x : ι, ∑ y : ι, J x y * g x * g y) := by
  let w : ι × ι → ℝ := fun p => J p.1 p.2
  let f1 : ι × ι → ℝ := fun p => |g p.1|
  let f2 : ι × ι → ℝ := fun p => |g p.2 - g p.1|
  have hw : ∀ p : ι × ι, 0 ≤ w p := fun p => hJ_nn p.1 p.2
  have hcs := piInner_cauchy_schwarz hw f1 f2
  have hinner : piInner w f1 f2 = ∑ x : ι, ∑ y : ι, J x y * |g x| * |g y - g x| := by
    unfold piInner
    exact Fintype.sum_prod_type _
  have hn1 : piNormSq w f1 = 1 := by
    unfold piNormSq piInner
    rw [Fintype.sum_prod_type]
    calc
      ∑ x : ι, ∑ y : ι, J x y * |g x| * |g x|
          = ∑ x : ι, (∑ y : ι, J x y) * g x ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hsq : |g x| * |g x| = g x ^ 2 := by rw [← sq, sq_abs]
              calc
                J x y * |g x| * |g x| = J x y * (|g x| * |g x|) := by ring
                _ = J x y * g x ^ 2 := by rw [hsq]
      _ = ∑ x : ι, μ x * g x ^ 2 := Finset.sum_congr rfl fun x _ => by rw [hJ_row x]
      _ = 1 := hnorm
  have hn2 : piNormSq w f2 = 2 * (1 - ∑ x : ι, ∑ y : ι, J x y * g x * g y) := by
    have hdir := finiteLag_dirichlet_eq_half_sum μ J id hJ_symm hJ_row g g
    have hnorm' : (∑ x : ι, μ x * g x * g x) = 1 := by
      rw [← hnorm]; refine Finset.sum_congr rfl fun x _ => by ring
    dsimp only [id] at hdir
    rw [hnorm'] at hdir
    unfold piNormSq piInner
    rw [Fintype.sum_prod_type]
    have hsum_eq :
        (∑ x : ι, ∑ y : ι, J x y * |g y - g x| * |g y - g x|) =
          ∑ x : ι, ∑ y : ι, J x y * (g x - g y) * (g x - g y) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hsq : |g y - g x| * |g y - g x| = (g x - g y) * (g x - g y) := by
        rw [← sq, sq_abs]; ring
      calc
        J x y * |g y - g x| * |g y - g x| = J x y * (|g y - g x| * |g y - g x|) := by ring
        _ = J x y * ((g x - g y) * (g x - g y)) := by rw [hsq]
        _ = J x y * (g x - g y) * (g x - g y) := by ring
    rw [hsum_eq]
    linarith
  rw [hinner, hn1, hn2, one_mul] at hcs
  exact hcs

/-- Quadratic tilted-transfer bound of Lemma 6.2 (lines 484--490):
for nonnegative unit `h`, `d = 1 - ⟨h, K h⟩_μ ≥ 0`, `⟨h, A h⟩_μ ≤ 10 √d`, and
entrywise `T_θ ≤ K + θ A + (e/2) θ² K`, one has `⟨h, T_θ h⟩_μ ≤ e^{32 θ²}`. -/
theorem tilted_transfer_quadratic_bound {ι : Type*} [Fintype ι]
    {μ h : ι → ℝ} {K A Tθ : Matrix ι ι ℝ} {θ : ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hh : ∀ x, 0 ≤ h x)
    (hθ : 0 ≤ θ)
    (hK_le_one : piInner μ h (K.mulVec h) ≤ 1)
    (hA_bound : piInner μ h (A.mulVec h) ≤ 10 * Real.sqrt (1 - piInner μ h (K.mulVec h)))
    (hT_le : ∀ x y, Tθ x y ≤ K x y + θ * A x y + (Real.exp 1 / 2) * θ ^ 2 * K x y) :
    piInner μ h (Tθ.mulVec h) ≤ Real.exp (32 * θ ^ 2) := by
  set d := 1 - piInner μ h (K.mulVec h)
  have hd : 0 ≤ d := sub_nonneg.mpr hK_le_one
  have hstep1 :
      piInner μ h (Tθ.mulVec h) ≤
        piInner μ h (K.mulVec h) + θ * piInner μ h (A.mulVec h) +
          (Real.exp 1 / 2) * θ ^ 2 * piInner μ h (K.mulVec h) := by
    have hL :
        piInner μ h (Tθ.mulVec h) = ∑ x : ι, ∑ y : ι, μ x * h x * h y * Tθ x y := by
      unfold piInner
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hR :
        piInner μ h (K.mulVec h) + θ * piInner μ h (A.mulVec h) +
            (Real.exp 1 / 2) * θ ^ 2 * piInner μ h (K.mulVec h) =
          ∑ x : ι, ∑ y : ι,
            μ x * h x * h y * (K x y + θ * A x y + (Real.exp 1 / 2) * θ ^ 2 * K x y) := by
      unfold piInner
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hL, hR]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left (hT_le x y)
      (mul_nonneg (mul_nonneg (hμ x) (hh x)) (hh y))
  have hstep2 :
      piInner μ h (K.mulVec h) + θ * piInner μ h (A.mulVec h) +
        (Real.exp 1 / 2) * θ ^ 2 * piInner μ h (K.mulVec h) ≤
      1 - d + 10 * θ * Real.sqrt d + (Real.exp 1 / 2) * θ ^ 2 := by
    have hK_eq : piInner μ h (K.mulVec h) = 1 - d := by dsimp only [d]; ring
    have hA' : θ * piInner μ h (A.mulVec h) ≤ 10 * θ * Real.sqrt d := by
      have hm := mul_le_mul_of_nonneg_left hA_bound hθ
      linarith
    have he_nn : 0 ≤ (Real.exp 1 / 2) * θ ^ 2 :=
      mul_nonneg (div_nonneg (le_of_lt (Real.exp_pos 1)) (by norm_num)) (sq_nonneg θ)
    have hK_term : (Real.exp 1 / 2) * θ ^ 2 * piInner μ h (K.mulVec h) ≤
        (Real.exp 1 / 2) * θ ^ 2 := by nlinarith
    linarith
  have hstep3 := tilt_quadratic_bound (θ := θ) hd
  linarith [hstep3.1, hstep3.2]

end DoobTransformAndTilt

end NonnormalObservationCost
