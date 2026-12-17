import NonnormalObservationCost.FourState
import NonnormalObservationCost.AnalyticBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Symmetric two-lag scores, Lemma 6.1, fixed-horizon test bounds, and Section 9 two-gap scores

This module formalizes Section 6 (Eqs. (5)--(6), Lemma 6.1 `lem:scoremeans`, and the
fixed-horizon test algebra of Section 6.1) together with the general `(τ, τ + s)` two-gap
score nonpositivity of Section 9 (Theorem 9.1(ii)):

* `ReversibleSpectralModel`: finite stationary reversible hidden Markov model in spectral form
  (arbitrary finite hidden state space, arbitrary nonnegative relaxation rates, arbitrary
  deterministic label map, and arbitrary stationary label marginal);
* `score1`, `score2` (Eq. (5)): the explicit symmetric two-lag scores for `Q₄`;
* `score_fair_mean_identity`: exact expansion of the fair-lag stationary mean;
* `score_null_mean_nonpos` (Lemma 6.1, null half): nonpositivity of the fair-lag mean under
  every `ReversibleSpectralModel (Fin 4)`;
* `score_Q4_mean_ge_half_delta` (Lemma 6.1, target half): lower bound `≥ Δ / 2` under `Q₄`
  for all sufficiently large `τ`;
* `score_margin_upper_bound` (Eq. (6)): `M_τ ≤ C_b τ⁻¹ e^{bτ}` and `d_τ ≥ c_b τ e^{-bτ}`;
* `fixed_horizon_chernoff_le_alpha`, `fixed_horizon_chebyshev_le_alpha`, and
  `fixed_horizon_cost_exponent_bound`: the Section 6.1 error and cost-exponent calculations;
* `twoGap_score_null_mean_nonpos`: universal hidden-null nonpositivity for the general
  `(τ, τ + s)` scores of Theorem 9.1(ii) on arbitrary `Fin n`.
-/

namespace NonnormalObservationCost

section HiddenSpectralModel

/-- Finite stationary reversible hidden Markov model observed through a deterministic label map
`ℓ : State → α`, represented via the finite spectral expansion of its reversible generator `-H`. -/
structure ReversibleSpectralModel (α : Type*) where
  State : Type
  [fintypeState : Fintype State]
  Mode : Type
  [fintypeMode : Fintype Mode]
  μ : State → ℝ
  ℓ : State → α
  rate : Mode → ℝ
  basis : Mode → State → ℝ
  hμ_nonneg : ∀ x, 0 ≤ μ x
  hμ_sum : ∑ x, μ x = 1
  hrate_nonneg : ∀ m, 0 ≤ rate m
  hcomplete : ∀ f : State → ℝ, piNormSq μ f = ∑ m, (piInner μ (basis m) f) ^ 2
  hpair_nonneg : ∀ t, 0 ≤ t → ∀ x y,
    0 ≤ μ x * μ y * ∑ m, Real.exp (-t * rate m) * basis m x * basis m y
  hpair_row : ∀ t, 0 ≤ t → ∀ x,
    (∑ y, μ x * μ y * ∑ m, Real.exp (-t * rate m) * basis m x * basis m y) = μ x

attribute [instance] ReversibleSpectralModel.fintypeState ReversibleSpectralModel.fintypeMode

/-- Lift of a label observable `a : α → ℝ` to the hidden state space. -/
def ReversibleSpectralModel.lift {α : Type*} (M : ReversibleSpectralModel α) (a : α → ℝ) :
    M.State → ℝ :=
  fun x => a (M.ℓ x)

/-- Spectral coefficient `⟨e_m, V a⟩_μ` of a lifted label observable. -/
def ReversibleSpectralModel.coeff {α : Type*} (M : ReversibleSpectralModel α)
    (a : α → ℝ) (m : M.Mode) : ℝ :=
  piInner M.μ (M.basis m) (M.lift a)

/-- Hidden stationary transition-pair kernel `J_M(t)_{xy} = μ_x P_M(t)_{xy}`. -/
noncomputable def ReversibleSpectralModel.pairKernel {α : Type*} (M : ReversibleSpectralModel α)
    (t : ℝ) (x y : M.State) : ℝ :=
  M.μ x * M.μ y * ∑ m : M.Mode, Real.exp (-t * M.rate m) * M.basis m x * M.basis m y

/-- Stationary expectation of a two-point label score `S : α → α → ℝ` at lag `t`. -/
noncomputable def ReversibleSpectralModel.lagMean {α : Type*} (M : ReversibleSpectralModel α)
    (t : ℝ) (S : α → α → ℝ) : ℝ :=
  ∑ x : M.State, ∑ y : M.State, M.pairKernel t x y * S (M.ℓ x) (M.ℓ y)

lemma ReversibleSpectralModel.pairKernel_symm {α : Type*} (M : ReversibleSpectralModel α)
    (t : ℝ) (x y : M.State) :
    M.pairKernel t x y = M.pairKernel t y x := by
  unfold ReversibleSpectralModel.pairKernel
  have hsum :
      (∑ m : M.Mode, Real.exp (-t * M.rate m) * M.basis m x * M.basis m y) =
        ∑ m : M.Mode, Real.exp (-t * M.rate m) * M.basis m y * M.basis m x :=
    Finset.sum_congr rfl fun m _ => by ring
  rw [hsum]
  ring

lemma ReversibleSpectralModel.pairKernel_col {α : Type*} (M : ReversibleSpectralModel α)
    {t : ℝ} (ht : 0 ≤ t) (y : M.State) :
    ∑ x : M.State, M.pairKernel t x y = M.μ y := by
  have h : (∑ x : M.State, M.pairKernel t x y) = ∑ x : M.State, M.pairKernel t y x :=
    Finset.sum_congr rfl fun x _ => M.pairKernel_symm t x y
  rw [h]
  exact M.hpair_row t ht y

/-- Parseval identity for inner products of two lifted functions (by polarization of `hcomplete`). -/
lemma ReversibleSpectralModel.parseval_inner {α : Type*} (M : ReversibleSpectralModel α)
    (a c : α → ℝ) :
    piInner M.μ (M.lift a) (M.lift c) = ∑ m : M.Mode, M.coeff a m * M.coeff c m := by
  have hplus := M.hcomplete (fun x => M.lift a x + M.lift c x)
  have hminus := M.hcomplete (fun x => M.lift a x - M.lift c x)
  have hL :
      piNormSq M.μ (fun x => M.lift a x + M.lift c x) -
          piNormSq M.μ (fun x => M.lift a x - M.lift c x) =
        4 * piInner M.μ (M.lift a) (M.lift c) := by
    unfold piNormSq
    rw [piInner_add_left, piInner_add_right, piInner_add_right,
        piInner_sub_left, piInner_sub_right, piInner_sub_right,
        piInner_comm M.μ (M.lift c) (M.lift a)]
    ring
  have hR :
      (∑ m : M.Mode, (piInner M.μ (M.basis m) (fun x => M.lift a x + M.lift c x)) ^ 2) -
          (∑ m : M.Mode, (piInner M.μ (M.basis m) (fun x => M.lift a x - M.lift c x)) ^ 2) =
        4 * ∑ m : M.Mode, M.coeff a m * M.coeff c m := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [piInner_add_right, piInner_sub_right]
    unfold ReversibleSpectralModel.coeff
    ring
  linarith

/-- Spectral expansion of lag-`t` covariance `∑_{x,y} J_M(t)_{xy} a(ℓ x) c(ℓ y)`. -/
lemma ReversibleSpectralModel.lag_cov_spectral {α : Type*} (M : ReversibleSpectralModel α)
    (t : ℝ) (a c : α → ℝ) :
    (∑ x : M.State, ∑ y : M.State, M.pairKernel t x y * a (M.ℓ x) * c (M.ℓ y)) =
      ∑ m : M.Mode, Real.exp (-t * M.rate m) * M.coeff a m * M.coeff c m := by
  have hL :
      (∑ x : M.State, ∑ y : M.State, M.pairKernel t x y * a (M.ℓ x) * c (M.ℓ y)) =
        ∑ x : M.State, ∑ y : M.State, ∑ m : M.Mode,
          Real.exp (-t * M.rate m) *
            (M.μ x * M.basis m x * a (M.ℓ x)) *
            (M.μ y * M.basis m y * c (M.ℓ y)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    unfold ReversibleSpectralModel.pairKernel
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hR :
      (∑ m : M.Mode, Real.exp (-t * M.rate m) * M.coeff a m * M.coeff c m) =
        ∑ m : M.Mode, ∑ x : M.State, ∑ y : M.State,
          Real.exp (-t * M.rate m) *
            (M.μ x * M.basis m x * a (M.ℓ x)) *
            (M.μ y * M.basis m y * c (M.ℓ y)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold ReversibleSpectralModel.coeff piInner ReversibleSpectralModel.lift
    calc
      Real.exp (-t * M.rate m) * (∑ x : M.State, M.μ x * M.basis m x * a (M.ℓ x)) *
          (∑ y : M.State, M.μ y * M.basis m y * c (M.ℓ y))
          = (∑ x : M.State, Real.exp (-t * M.rate m) * (M.μ x * M.basis m x * a (M.ℓ x))) *
              (∑ y : M.State, M.μ y * M.basis m y * c (M.ℓ y)) := by
              conv_lhs => arg 1; rw [Finset.mul_sum]
      _ = ∑ x : M.State, (Real.exp (-t * M.rate m) * (M.μ x * M.basis m x * a (M.ℓ x))) *
            (∑ y : M.State, M.μ y * M.basis m y * c (M.ℓ y)) := Finset.sum_mul _ _ _
      _ = ∑ x : M.State, ∑ y : M.State,
            Real.exp (-t * M.rate m) *
              (M.μ x * M.basis m x * a (M.ℓ x)) *
              (M.μ y * M.basis m y * c (M.ℓ y)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
  rw [hL, hR]
  calc
    ∑ x : M.State, ∑ y : M.State, ∑ m : M.Mode,
        Real.exp (-t * M.rate m) *
          (M.μ x * M.basis m x * a (M.ℓ x)) *
          (M.μ y * M.basis m y * c (M.ℓ y))
        = ∑ x : M.State, ∑ m : M.Mode, ∑ y : M.State,
            Real.exp (-t * M.rate m) *
              (M.μ x * M.basis m x * a (M.ℓ x)) *
              (M.μ y * M.basis m y * c (M.ℓ y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ m : M.Mode, ∑ x : M.State, ∑ y : M.State,
          Real.exp (-t * M.rate m) *
            (M.μ x * M.basis m x * a (M.ℓ x)) *
            (M.μ y * M.basis m y * c (M.ℓ y)) := Finset.sum_comm

/-- Pointwise certificate transferred to finite lag `s ≥ 0` on any hidden reversible model. -/
lemma ReversibleSpectralModel.certificate_lag_le {α : Type*} (M : ReversibleSpectralModel α)
    {w u ψ : α → ℝ}
    (hcert : ∀ i j : α, (w i - w j) ^ 2 ≤ (u i - u j) * (ψ i - ψ j))
    {s : ℝ} (hs : 0 ≤ s) :
    piNormSq M.μ (M.lift w) -
        (∑ m : M.Mode, Real.exp (-s * M.rate m) * (M.coeff w m) ^ 2) ≤
      ∑ m : M.Mode, (1 - Real.exp (-s * M.rate m)) * M.coeff ψ m * M.coeff u m := by
  have h1 := finiteLag_dirichlet_eq_half_sum M.μ (M.pairKernel s) M.ℓ
      (M.pairKernel_symm s) (M.hpair_row s hs) w w
  have h2 := finiteLag_dirichlet_eq_half_sum M.μ (M.pairKernel s) M.ℓ
      (M.pairKernel_symm s) (M.hpair_row s hs) ψ u
  have hle :
      (1 / 2 : ℝ) * ∑ x : M.State, ∑ y : M.State,
          M.pairKernel s x y * (w (M.ℓ x) - w (M.ℓ y)) * (w (M.ℓ x) - w (M.ℓ y)) ≤
        (1 / 2 : ℝ) * ∑ x : M.State, ∑ y : M.State,
          M.pairKernel s x y * (ψ (M.ℓ x) - ψ (M.ℓ y)) * (u (M.ℓ x) - u (M.ℓ y)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hnn : 0 ≤ M.pairKernel s x y := M.hpair_nonneg s hs x y
    have hc := hcert (M.ℓ x) (M.ℓ y)
    have hL : M.pairKernel s x y * (w (M.ℓ x) - w (M.ℓ y)) * (w (M.ℓ x) - w (M.ℓ y)) =
        M.pairKernel s x y * (w (M.ℓ x) - w (M.ℓ y)) ^ 2 := by ring
    have hR : M.pairKernel s x y * (ψ (M.ℓ x) - ψ (M.ℓ y)) * (u (M.ℓ x) - u (M.ℓ y)) =
        M.pairKernel s x y * ((u (M.ℓ x) - u (M.ℓ y)) * (ψ (M.ℓ x) - ψ (M.ℓ y))) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hc hnn
  have hcov_w :
      (∑ x : M.State, ∑ y : M.State, M.pairKernel s x y * w (M.ℓ x) * w (M.ℓ y)) =
        ∑ m : M.Mode, Real.exp (-s * M.rate m) * (M.coeff w m) ^ 2 := by
    rw [M.lag_cov_spectral s w w]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hcov_pu :
      (∑ x : M.State, M.μ x * ψ (M.ℓ x) * u (M.ℓ x)) -
          (∑ x : M.State, ∑ y : M.State, M.pairKernel s x y * ψ (M.ℓ x) * u (M.ℓ y)) =
        ∑ m : M.Mode, (1 - Real.exp (-s * M.rate m)) * M.coeff ψ m * M.coeff u m := by
    have hp : (∑ x : M.State, M.μ x * ψ (M.ℓ x) * u (M.ℓ x)) =
        ∑ m : M.Mode, M.coeff ψ m * M.coeff u m := M.parseval_inner ψ u
    rw [hp, M.lag_cov_spectral s ψ u, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hnw : (∑ x : M.State, M.μ x * w (M.ℓ x) * w (M.ℓ x)) = piNormSq M.μ (M.lift w) := rfl
  linarith

lemma ReversibleSpectralModel.lift_normSq_le_bound {α : Type*} (M : ReversibleSpectralModel α)
    {ψ : α → ℝ} {B : ℝ} (hψ : ∀ i, |ψ i| ≤ B) :
    piNormSq M.μ (M.lift ψ) ≤ B ^ 2 := by
  unfold piNormSq piInner ReversibleSpectralModel.lift
  calc
    ∑ x : M.State, M.μ x * ψ (M.ℓ x) * ψ (M.ℓ x)
        ≤ ∑ x : M.State, M.μ x * B ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hsq : ψ (M.ℓ x) * ψ (M.ℓ x) ≤ B ^ 2 := by
            have habs := hψ (M.ℓ x)
            have : |ψ (M.ℓ x)| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rw [sq_abs, sq] at this
            exact this
          have hrew : M.μ x * ψ (M.ℓ x) * ψ (M.ℓ x) = M.μ x * (ψ (M.ℓ x) * ψ (M.ℓ x)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hsq (M.hμ_nonneg x)
    _ = (∑ x : M.State, M.μ x) * B ^ 2 := by rw [← Finset.sum_mul]
    _ = B ^ 2 := by rw [M.hμ_sum, one_mul]

end HiddenSpectralModel

section FourStateScores

/-- Certificate vector `ψ` for the normalized `γ`-eigenvector `w4` of `B4` (Sections 5--6). -/
noncomputable def psi4 : Fin 4 → ℝ :=
  certificateVec u4 w4

/-- Exact `ℓ^∞` norm of a four-state vector. -/
noncomputable def supAbs4 (f : Fin 4 → ℝ) : ℝ :=
  max (max |f 0| |f 1|) (max |f 2| |f 3|)

lemma supAbs4_nonneg (f : Fin 4 → ℝ) : 0 ≤ supAbs4 f := by
  unfold supAbs4
  exact le_trans (abs_nonneg (f 0)) (le_trans (le_max_left _ _) (le_max_left _ _))

lemma abs_le_supAbs4 (f : Fin 4 → ℝ) (i : Fin 4) : |f i| ≤ supAbs4 f := by
  unfold supAbs4
  fin_cases i
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma psi4_pointwise (i j : Fin 4) :
    (w4 i - w4 j) ^ 2 ≤ (u4 i - u4 j) * (psi4 i - psi4 j) :=
  certificateVec_pointwise u4_strictMono w4 i j

lemma psi4_inner_u4 : piInner pi4 psi4 u4 = gamma4 := by
  have h := certificateVec_inner_u (lam := 1) pi4_isProbVec u4_strictMono u4_mean_zero
      (by norm_num) w4
  rw [one_mul, completionGenerator_eq_B4, B4_restricted_gap_eq_gamma4.2, w4_spec.2.1, mul_one] at h
  exact h

/-- Auxiliary lag `s(b) = (b - γ) / b²` of Section 6. -/
noncomputable def scoreAuxLag (b : ℝ) : ℝ :=
  (b - gamma4) / b ^ 2

/-- Positive score gap `Δ(b) = 1 - e^{-bs} - γ (1 - e^{-s})` of Section 6. -/
noncomputable def scoreDelta (b : ℝ) : ℝ :=
  1 - Real.exp (-b * scoreAuxLag b) - gamma4 * (1 - Real.exp (-scoreAuxLag b))

/-- Constant `Z(b) = e^{-s} ‖ψ‖_∞` of Section 6. -/
noncomputable def scoreZ (b : ℝ) : ℝ :=
  Real.exp (-scoreAuxLag b) * supAbs4 psi4

/-- Penalty weight `κ(b) = Z(b)² / Δ(b)` of Section 6. -/
noncomputable def scoreKappa (b : ℝ) : ℝ :=
  scoreZ b ^ 2 / scoreDelta b

/-- Diagonal coefficient `φ_τ(i)` of Eq. (5). -/
noncomputable def scorePhi (b τ : ℝ) (i : Fin 4) : ℝ :=
  let s := scoreAuxLag b
  let p := s / τ
  let Aτ := 1 - (1 - p) * Real.exp (-b * s)
  let c := 1 - Real.exp (-s)
  Aτ * w4 i ^ 2 - c * psi4 i * u4 i - scoreKappa b * u4 i ^ 2 - scoreDelta b / 4

/-- Symmetric lag-`τ` score `ℓ₁(i, j)` of Eq. (5). -/
noncomputable def score1 (b τ : ℝ) (i j : Fin 4) : ℝ :=
  let s := scoreAuxLag b
  let Lτ := (s / τ) * Real.exp (b * (τ - s))
  (1 / 2 : ℝ) * (scorePhi b τ i + scorePhi b τ j) -
    2 * Lτ * w4 i * w4 j + 4 * scoreKappa b * Real.exp τ * u4 i * u4 j

/-- Symmetric lag-`2τ` score `ℓ₂(i, j)` of Eq. (5). -/
noncomputable def score2 (b τ : ℝ) (i j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (scorePhi b τ i + scorePhi b τ j) -
    2 * scoreKappa b * Real.exp (2 * τ) * u4 i * u4 j

lemma score1_symm (b τ : ℝ) (i j : Fin 4) : score1 b τ i j = score1 b τ j i := by
  unfold score1; ring

lemma score2_symm (b τ : ℝ) (i j : Fin 4) : score2 b τ i j = score2 b τ j i := by
  unfold score2; ring

lemma scoreDelta_pos {b : ℝ} (hb : gamma4 < b) : 0 < scoreDelta b := by
  have h := aux_lag_gap_lower (lam := 1) (gs := gamma4) (b := b)
      (by norm_num) (by linarith [two_lt_gamma4]) hb
  unfold scoreDelta scoreAuxLag
  simpa only [div_one, one_mul, neg_mul] using h.2

/-- Exact fair-lag stationary mean identity for any pair of stationary lag kernels `J₁, J₂`
sharing a common marginal `ρ` with `∑ ρ = 1`. -/
theorem score_fair_mean_identity {ι : Type*} [Fintype ι]
    (b τ : ℝ) (ρ : ι → ℝ) (J₁ J₂ : ι → ι → ℝ) (ℓ : ι → Fin 4)
    (hρ_sum : ∑ x : ι, ρ x = 1)
    (hJ1_row : ∀ x, ∑ y, J₁ x y = ρ x) (hJ1_col : ∀ y, ∑ x, J₁ x y = ρ y)
    (hJ2_row : ∀ x, ∑ y, J₂ x y = ρ x) (hJ2_col : ∀ y, ∑ x, J₂ x y = ρ y) :
    let s := scoreAuxLag b
    let p := s / τ
    let Aτ := 1 - (1 - p) * Real.exp (-b * s)
    let Lτ := p * Real.exp (b * (τ - s))
    let c := 1 - Real.exp (-s)
    let a := ∑ x : ι, ρ x * w4 (ℓ x) ^ 2
    let f := ∑ x : ι, ∑ y : ι, J₁ x y * w4 (ℓ x) * w4 (ℓ y)
    let cψu := ∑ x : ι, ρ x * psi4 (ℓ x) * u4 (ℓ x)
    let D := (∑ x : ι, ρ x * u4 (ℓ x) ^ 2) -
        2 * Real.exp τ * (∑ x : ι, ∑ y : ι, J₁ x y * u4 (ℓ x) * u4 (ℓ y)) +
        Real.exp (2 * τ) * (∑ x : ι, ∑ y : ι, J₂ x y * u4 (ℓ x) * u4 (ℓ y))
    (1 / 2 : ℝ) * ((∑ x : ι, ∑ y : ι, J₁ x y * score1 b τ (ℓ x) (ℓ y)) +
        (∑ x : ι, ∑ y : ι, J₂ x y * score2 b τ (ℓ x) (ℓ y))) =
      Aτ * a - Lτ * f - c * cψu - scoreKappa b * D - scoreDelta b / 4 := by
  intro s p Aτ Lτ c a f cψu D
  have hphi_J1 :
      (∑ x : ι, ∑ y : ι, J₁ x y * ((1 / 2 : ℝ) * (scorePhi b τ (ℓ x) + scorePhi b τ (ℓ y)))) =
        ∑ x : ι, ρ x * scorePhi b τ (ℓ x) := by
    have hsplit :
        ∀ x y : ι,
          J₁ x y * ((1 / 2 : ℝ) * (scorePhi b τ (ℓ x) + scorePhi b τ (ℓ y))) =
            (1 / 2 : ℝ) * (J₁ x y * scorePhi b τ (ℓ x)) +
              (1 / 2 : ℝ) * (J₁ x y * scorePhi b τ (ℓ y)) := fun x y => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hL1 : (∑ x : ι, ∑ y : ι, J₁ x y * scorePhi b τ (ℓ x)) =
        ∑ x : ι, ρ x * scorePhi b τ (ℓ x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, hJ1_row x]
    have hR1 : (∑ x : ι, ∑ y : ι, J₁ x y * scorePhi b τ (ℓ y)) =
        ∑ y : ι, ρ y * scorePhi b τ (ℓ y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, hJ1_col y]
    rw [hL1, hR1]
    ring
  have hphi_J2 :
      (∑ x : ι, ∑ y : ι, J₂ x y * ((1 / 2 : ℝ) * (scorePhi b τ (ℓ x) + scorePhi b τ (ℓ y)))) =
        ∑ x : ι, ρ x * scorePhi b τ (ℓ x) := by
    have hsplit :
        ∀ x y : ι,
          J₂ x y * ((1 / 2 : ℝ) * (scorePhi b τ (ℓ x) + scorePhi b τ (ℓ y))) =
            (1 / 2 : ℝ) * (J₂ x y * scorePhi b τ (ℓ x)) +
              (1 / 2 : ℝ) * (J₂ x y * scorePhi b τ (ℓ y)) := fun x y => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hL2 : (∑ x : ι, ∑ y : ι, J₂ x y * scorePhi b τ (ℓ x)) =
        ∑ x : ι, ρ x * scorePhi b τ (ℓ x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, hJ2_row x]
    have hR2 : (∑ x : ι, ∑ y : ι, J₂ x y * scorePhi b τ (ℓ y)) =
        ∑ y : ι, ρ y * scorePhi b τ (ℓ y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, hJ2_col y]
    rw [hL2, hR2]
    ring
  have hphi_sum :
      (∑ x : ι, ρ x * scorePhi b τ (ℓ x)) =
        Aτ * a - c * cψu - scoreKappa b * (∑ x : ι, ρ x * u4 (ℓ x) ^ 2) - scoreDelta b / 4 := by
    have hexp :
        ∀ x : ι,
          ρ x * scorePhi b τ (ℓ x) =
            Aτ * (ρ x * w4 (ℓ x) ^ 2) - c * (ρ x * psi4 (ℓ x) * u4 (ℓ x)) -
              scoreKappa b * (ρ x * u4 (ℓ x) ^ 2) - (scoreDelta b / 4) * ρ x := by
      intro x; unfold scorePhi; dsimp only [Aτ, p, s, c]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hρ_sum, mul_one]
  have hS1 :
      (∑ x : ι, ∑ y : ι, J₁ x y * score1 b τ (ℓ x) (ℓ y)) =
        (∑ x : ι, ρ x * scorePhi b τ (ℓ x)) - 2 * Lτ * f +
          4 * scoreKappa b * Real.exp τ * (∑ x : ι, ∑ y : ι, J₁ x y * u4 (ℓ x) * u4 (ℓ y)) := by
    have hrew :
        ∀ x y : ι,
          J₁ x y * score1 b τ (ℓ x) (ℓ y) =
            J₁ x y * ((1 / 2 : ℝ) * (scorePhi b τ (ℓ x) + scorePhi b τ (ℓ y))) -
              (2 * Lτ) * (J₁ x y * w4 (ℓ x) * w4 (ℓ y)) +
              (4 * scoreKappa b * Real.exp τ) * (J₁ x y * u4 (ℓ x) * u4 (ℓ y)) := by
      intro x y; unfold score1; dsimp only [Lτ, p, s]; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hphi_J1]
  have hS2 :
      (∑ x : ι, ∑ y : ι, J₂ x y * score2 b τ (ℓ x) (ℓ y)) =
        (∑ x : ι, ρ x * scorePhi b τ (ℓ x)) -
          2 * scoreKappa b * Real.exp (2 * τ) *
            (∑ x : ι, ∑ y : ι, J₂ x y * u4 (ℓ x) * u4 (ℓ y)) := by
    have hrew :
        ∀ x y : ι,
          J₂ x y * score2 b τ (ℓ x) (ℓ y) =
            J₂ x y * ((1 / 2 : ℝ) * (scorePhi b τ (ℓ x) + scorePhi b τ (ℓ y))) -
              (2 * scoreKappa b * Real.exp (2 * τ)) * (J₂ x y * u4 (ℓ x) * u4 (ℓ y)) := by
      intro x y; unfold score2; ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hphi_J2]
  rw [hS1, hS2, hphi_sum]
  dsimp only [D]
  ring

/-- **Lemma 6.1 (Null half).**
For any `b > γ` and `τ ≥ s(b)`, the fair-lag stationary mean of `(score1, score2)` is
nonpositive under every finite stationary reversible hidden spectral model, with arbitrary
hidden state space, rates, and stationary label marginal. -/
theorem score_null_mean_nonpos {b τ : ℝ} (hb : gamma4 < b)
    (hτ : scoreAuxLag b ≤ τ) (M : ReversibleSpectralModel (Fin 4)) :
    (1 / 2 : ℝ) * (M.lagMean τ (score1 b τ) + M.lagMean (2 * τ) (score2 b τ)) ≤ 0 := by
  set s := scoreAuxLag b
  have hb_pos : 0 < b := lt_trans (by linarith [two_lt_gamma4]) hb
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hb) (sq_pos_of_pos hb_pos)
  have hτ_pos : 0 < τ := lt_of_lt_of_le hs_pos hτ
  have h2τ_nn : 0 ≤ 2 * τ := by linarith
  have hp0 : 0 < s / τ := div_pos hs_pos hτ_pos
  have hp1 : s / τ ≤ 1 := (div_le_one hτ_pos).mpr hτ
  have hΔ_pos : 0 < scoreDelta b := scoreDelta_pos hb
  have hmean := score_fair_mean_identity b τ M.μ (M.pairKernel τ) (M.pairKernel (2 * τ)) M.ℓ
      M.hμ_sum (M.hpair_row τ (le_of_lt hτ_pos)) (M.pairKernel_col (le_of_lt hτ_pos))
      (M.hpair_row (2 * τ) h2τ_nn) (M.pairKernel_col h2τ_nn)
  dsimp only at hmean
  change (1 / 2 : ℝ) * ((∑ x : M.State, ∑ y : M.State, M.pairKernel τ x y * score1 b τ (M.ℓ x) (M.ℓ y)) +
      (∑ x : M.State, ∑ y : M.State, M.pairKernel (2 * τ) x y * score2 b τ (M.ℓ x) (M.ℓ y))) ≤ 0
  rw [hmean]
  set p := s / τ
  set Aτ := 1 - (1 - p) * Real.exp (-b * s)
  set Lτ := p * Real.exp (b * (τ - s))
  set c := 1 - Real.exp (-s)
  set a := ∑ x : M.State, M.μ x * w4 (M.ℓ x) ^ 2
  set f := ∑ x : M.State, ∑ y : M.State, M.pairKernel τ x y * w4 (M.ℓ x) * w4 (M.ℓ y)
  set cψu := ∑ x : M.State, M.μ x * psi4 (M.ℓ x) * u4 (M.ℓ x)
  set D := (∑ x : M.State, M.μ x * u4 (M.ℓ x) ^ 2) -
      2 * Real.exp τ * (∑ x : M.State, ∑ y : M.State, M.pairKernel τ x y * u4 (M.ℓ x) * u4 (M.ℓ y)) +
      Real.exp (2 * τ) * (∑ x : M.State, ∑ y : M.State, M.pairKernel (2 * τ) x y * u4 (M.ℓ x) * u4 (M.ℓ y))
  -- Step 1: express D as a nonnegative spectral sum
  have hD_spec : D = ∑ m : M.Mode, (M.coeff u4 m) ^ 2 * (Real.exp (τ - τ * M.rate m) - 1) ^ 2 := by
    have hu_norm : (∑ x : M.State, M.μ x * u4 (M.ℓ x) ^ 2) = ∑ m : M.Mode, (M.coeff u4 m) ^ 2 := by
      have h := M.hcomplete (M.lift u4)
      have heq : (∑ x : M.State, M.μ x * u4 (M.ℓ x) ^ 2) = piNormSq M.μ (M.lift u4) := by
        unfold piNormSq piInner ReversibleSpectralModel.lift
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [heq, h]
      rfl
    have hcov1 := M.lag_cov_spectral τ u4 u4
    have hcov2 := M.lag_cov_spectral (2 * τ) u4 u4
    dsimp only [D]
    rw [hu_norm, hcov1, hcov2, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have he1 : Real.exp τ * Real.exp (-τ * M.rate m) = Real.exp (τ - τ * M.rate m) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (2 * τ) * Real.exp (-(2 * τ) * M.rate m) =
        Real.exp (τ - τ * M.rate m) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      M.coeff u4 m ^ 2 - 2 * Real.exp τ * (Real.exp (-τ * M.rate m) * M.coeff u4 m * M.coeff u4 m) +
          Real.exp (2 * τ) * (Real.exp (-(2 * τ) * M.rate m) * M.coeff u4 m * M.coeff u4 m)
          = M.coeff u4 m ^ 2 - 2 * (Real.exp τ * Real.exp (-τ * M.rate m)) * M.coeff u4 m ^ 2 +
              (Real.exp (2 * τ) * Real.exp (-(2 * τ) * M.rate m)) * M.coeff u4 m ^ 2 := by ring
      _ = M.coeff u4 m ^ 2 * (Real.exp (τ - τ * M.rate m) - 1) ^ 2 := by rw [he1, he2]; ring
  have hD_nn : 0 ≤ D := by
    rw [hD_spec]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Step 2: finite-lag certificate bound at lag s
  have hcert_s := M.certificate_lag_le psi4_pointwise (le_of_lt hs_pos)
  -- Step 3: spectral split + Cauchy-Schwarz + slow-mode saturation
  have hsat :
      (∑ m : M.Mode, (1 - Real.exp (-s * M.rate m)) * M.coeff psi4 m * M.coeff u4 m) ≤
        c * cψu + scoreZ b * Real.sqrt D := by
    have hsplit :
        (∑ m : M.Mode, (1 - Real.exp (-s * M.rate m)) * M.coeff psi4 m * M.coeff u4 m) =
          c * cψu +
            ∑ m : M.Mode, M.coeff psi4 m * ((Real.exp (-s) - Real.exp (-s * M.rate m)) * M.coeff u4 m) := by
      have hcψu_spec : cψu = ∑ m : M.Mode, M.coeff psi4 m * M.coeff u4 m :=
        M.parseval_inner psi4 u4
      rw [hcψu_spec, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [c]
      ring
    rw [hsplit]
    have hcs := abs_piInner_le_sqrt (π := fun _ : M.Mode => (1 : ℝ)) (fun _ => by norm_num)
        (fun m => M.coeff psi4 m)
        (fun m => (Real.exp (-s) - Real.exp (-s * M.rate m)) * M.coeff u4 m)
    have hinner_eq :
        piInner (fun _ : M.Mode => (1 : ℝ)) (fun m => M.coeff psi4 m)
            (fun m => (Real.exp (-s) - Real.exp (-s * M.rate m)) * M.coeff u4 m) =
          ∑ m : M.Mode, M.coeff psi4 m * ((Real.exp (-s) - Real.exp (-s * M.rate m)) * M.coeff u4 m) := by
      unfold piInner
      refine Finset.sum_congr rfl fun m _ => by ring
    have hnorm_psi :
        piNormSq (fun _ : M.Mode => (1 : ℝ)) (fun m => M.coeff psi4 m) ≤ supAbs4 psi4 ^ 2 := by
      have heq : piNormSq (fun _ : M.Mode => (1 : ℝ)) (fun m => M.coeff psi4 m) =
          piNormSq M.μ (M.lift psi4) := by
        rw [M.hcomplete (M.lift psi4)]
        unfold piNormSq ReversibleSpectralModel.coeff piInner
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [heq]
      exact M.lift_normSq_le_bound (abs_le_supAbs4 psi4)
    have hnorm_u :
        piNormSq (fun _ : M.Mode => (1 : ℝ))
            (fun m => (Real.exp (-s) - Real.exp (-s * M.rate m)) * M.coeff u4 m) ≤
          Real.exp (-s) ^ 2 * D := by
      rw [hD_spec, Finset.mul_sum]
      unfold piNormSq piInner
      refine Finset.sum_le_sum fun m _ => ?_
      have hx_pos : 0 < Real.exp (τ - τ * M.rate m) := Real.exp_pos _
      have hrpow : (Real.exp (τ - τ * M.rate m)) ^ p = Real.exp (s - s * M.rate m) := by
        rw [Real.rpow_def_of_pos hx_pos, Real.log_exp]
        congr 1
        dsimp only [p]
        have hc : s / τ * τ = s := div_mul_cancel₀ s (ne_of_gt hτ_pos)
        calc
          (τ - τ * M.rate m) * (s / τ) = (s / τ * τ) * (1 - M.rate m) := by ring
          _ = s * (1 - M.rate m) := by rw [hc]
          _ = s - s * M.rate m := by ring
      have habs := abs_rpow_sub_one_le (le_of_lt hx_pos) hp0 hp1
      rw [hrpow] at habs
      have hsq_le : (Real.exp (s - s * M.rate m) - 1) ^ 2 ≤ (Real.exp (τ - τ * M.rate m) - 1) ^ 2 := by
        rw [← sq_abs (Real.exp (s - s * M.rate m) - 1), ← sq_abs (Real.exp (τ - τ * M.rate m) - 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hfactor : Real.exp (-s) - Real.exp (-s * M.rate m) =
          -Real.exp (-s) * (Real.exp (s - s * M.rate m) - 1) := by
        have he : Real.exp (-s) * Real.exp (s - s * M.rate m) = Real.exp (-s * M.rate m) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have hL : 1 * ((Real.exp (-s) - Real.exp (-s * M.rate m)) * M.coeff u4 m) *
          ((Real.exp (-s) - Real.exp (-s * M.rate m)) * M.coeff u4 m) =
          (Real.exp (-s) ^ 2 * M.coeff u4 m ^ 2) * (Real.exp (s - s * M.rate m) - 1) ^ 2 := by
        rw [hfactor]; ring
      rw [hL]
      have hnn : 0 ≤ Real.exp (-s) ^ 2 * M.coeff u4 m ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      calc
        (Real.exp (-s) ^ 2 * M.coeff u4 m ^ 2) * (Real.exp (s - s * M.rate m) - 1) ^ 2
            ≤ (Real.exp (-s) ^ 2 * M.coeff u4 m ^ 2) * (Real.exp (τ - τ * M.rate m) - 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le hnn
        _ = Real.exp (-s) ^ 2 * (M.coeff u4 m ^ 2 * (Real.exp (τ - τ * M.rate m) - 1) ^ 2) := by
              ring
    have hsqrt1 : Real.sqrt (piNormSq (fun _ : M.Mode => (1 : ℝ)) (fun m => M.coeff psi4 m)) ≤
        supAbs4 psi4 := by
      calc
        Real.sqrt _ ≤ Real.sqrt (supAbs4 psi4 ^ 2) := Real.sqrt_le_sqrt hnorm_psi
        _ = supAbs4 psi4 := Real.sqrt_sq (supAbs4_nonneg psi4)
    have hsqrt2 :
        Real.sqrt (piNormSq (fun _ : M.Mode => (1 : ℝ))
          (fun m => (Real.exp (-s) - Real.exp (-s * M.rate m)) * M.coeff u4 m)) ≤
          Real.exp (-s) * Real.sqrt D := by
      calc
        Real.sqrt _ ≤ Real.sqrt (Real.exp (-s) ^ 2 * D) := Real.sqrt_le_sqrt hnorm_u
        _ = Real.sqrt (Real.exp (-s) ^ 2) * Real.sqrt D := Real.sqrt_mul (sq_nonneg _) D
        _ = Real.exp (-s) * Real.sqrt D := by rw [Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    have hbound :
        ∑ m : M.Mode, M.coeff psi4 m * ((Real.exp (-s) - Real.exp (-s * M.rate m)) * M.coeff u4 m) ≤
          scoreZ b * Real.sqrt D := by
      have hle1 := le_trans (le_abs_self _) hcs
      rw [hinner_eq] at hle1
      have hmul := mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (supAbs4_nonneg psi4)
      have hrew : supAbs4 psi4 * (Real.exp (-s) * Real.sqrt D) = scoreZ b * Real.sqrt D := by
        unfold scoreZ; ring
      linarith
    linarith
  -- Step 4: termwise spectral linear bound replacing Jensen + weighted AM-GM
  have hfast :
      (∑ m : M.Mode, Real.exp (-s * M.rate m) * (M.coeff w4 m) ^ 2) ≤
        (1 - p) * Real.exp (-b * s) * a + Lτ * f := by
    have ha_spec : a = ∑ m : M.Mode, (M.coeff w4 m) ^ 2 := by
      have h := M.hcomplete (M.lift w4)
      have heq : a = piNormSq M.μ (M.lift w4) := by
        unfold a piNormSq piInner ReversibleSpectralModel.lift
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [heq, h]
      rfl
    have hf_spec : f = ∑ m : M.Mode, Real.exp (-τ * M.rate m) * (M.coeff w4 m) ^ 2 := by
      dsimp only [f]
      rw [M.lag_cov_spectral τ w4 w4]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [ha_spec, hf_spec, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have hs_eq : s = p * τ := (div_mul_cancel₀ s (ne_of_gt hτ_pos)).symm
    have hpt := spectral_exp_linear_bound (le_of_lt hp0) hp1 hs_eq (M.rate m) (b := b)
    have hmul := mul_le_mul_of_nonneg_right hpt (sq_nonneg (M.coeff w4 m))
    calc
      Real.exp (-s * M.rate m) * M.coeff w4 m ^ 2
          ≤ ((1 - p) * Real.exp (-b * s) +
              p * Real.exp (b * (τ - s)) * Real.exp (-τ * M.rate m)) * M.coeff w4 m ^ 2 := hmul
      _ = (1 - p) * Real.exp (-b * s) * M.coeff w4 m ^ 2 +
            Lτ * (Real.exp (-τ * M.rate m) * M.coeff w4 m ^ 2) := by dsimp only [Lτ]; ring
  -- Step 5: combine with Young's inequality Z √D ≤ κ D + Δ / 4
  have hyoung : scoreZ b * Real.sqrt D ≤ scoreKappa b * D + scoreDelta b / 4 :=
    young_sqrt_bound hΔ_pos hD_nn
  have ha_eq : piNormSq M.μ (M.lift w4) = a := by
    unfold piNormSq piInner ReversibleSpectralModel.lift a
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [ha_eq] at hcert_s
  have hA_eq : Aτ * a = a - (1 - p) * Real.exp (-b * s) * a := by
    dsimp only [Aτ]; ring
  rw [hA_eq]
  linarith

/-- **Lemma 6.1 (Target half).**
For `γ < b < β`, the fair-lag stationary mean of `(score1, score2)` under `Q₄` is at least
`Δ(b) / 2` for all sufficiently large `τ`. -/
theorem score_Q4_mean_ge_half_delta {b : ℝ} (hgb : gamma4 < b) (hbb : b < beta4) :
    ∃ τ₀ : ℝ, scoreAuxLag b ≤ τ₀ ∧ ∀ τ : ℝ, τ₀ ≤ τ →
      let J1 : Fin 4 → Fin 4 → ℝ := fun i j => pi4 i * semigroupQ4 τ i j
      let J2 : Fin 4 → Fin 4 → ℝ := fun i j => pi4 i * semigroupQ4 (2 * τ) i j
      scoreDelta b / 2 ≤
        (1 / 2 : ℝ) * ((∑ i : Fin 4, ∑ j : Fin 4, J1 i j * score1 b τ i j) +
          (∑ i : Fin 4, ∑ j : Fin 4, J2 i j * score2 b τ i j)) := by
  set s := scoreAuxLag b
  set Δ := scoreDelta b
  have hb_pos : 0 < b := lt_trans (by linarith [two_lt_gamma4]) hgb
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hgb) (sq_pos_of_pos hb_pos)
  have hΔ_pos : 0 < Δ := scoreDelta_pos hgb
  refine ⟨max s (832 * s * Real.exp (-b * s) / Δ), le_max_left _ _, ?_⟩
  intro τ hτ J1 J2
  have hsτ : s ≤ τ := le_trans (le_max_left _ _) hτ
  have hτ_pos : 0 < τ := lt_of_lt_of_le hs_pos hsτ
  have hcol : ∀ t : ℝ, ∀ j : Fin 4, ∑ i : Fin 4, pi4 i * semigroupQ4 t i j = pi4 j := by
    intro t j
    have hPi : ∑ i : Fin 4, Pi4 i j = 1 := by
      rw [Fin.sum_univ_four]; simp [Pi4]; norm_num
    have hU : ∑ i : Fin 4, U4 i j = 0 := by
      fin_cases j <;> rw [Fin.sum_univ_four] <;> simp [U4, u4] <;> norm_num
    have hF : ∑ i : Fin 4, F4 i j = 0 := by
      fin_cases j <;> rw [Fin.sum_univ_four] <;>
        simp [F4, Pi4, U4, u4] <;> norm_num
    have hK : ∑ i : Fin 4, K4 i j = 0 := by
      have hPiK : (Pi4 * K4) 0 j = 0 := by rw [Pi4_mul_K4]; rfl
      simp only [Matrix.mul_apply, Pi4, Matrix.of_apply] at hPiK
      rw [← Finset.mul_sum] at hPiK
      linarith
    simp only [pi4, semigroupQ4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
               ← Finset.mul_sum, Finset.sum_add_distrib, hPi, hU, hF, hK]
    ring
  have hrow : ∀ t : ℝ, ∀ i : Fin 4, ∑ j : Fin 4, pi4 i * semigroupQ4 t i j = pi4 i := by
    intro t i
    rw [← Finset.mul_sum, semigroupQ4_row_sum t i, mul_one]
  have hmean := score_fair_mean_identity b τ pi4 J1 J2 id pi4_isProbVec.2
      (hrow τ) (hcol τ) (hrow (2 * τ)) (hcol (2 * τ))
  dsimp only [id] at hmean
  rw [hmean]
  -- Evaluate a = 1, cψu = γ, D = 0 under Q4
  have ha : (∑ i : Fin 4, pi4 i * w4 i ^ 2) = 1 := by
    have h := w4_spec.2.1
    unfold piNormSq piInner at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcψu : (∑ i : Fin 4, pi4 i * psi4 i * u4 i) = gamma4 := psi4_inner_u4
  have hsem_u : ∀ t : ℝ, (semigroupQ4 t).mulVec u4 = fun i => Real.exp (-t) * u4 i := by
    intro t
    have hPi_u : Pi4.mulVec u4 = 0 := by
      funext i; simp only [Matrix.mulVec, dotProduct, Pi4, Matrix.of_apply, Fin.sum_univ_four, u4,
        Pi.zero_apply]; norm_num
    have hU_u : U4.mulVec u4 = u4 := by
      funext i; fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, U4, u4, Matrix.of_apply] <;>
        norm_num
    have hF_u : F4.mulVec u4 = 0 := by
      unfold F4
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hPi_u, hU_u]
      simp
    have hK_u : K4.mulVec u4 = 0 := by
      unfold K4
      rw [← Matrix.mulVec_mulVec, hF_u, Matrix.mulVec_zero]
    unfold semigroupQ4
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        hPi_u, hU_u, hF_u, hK_u]
    funext i
    simp
  have hcov_u : ∀ t : ℝ,
      (∑ i : Fin 4, ∑ j : Fin 4, pi4 i * semigroupQ4 t i j * u4 i * u4 j) =
        Real.exp (-t) * (∑ i : Fin 4, pi4 i * u4 i ^ 2) := by
    intro t
    calc
      ∑ i : Fin 4, ∑ j : Fin 4, pi4 i * semigroupQ4 t i j * u4 i * u4 j
          = ∑ i : Fin 4, pi4 i * u4 i * ((semigroupQ4 t).mulVec u4 i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 4, pi4 i * u4 i * (Real.exp (-t) * u4 i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hsem_u t]
      _ = Real.exp (-t) * ∑ i : Fin 4, pi4 i * u4 i ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
  have hD0 :
      (∑ i : Fin 4, pi4 i * u4 i ^ 2) -
        2 * Real.exp τ * (∑ i : Fin 4, ∑ j : Fin 4, J1 i j * u4 i * u4 j) +
        Real.exp (2 * τ) * (∑ i : Fin 4, ∑ j : Fin 4, J2 i j * u4 i * u4 j) = 0 := by
    dsimp only [J1, J2]
    rw [hcov_u τ, hcov_u (2 * τ)]
    have he1 : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he2 : Real.exp (2 * τ) * Real.exp (-(2 * τ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      (∑ i : Fin 4, pi4 i * u4 i ^ 2) -
          2 * Real.exp τ * (Real.exp (-τ) * ∑ i : Fin 4, pi4 i * u4 i ^ 2) +
          Real.exp (2 * τ) * (Real.exp (-(2 * τ)) * ∑ i : Fin 4, pi4 i * u4 i ^ 2)
          = (1 - 2 * (Real.exp τ * Real.exp (-τ)) + Real.exp (2 * τ) * Real.exp (-(2 * τ))) *
              (∑ i : Fin 4, pi4 i * u4 i ^ 2) := by ring
      _ = 0 := by rw [he1, he2]; ring
  -- Bound the fast autocorrelation |⟨w4, semigroupQ4 τ w4⟩_π| ≤ 208 e^{-β τ}
  have hw4_abs : ∀ i : Fin 4, |w4 i| ≤ 2 := by
    intro i
    have hsq : (1 / 4 : ℝ) * w4 i ^ 2 ≤ 1 := by
      have hle : pi4 i * w4 i ^ 2 ≤ ∑ j : Fin 4, pi4 j * w4 j ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 4 => pi4 j * w4 j ^ 2)
          (fun j _ => mul_nonneg (by unfold pi4; norm_num) (sq_nonneg _))
          (Finset.mem_univ i)
      rw [ha] at hle
      simpa only [pi4] using hle
    have hle : |w4 i| ^ 2 ≤ 4 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (w4 i)]
  have hPi_w : Pi4.mulVec w4 = 0 := by
    funext i
    have h := w4_spec.2.2.1
    unfold piInner pi4 at h
    simp only [Matrix.mulVec, dotProduct, Pi4, Matrix.of_apply, Pi.zero_apply]
    simpa only [mul_one] using h
  have hU_w : U4.mulVec w4 = 0 := by
    funext i
    have h := w4_spec.2.2.2
    unfold piInner pi4 at h
    have hsum : ∑ j : Fin 4, u4 j * w4 j = 0 := by
      have h' : (1 / 4 : ℝ) * ∑ j : Fin 4, u4 j * w4 j = 0 := by
        rw [Finset.mul_sum, ← h]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    simp only [Matrix.mulVec, dotProduct, U4, Matrix.of_apply, Pi.zero_apply]
    calc
      ∑ j : Fin 4, u4 i * u4 j / 186 * w4 j
          = (u4 i / 186) * ∑ j : Fin 4, u4 j * w4 j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hsum, mul_zero]
  have hf_bound :
      |∑ i : Fin 4, ∑ j : Fin 4, J1 i j * w4 i * w4 j| ≤ 208 * Real.exp (-beta4 * τ) := by
    have hrew :
        (∑ i : Fin 4, ∑ j : Fin 4, J1 i j * w4 i * w4 j) =
          Real.exp (-beta4 * τ) *
            ∑ i : Fin 4, ∑ j : Fin 4,
              pi4 i * (Real.cos (omega4 * τ) * F4 i j +
                (Real.sin (omega4 * τ) / omega4) * K4 i j) * w4 i * w4 j := by
      have h1 :
          (∑ i : Fin 4, ∑ j : Fin 4, J1 i j * w4 i * w4 j) =
            piInner pi4 w4 ((semigroupQ4 τ).mulVec w4) := by
        unfold piInner J1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hmv :
          (semigroupQ4 τ).mulVec w4 =
            Real.exp (-beta4 * τ) •
              ((Real.cos (omega4 * τ) • F4 + (Real.sin (omega4 * τ) / omega4) • K4).mulVec w4) := by
        unfold semigroupQ4
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hPi_w, hU_w,
            smul_zero, zero_add, zero_add, Matrix.smul_mulVec]
      rw [h1, hmv]
      unfold piInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
                 Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hinner :
        |∑ i : Fin 4, ∑ j : Fin 4,
            pi4 i * (Real.cos (omega4 * τ) * F4 i j +
              (Real.sin (omega4 * τ) / omega4) * K4 i j) * w4 i * w4 j| ≤ 208 := by
      calc
        |∑ i : Fin 4, ∑ j : Fin 4, _|
            ≤ ∑ i : Fin 4, |∑ j : Fin 4, _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 4, ∑ j : Fin 4,
              |pi4 i * (Real.cos (omega4 * τ) * F4 i j +
                (Real.sin (omega4 * τ) / omega4) * K4 i j) * w4 i * w4 j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (13 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hfast : |Real.cos (omega4 * τ) * F4 i j +
                (Real.sin (omega4 * τ) / omega4) * K4 i j| ≤ 13 := by
              have ha1 : |Real.cos (omega4 * τ) * F4 i j| ≤ 1 := by
                rw [abs_mul]
                calc
                  |Real.cos (omega4 * τ)| * |F4 i j| ≤ 1 * 1 :=
                    mul_le_mul (Real.abs_cos_le_one _) (abs_F4_le_one i j) (abs_nonneg _) (by norm_num)
                  _ = 1 := one_mul 1
              have hb1 : |(Real.sin (omega4 * τ) / omega4) * K4 i j| ≤ 12 := by
                rw [abs_mul, abs_div, abs_of_pos omega4_pos]
                have hs12 : |Real.sin (omega4 * τ)| / omega4 ≤ 12 :=
                  le_trans (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt omega4_pos))
                    (le_of_lt one_div_omega4_lt_twelve)
                calc
                  |Real.sin (omega4 * τ)| / omega4 * |K4 i j| ≤ 12 * 1 :=
                    mul_le_mul hs12 (abs_K4_le_one i j) (abs_nonneg _) (by norm_num)
                  _ = 12 := mul_one 12
              linarith [abs_add_le (Real.cos (omega4 * τ) * F4 i j)
                  ((Real.sin (omega4 * τ) / omega4) * K4 i j)]
            rw [abs_mul, abs_mul, abs_mul]
            have hpi : |pi4 i| = 1 / 4 := by unfold pi4; norm_num
            rw [hpi]
            have hwi := hw4_abs i
            have hwj := hw4_abs j
            have h1 : (1 / 4 : ℝ) * |Real.cos (omega4 * τ) * F4 i j +
                (Real.sin (omega4 * τ) / omega4) * K4 i j| ≤ 13 / 4 := by linarith
            have h2 : |w4 i| * |w4 j| ≤ 4 := by
              nlinarith [abs_nonneg (w4 i), abs_nonneg (w4 j)]
            calc
              (1 / 4 : ℝ) * |Real.cos (omega4 * τ) * F4 i j +
                  (Real.sin (omega4 * τ) / omega4) * K4 i j| * |w4 i| * |w4 j|
                  = ((1 / 4 : ℝ) * |Real.cos (omega4 * τ) * F4 i j +
                      (Real.sin (omega4 * τ) / omega4) * K4 i j|) * (|w4 i| * |w4 j|) := by ring
              _ ≤ (13 / 4 : ℝ) * 4 :=
                    mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
              _ = 13 := by norm_num
        _ = 208 := by simp; norm_num
    have hmul := mul_le_mul_of_nonneg_left hinner (le_of_lt (Real.exp_pos (-beta4 * τ)))
    linarith
  have hLf :
      (s / τ * Real.exp (b * (τ - s))) * (∑ i : Fin 4, ∑ j : Fin 4, J1 i j * w4 i * w4 j) ≤
        Δ / 4 := by
    have hL_nn : 0 ≤ s / τ * Real.exp (b * (τ - s)) :=
      mul_nonneg (div_nonneg (le_of_lt hs_pos) (le_of_lt hτ_pos)) (le_of_lt (Real.exp_pos _))
    have h1 : (s / τ * Real.exp (b * (τ - s))) *
        (∑ i : Fin 4, ∑ j : Fin 4, J1 i j * w4 i * w4 j) ≤
        (s / τ * Real.exp (b * (τ - s))) * (208 * Real.exp (-beta4 * τ)) :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hf_bound) hL_nn
    have hexp : Real.exp (b * (τ - s)) * Real.exp (-beta4 * τ) =
        Real.exp (-b * s) * Real.exp (-(beta4 - b) * τ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hdecay : Real.exp (-(beta4 - b) * τ) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h2 : (s / τ * Real.exp (b * (τ - s))) * (208 * Real.exp (-beta4 * τ)) ≤
        208 * s * Real.exp (-b * s) / τ := by
      have hrew : (s / τ * Real.exp (b * (τ - s))) * (208 * Real.exp (-beta4 * τ)) =
          (208 * s * Real.exp (-b * s) / τ) * Real.exp (-(beta4 - b) * τ) := by
        calc
          (s / τ * Real.exp (b * (τ - s))) * (208 * Real.exp (-beta4 * τ))
              = (208 * s / τ) * (Real.exp (b * (τ - s)) * Real.exp (-beta4 * τ)) := by ring
          _ = (208 * s / τ) * (Real.exp (-b * s) * Real.exp (-(beta4 - b) * τ)) := by rw [hexp]
          _ = (208 * s * Real.exp (-b * s) / τ) * Real.exp (-(beta4 - b) * τ) := by ring
      rw [hrew]
      have hcoeff : 0 ≤ 208 * s * Real.exp (-b * s) / τ :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hs_pos))
          (le_of_lt (Real.exp_pos _))) (le_of_lt hτ_pos)
      nlinarith
    have h3 : 208 * s * Real.exp (-b * s) / τ ≤ Δ / 4 := by
      have hτ_big : 832 * s * Real.exp (-b * s) / Δ ≤ τ := le_trans (le_max_right _ _) hτ
      rw [div_le_iff₀ hτ_pos]
      have hmul : 832 * s * Real.exp (-b * s) ≤ Δ * τ := by
        rw [div_le_iff₀ hΔ_pos] at hτ_big
        linarith
      have hrew : Δ / 4 * τ = (Δ * τ) / 4 := by ring
      linarith
    linarith
  rw [ha, hcψu, hD0]
  have hs_def : scoreAuxLag b = s := rfl
  have hΔ_def_eq : scoreDelta b = Δ := rfl
  rw [hs_def, hΔ_def_eq]
  have hp_exp : 0 ≤ (s / τ) * Real.exp (-b * s) :=
    mul_nonneg (div_nonneg (le_of_lt hs_pos) (le_of_lt hτ_pos)) (le_of_lt (Real.exp_pos _))
  have hA1 : (1 - (1 - s / τ) * Real.exp (-b * s)) * 1 - (1 - Real.exp (-s)) * gamma4 =
      Δ + (s / τ) * Real.exp (-b * s) := by
    dsimp only [Δ, scoreDelta, s]; ring
  linarith

end FourStateScores

section FixedHorizonTestAlgebra

/-- Score-size growth bound (Eq. (6) in the paper): since `b > 2`, for `τ ≥ 1`,
the exponential terms `e^{2τ}`, `e^τ`, and `1` are bounded by `C · τ⁻¹ e^{bτ}`. -/
theorem exp_two_le_inv_tau_mul_exp_b {b : ℝ} (hb : 2 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 1 ≤ τ →
      Real.exp (2 * τ) ≤ C * τ⁻¹ * Real.exp (b * τ) := by
  have hgap : 0 < b - 2 := sub_pos.mpr hb
  refine ⟨1 / (b - 2), div_pos (by norm_num) hgap, ?_⟩
  intro τ hτ
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) hτ
  have hexp : (b - 2) * τ ≤ Real.exp ((b - 2) * τ) := by
    linarith [Real.add_one_le_exp ((b - 2) * τ)]
  have h1 : τ ≤ (1 / (b - 2)) * Real.exp ((b - 2) * τ) := by
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 1) hgap))
    have hc : 1 / (b - 2) * ((b - 2) * τ) = τ := by
      calc
        1 / (b - 2) * ((b - 2) * τ) = (1 / (b - 2) * (b - 2)) * τ := by ring
        _ = 1 * τ := by rw [div_mul_cancel₀ _ (ne_of_gt hgap)]
        _ = τ := one_mul τ
    linarith
  have h2 : 1 ≤ (1 / (b - 2)) * τ⁻¹ * Real.exp ((b - 2) * τ) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hτ_pos))
    rw [inv_mul_cancel₀ (ne_of_gt hτ_pos)] at hmul
    have hrew : τ⁻¹ * (1 / (b - 2) * Real.exp ((b - 2) * τ)) =
        1 / (b - 2) * τ⁻¹ * Real.exp ((b - 2) * τ) := by ring
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (2 * τ)))
  rw [one_mul] at h3
  have hprod : Real.exp ((b - 2) * τ) * Real.exp (2 * τ) = Real.exp (b * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (2 * τ) ≤ 1 / (b - 2) * τ⁻¹ * Real.exp ((b - 2) * τ) * Real.exp (2 * τ) := h3
    _ = 1 / (b - 2) * τ⁻¹ * (Real.exp ((b - 2) * τ) * Real.exp (2 * τ)) := by ring
    _ = 1 / (b - 2) * τ⁻¹ * Real.exp (b * τ) := by rw [hprod]

/-- Chernoff false-alarm exponent check of Section 6.1 (lines 523--526):
with `θ = d / 128`, `0 < d < 1/2`, and `n ≥ d⁻² · 512 log(1/α)`,
one has `0 ≤ θ ≤ 1` and `e^{32 n θ² - θ n d / 2} = e^{-n d² / 512} ≤ α`. -/
theorem fixed_horizon_chernoff_le_alpha {α d n : ℝ}
    (hα0 : 0 < α) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hn : d⁻¹ ^ 2 * (512 * Real.log (1 / α)) ≤ n) :
    let θ := d / 128
    0 ≤ θ ∧ θ ≤ 1 ∧
      Real.exp (32 * n * θ ^ 2 - θ * (n * d / 2)) ≤ α := by
  intro θ
  refine ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith, ?_⟩
  have hexp_eq : 32 * n * θ ^ 2 - θ * (n * d / 2) = -(n * d ^ 2 / 512) := by
    dsimp only [θ]; ring
  rw [hexp_eq]
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd0
  have hmul : 512 * Real.log (1 / α) ≤ n * d ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hn (le_of_lt hd2_pos)
    have hc : d⁻¹ ^ 2 * (512 * Real.log (1 / α)) * d ^ 2 = 512 * Real.log (1 / α) := by
      calc
        d⁻¹ ^ 2 * (512 * Real.log (1 / α)) * d ^ 2
            = (d⁻¹ * d) ^ 2 * (512 * Real.log (1 / α)) := by ring
        _ = 1 ^ 2 * (512 * Real.log (1 / α)) := by rw [inv_mul_cancel₀ (ne_of_gt hd0)]
        _ = 512 * Real.log (1 / α) := by ring
    linarith
  have hlog : Real.log (1 / α) = -Real.log α := by
    rw [one_div, Real.log_inv]
  have hineq : -(n * d ^ 2 / 512) ≤ Real.log α := by
    rw [hlog] at hmul
    linarith
  calc
    Real.exp (-(n * d ^ 2 / 512)) ≤ Real.exp (Real.log α) := Real.exp_le_exp.mpr hineq
    _ = α := Real.exp_log hα0

/-- Chebyshev missed-detection check of Section 6.1 (line 536):
with `Var_Q(S_n) ≤ 5 n` and `n ≥ d⁻² (20 / α)`, one has `5 n / (n d / 2)² = 20 / (n d²) ≤ α`. -/
theorem fixed_horizon_chebyshev_le_alpha {α d n : ℝ}
    (hα0 : 0 < α) (hd0 : 0 < d) (hn_pos : 0 < n)
    (hn : d⁻¹ ^ 2 * (20 / α) ≤ n) :
    5 * n / (n * d / 2) ^ 2 ≤ α := by
  have hdne : d ≠ 0 := ne_of_gt hd0
  have hnne : n ≠ 0 := ne_of_gt hn_pos
  have hden_pos : 0 < n * d ^ 2 := mul_pos hn_pos (sq_pos_of_pos hd0)
  have hsimp : 5 * n / (n * d / 2) ^ 2 = 20 / (n * d ^ 2) := by
    have h1 : (n * d / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero (mul_ne_zero hnne hdne) (by norm_num))
    rw [div_eq_div_iff h1 (ne_of_gt hden_pos)]
    ring
  rw [hsimp, div_le_iff₀ hden_pos]
  have hmul : 20 / α ≤ n * d ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hn (le_of_lt (sq_pos_of_pos hd0))
    have hc : d⁻¹ ^ 2 * (20 / α) * d ^ 2 = 20 / α := by
      calc
        d⁻¹ ^ 2 * (20 / α) * d ^ 2 = (d⁻¹ * d) ^ 2 * (20 / α) := by ring
        _ = 1 ^ 2 * (20 / α) := by rw [inv_mul_cancel₀ hdne]
        _ = 20 / α := by ring
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hα0)
  have hc2 : α * (20 / α) = 20 := by
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hα0)]
  linarith

end FixedHorizonTestAlgebra

section GeneralTwoGapScores

/-- **Theorem 9.1(ii) general `(τ, τ + s)` score nonpositivity.**
For any `n`, any `λ > 0`, `0 ≤ γ* < b`, `s = (b - γ*) / b²`, `τ ≥ s`, any pointwise
certificate `(w_i - w_j)² ≤ (u_i - u_j)(ψ_i - ψ_j)` with `|ψ_i| ≤ B_ψ`, and the general
two-gap scores of Section 9 (lines 948--950), the fair-lag mean under every
`ReversibleSpectralModel (Fin n)` at lags `(τ, τ + s)` is nonpositive. -/
theorem twoGap_score_null_mean_nonpos {n : ℕ}
    {lam gs b τ Bψ : ℝ} {w u ψ : Fin n → ℝ}
    (hlam : 0 < lam) (hgs : 0 ≤ gs) (hgb : gs < b)
    (hBψ : 0 ≤ Bψ) (hψ : ∀ i, |ψ i| ≤ Bψ)
    (hcert : ∀ i j : Fin n, (w i - w j) ^ 2 ≤ (u i - u j) * (ψ i - ψ j))
    (hτ : (b - gs) / b ^ 2 ≤ τ)
    (M : ReversibleSpectralModel (Fin n)) :
    let s := (b - gs) / b ^ 2
    let p := s / τ
    let c := 1 - Real.exp (-lam * s)
    let Δ := 1 - Real.exp (-b * s) - (gs / lam) * c
    let Z := Real.sqrt 2 * Real.exp (-lam * s) * Bψ
    let κ := Z ^ 2 / Δ
    let Aτ := 1 - (1 - p) * Real.exp (-b * s)
    let Lτ := p * Real.exp (b * (τ - s))
    let φ := fun i : Fin n => Aτ * w i ^ 2 - c * ψ i * u i - κ * u i ^ 2 - Δ / 4
    let ℓ₁ := fun i j : Fin n =>
      (1 / 2 : ℝ) * (φ i + φ j) - 2 * Lτ * w i * w j +
        2 * κ * (1 + τ / s) * Real.exp (lam * τ) * u i * u j
    let ℓ₂ := fun i j : Fin n =>
      (1 / 2 : ℝ) * (φ i + φ j) -
        2 * κ * (τ / s) * Real.exp (lam * (τ + s)) * u i * u j
    (1 / 2 : ℝ) * (M.lagMean τ ℓ₁ + M.lagMean (τ + s) ℓ₂) ≤ 0 := by
  intro s p c Δ Z κ Aτ Lτ φ ℓ₁ ℓ₂
  have hb_pos : 0 < b := lt_of_le_of_lt hgs hgb
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hgb) (sq_pos_of_pos hb_pos)
  have hτ_pos : 0 < τ := lt_of_lt_of_le hs_pos hτ
  have hτs_nn : 0 ≤ τ + s := by linarith
  have hp0 : 0 < p := div_pos hs_pos hτ_pos
  have hp1 : p ≤ 1 := (div_le_one hτ_pos).mpr hτ
  have hΔ_pos : 0 < Δ := (aux_lag_gap_lower hlam hgs hgb).2
  set a := ∑ x : M.State, M.μ x * w (M.ℓ x) ^ 2
  set f := ∑ x : M.State, ∑ y : M.State, M.pairKernel τ x y * w (M.ℓ x) * w (M.ℓ y)
  set cψu := ∑ x : M.State, M.μ x * ψ (M.ℓ x) * u (M.ℓ x)
  set E := (∑ x : M.State, M.μ x * u (M.ℓ x) ^ 2) -
      (1 + τ / s) * Real.exp (lam * τ) *
        (∑ x : M.State, ∑ y : M.State, M.pairKernel τ x y * u (M.ℓ x) * u (M.ℓ y)) +
      (τ / s) * Real.exp (lam * (τ + s)) *
        (∑ x : M.State, ∑ y : M.State, M.pairKernel (τ + s) x y * u (M.ℓ x) * u (M.ℓ y))
  -- Exact algebraic expansion of the fair-lag mean
  have hexp_mean :
      (1 / 2 : ℝ) * (M.lagMean τ ℓ₁ + M.lagMean (τ + s) ℓ₂) =
        Aτ * a - Lτ * f - c * cψu - κ * E - Δ / 4 := by
    have hphi_J : ∀ t ≥ 0,
        (∑ x : M.State, ∑ y : M.State,
            M.pairKernel t x y * ((1 / 2 : ℝ) * (φ (M.ℓ x) + φ (M.ℓ y)))) =
          ∑ x : M.State, M.μ x * φ (M.ℓ x) := by
      intro t ht
      have hsp : ∀ x y : M.State,
          M.pairKernel t x y * ((1 / 2 : ℝ) * (φ (M.ℓ x) + φ (M.ℓ y))) =
            (1 / 2 : ℝ) * (M.pairKernel t x y * φ (M.ℓ x)) +
              (1 / 2 : ℝ) * (M.pairKernel t x y * φ (M.ℓ y)) := fun x y => by ring
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hL : (∑ x : M.State, ∑ y : M.State, M.pairKernel t x y * φ (M.ℓ x)) =
          ∑ x : M.State, M.μ x * φ (M.ℓ x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul]
        unfold ReversibleSpectralModel.pairKernel
        rw [M.hpair_row t ht x]
      have hR : (∑ x : M.State, ∑ y : M.State, M.pairKernel t x y * φ (M.ℓ y)) =
          ∑ y : M.State, M.μ y * φ (M.ℓ y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, M.pairKernel_col ht y]
      rw [hL, hR]; ring
    have hphi_sum :
        (∑ x : M.State, M.μ x * φ (M.ℓ x)) =
          Aτ * a - c * cψu - κ * (∑ x : M.State, M.μ x * u (M.ℓ x) ^ 2) - Δ / 4 := by
      have hx : ∀ x : M.State,
          M.μ x * φ (M.ℓ x) =
            Aτ * (M.μ x * w (M.ℓ x) ^ 2) - c * (M.μ x * ψ (M.ℓ x) * u (M.ℓ x)) -
              κ * (M.μ x * u (M.ℓ x) ^ 2) - (Δ / 4) * M.μ x := fun x => by dsimp only [φ]; ring
      simp_rw [hx, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [M.hμ_sum, mul_one]
    have h1 : M.lagMean τ ℓ₁ =
        (∑ x : M.State, M.μ x * φ (M.ℓ x)) - 2 * Lτ * f +
          2 * κ * (1 + τ / s) * Real.exp (lam * τ) *
            (∑ x : M.State, ∑ y : M.State, M.pairKernel τ x y * u (M.ℓ x) * u (M.ℓ y)) := by
      unfold ReversibleSpectralModel.lagMean
      have hsp : ∀ x y : M.State,
          M.pairKernel τ x y * ℓ₁ (M.ℓ x) (M.ℓ y) =
            M.pairKernel τ x y * ((1 / 2 : ℝ) * (φ (M.ℓ x) + φ (M.ℓ y))) -
              (2 * Lτ) * (M.pairKernel τ x y * w (M.ℓ x) * w (M.ℓ y)) +
              (2 * κ * (1 + τ / s) * Real.exp (lam * τ)) *
                (M.pairKernel τ x y * u (M.ℓ x) * u (M.ℓ y)) := fun x y => by dsimp only [ℓ₁]; ring
      simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hphi_J τ (le_of_lt hτ_pos)]
    have h2 : M.lagMean (τ + s) ℓ₂ =
        (∑ x : M.State, M.μ x * φ (M.ℓ x)) -
          2 * κ * (τ / s) * Real.exp (lam * (τ + s)) *
            (∑ x : M.State, ∑ y : M.State, M.pairKernel (τ + s) x y * u (M.ℓ x) * u (M.ℓ y)) := by
      unfold ReversibleSpectralModel.lagMean
      have hsp : ∀ x y : M.State,
          M.pairKernel (τ + s) x y * ℓ₂ (M.ℓ x) (M.ℓ y) =
            M.pairKernel (τ + s) x y * ((1 / 2 : ℝ) * (φ (M.ℓ x) + φ (M.ℓ y))) -
              (2 * κ * (τ / s) * Real.exp (lam * (τ + s))) *
                (M.pairKernel (τ + s) x y * u (M.ℓ x) * u (M.ℓ y)) := fun x y => by
        dsimp only [ℓ₂]; ring
      simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hphi_J (τ + s) hτs_nn]
    rw [h1, h2, hphi_sum]
    dsimp only [E]
    ring
  rw [hexp_mean]
  -- Spectral expression for E via G_p
  have hE_spec : E = ∑ m : M.Mode, (M.coeff u m) ^ 2 * Gp p (Real.exp (lam * τ - τ * M.rate m)) := by
    have hu_norm : (∑ x : M.State, M.μ x * u (M.ℓ x) ^ 2) = ∑ m : M.Mode, (M.coeff u m) ^ 2 := by
      have h := M.hcomplete (M.lift u)
      have heq : (∑ x : M.State, M.μ x * u (M.ℓ x) ^ 2) = piNormSq M.μ (M.lift u) := by
        unfold piNormSq piInner ReversibleSpectralModel.lift
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [heq, h]; rfl
    have hcov1 := M.lag_cov_spectral τ u u
    have hcov2 := M.lag_cov_spectral (τ + s) u u
    dsimp only [E]
    rw [hu_norm, hcov1, hcov2, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hinvp : 1 / p = τ / s := by dsimp only [p]; rw [one_div_div]
    have hx_pos : 0 < Real.exp (lam * τ - τ * M.rate m) := Real.exp_pos _
    have he1 : Real.exp (lam * τ) * Real.exp (-τ * M.rate m) =
        Real.exp (lam * τ - τ * M.rate m) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (lam * (τ + s)) * Real.exp (-(τ + s) * M.rate m) =
        (Real.exp (lam * τ - τ * M.rate m)) ^ (1 + p) := by
      rw [Real.rpow_def_of_pos hx_pos, Real.log_exp, ← Real.exp_add]
      congr 1
      dsimp only [p]
      have hc : s / τ * τ = s := div_mul_cancel₀ s (ne_of_gt hτ_pos)
      calc
        lam * (τ + s) + -(τ + s) * M.rate m
            = (lam - M.rate m) * (τ + s / τ * τ) := by rw [hc]; ring
        _ = (lam * τ - τ * M.rate m) * (1 + s / τ) := by ring
    unfold Gp
    rw [hinvp, ← he2, ← he1]
    have hdivp : (Real.exp (lam * (τ + s)) * Real.exp (-(τ + s) * M.rate m)) / p =
        (τ / s) * (Real.exp (lam * (τ + s)) * Real.exp (-(τ + s) * M.rate m)) := by
      rw [div_eq_mul_inv, show p⁻¹ = 1 / p from (one_div p).symm, hinvp]; ring
    rw [hdivp]
    ring
  have hE_nn : 0 ≤ E := by
    rw [hE_spec]
    refine Finset.sum_nonneg fun m _ =>
      mul_nonneg (sq_nonneg _) (Gp_ineq hp0 hp1 (le_of_lt (Real.exp_pos _))).2
  -- Certificate at lag s + G_p saturation bound
  have hcert_s := M.certificate_lag_le hcert (le_of_lt hs_pos)
  have hsat :
      (∑ m : M.Mode, (1 - Real.exp (-s * M.rate m)) * M.coeff ψ m * M.coeff u m) ≤
        c * cψu + Z * Real.sqrt E := by
    have hsplit :
        (∑ m : M.Mode, (1 - Real.exp (-s * M.rate m)) * M.coeff ψ m * M.coeff u m) =
          c * cψu +
            ∑ m : M.Mode, M.coeff ψ m *
              ((Real.exp (-lam * s) - Real.exp (-s * M.rate m)) * M.coeff u m) := by
      have hcψu_spec : cψu = ∑ m : M.Mode, M.coeff ψ m * M.coeff u m := M.parseval_inner ψ u
      rw [hcψu_spec, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [c]; ring
    rw [hsplit]
    have hcs := abs_piInner_le_sqrt (π := fun _ : M.Mode => (1 : ℝ)) (fun _ => by norm_num)
        (fun m => M.coeff ψ m)
        (fun m => (Real.exp (-lam * s) - Real.exp (-s * M.rate m)) * M.coeff u m)
    have hinner_eq :
        piInner (fun _ : M.Mode => (1 : ℝ)) (fun m => M.coeff ψ m)
            (fun m => (Real.exp (-lam * s) - Real.exp (-s * M.rate m)) * M.coeff u m) =
          ∑ m : M.Mode, M.coeff ψ m *
            ((Real.exp (-lam * s) - Real.exp (-s * M.rate m)) * M.coeff u m) := by
      unfold piInner
      refine Finset.sum_congr rfl fun m _ => by ring
    have hnorm_psi :
        piNormSq (fun _ : M.Mode => (1 : ℝ)) (fun m => M.coeff ψ m) ≤ Bψ ^ 2 := by
      have heq : piNormSq (fun _ : M.Mode => (1 : ℝ)) (fun m => M.coeff ψ m) =
          piNormSq M.μ (M.lift ψ) := by
        rw [M.hcomplete (M.lift ψ)]
        unfold piNormSq ReversibleSpectralModel.coeff piInner
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [heq]
      exact M.lift_normSq_le_bound hψ
    have hnorm_u :
        piNormSq (fun _ : M.Mode => (1 : ℝ))
            (fun m => (Real.exp (-lam * s) - Real.exp (-s * M.rate m)) * M.coeff u m) ≤
          2 * Real.exp (-lam * s) ^ 2 * E := by
      rw [hE_spec, Finset.mul_sum]
      unfold piNormSq piInner
      refine Finset.sum_le_sum fun m _ => ?_
      have hx_pos : 0 < Real.exp (lam * τ - τ * M.rate m) := Real.exp_pos _
      have hrpow : (Real.exp (lam * τ - τ * M.rate m)) ^ p =
          Real.exp (lam * s - s * M.rate m) := by
        rw [Real.rpow_def_of_pos hx_pos, Real.log_exp]
        congr 1
        dsimp only [p]
        have hc : s / τ * τ = s := div_mul_cancel₀ s (ne_of_gt hτ_pos)
        calc
          (lam * τ - τ * M.rate m) * (s / τ) = (s / τ * τ) * (lam - M.rate m) := by ring
          _ = s * (lam - M.rate m) := by rw [hc]
          _ = lam * s - s * M.rate m := by ring
      have hGp := (Gp_ineq hp0 hp1 (le_of_lt hx_pos)).1
      rw [hrpow] at hGp
      have hfactor : Real.exp (-lam * s) - Real.exp (-s * M.rate m) =
          Real.exp (-lam * s) * (1 - Real.exp (lam * s - s * M.rate m)) := by
        have he : Real.exp (-lam * s) * Real.exp (lam * s - s * M.rate m) =
            Real.exp (-s * M.rate m) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have hL : 1 * ((Real.exp (-lam * s) - Real.exp (-s * M.rate m)) * M.coeff u m) *
          ((Real.exp (-lam * s) - Real.exp (-s * M.rate m)) * M.coeff u m) =
          (Real.exp (-lam * s) ^ 2 * M.coeff u m ^ 2) *
            (1 - Real.exp (lam * s - s * M.rate m)) ^ 2 := by
        rw [hfactor]; ring
      rw [hL]
      have hnn : 0 ≤ Real.exp (-lam * s) ^ 2 * M.coeff u m ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      calc
        (Real.exp (-lam * s) ^ 2 * M.coeff u m ^ 2) * (1 - Real.exp (lam * s - s * M.rate m)) ^ 2
            ≤ (Real.exp (-lam * s) ^ 2 * M.coeff u m ^ 2) *
                (2 * Gp p (Real.exp (lam * τ - τ * M.rate m))) :=
              mul_le_mul_of_nonneg_left hGp hnn
        _ = 2 * Real.exp (-lam * s) ^ 2 *
              (M.coeff u m ^ 2 * Gp p (Real.exp (lam * τ - τ * M.rate m))) := by ring
    have hsqrt1 : Real.sqrt (piNormSq (fun _ : M.Mode => (1 : ℝ)) (fun m => M.coeff ψ m)) ≤ Bψ := by
      calc
        Real.sqrt _ ≤ Real.sqrt (Bψ ^ 2) := Real.sqrt_le_sqrt hnorm_psi
        _ = Bψ := Real.sqrt_sq hBψ
    have hsqrt2 :
        Real.sqrt (piNormSq (fun _ : M.Mode => (1 : ℝ))
          (fun m => (Real.exp (-lam * s) - Real.exp (-s * M.rate m)) * M.coeff u m)) ≤
          Real.sqrt 2 * Real.exp (-lam * s) * Real.sqrt E := by
      calc
        Real.sqrt _ ≤ Real.sqrt ((2 * Real.exp (-lam * s) ^ 2) * E) := Real.sqrt_le_sqrt hnorm_u
        _ = Real.sqrt (2 * Real.exp (-lam * s) ^ 2) * Real.sqrt E :=
            Real.sqrt_mul (mul_nonneg (by norm_num) (sq_nonneg _)) E
        _ = (Real.sqrt 2 * Real.sqrt (Real.exp (-lam * s) ^ 2)) * Real.sqrt E := by
            rw [Real.sqrt_mul (by norm_num)]
        _ = Real.sqrt 2 * Real.exp (-lam * s) * Real.sqrt E := by
            rw [Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    have hbound :
        ∑ m : M.Mode, M.coeff ψ m *
            ((Real.exp (-lam * s) - Real.exp (-s * M.rate m)) * M.coeff u m) ≤
          Z * Real.sqrt E := by
      have hle1 := le_trans (le_abs_self _) hcs
      rw [hinner_eq] at hle1
      have hmul := mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) hBψ
      have hrew : Bψ * (Real.sqrt 2 * Real.exp (-lam * s) * Real.sqrt E) = Z * Real.sqrt E := by
        dsimp only [Z]; ring
      linarith
    linarith
  -- Fast termwise linear bound
  have hfast :
      (∑ m : M.Mode, Real.exp (-s * M.rate m) * (M.coeff w m) ^ 2) ≤
        (1 - p) * Real.exp (-b * s) * a + Lτ * f := by
    have ha_spec : a = ∑ m : M.Mode, (M.coeff w m) ^ 2 := by
      have h := M.hcomplete (M.lift w)
      have heq : a = piNormSq M.μ (M.lift w) := by
        unfold a piNormSq piInner ReversibleSpectralModel.lift
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [heq, h]; rfl
    have hf_spec : f = ∑ m : M.Mode, Real.exp (-τ * M.rate m) * (M.coeff w m) ^ 2 := by
      dsimp only [f]
      rw [M.lag_cov_spectral τ w w]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [ha_spec, hf_spec, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have hs_eq : s = p * τ := (div_mul_cancel₀ s (ne_of_gt hτ_pos)).symm
    have hpt := spectral_exp_linear_bound (le_of_lt hp0) hp1 hs_eq (M.rate m) (b := b)
    have hmul := mul_le_mul_of_nonneg_right hpt (sq_nonneg (M.coeff w m))
    calc
      Real.exp (-s * M.rate m) * M.coeff w m ^ 2
          ≤ ((1 - p) * Real.exp (-b * s) +
              p * Real.exp (b * (τ - s)) * Real.exp (-τ * M.rate m)) * M.coeff w m ^ 2 := hmul
      _ = (1 - p) * Real.exp (-b * s) * M.coeff w m ^ 2 +
            Lτ * (Real.exp (-τ * M.rate m) * M.coeff w m ^ 2) := by dsimp only [Lτ]; ring
  have hyoung : Z * Real.sqrt E ≤ κ * E + Δ / 4 :=
    young_sqrt_bound hΔ_pos hE_nn
  have ha_eq : piNormSq M.μ (M.lift w) = a := by
    unfold piNormSq piInner ReversibleSpectralModel.lift a
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [ha_eq] at hcert_s
  have hA_eq : Aτ * a = a - (1 - p) * Real.exp (-b * s) * a := by
    dsimp only [Aτ]; ring
  rw [hA_eq]
  linarith

end GeneralTwoGapScores

end NonnormalObservationCost
