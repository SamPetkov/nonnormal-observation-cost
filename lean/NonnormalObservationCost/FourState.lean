import NonnormalObservationCost.OrderedCompletion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The explicit four-state generator `Q₄`, its comparator `B`, and Proposition 4.1

This module formalizes Section 4 of Samuil Petkov's paper
*Observation cost of nonequilibrium in nonnormal networks: a matched exponent for an explicit
four-state generator* (Hexagon 2611.00661v1), together with the row-KL semigroup bound of
Section 6.2:

* Explicit definitions of `Q4`, `u4 = (-10, -1, 2, 9)`, uniform `pi4`, projectors `Pi4`, `U4`,
  `F4`, residual damping `beta4 = 254 / 103`, squared frequency `omega2_4 = 3887 / 424360`,
  birth--death comparator `B4`, and relaxation rates `gamma4`, `Gamma4`;
* Generator properties, uniform stationarity, strict off-diagonal positivity, two-sided slow
  eigenvector `Q4 u = Q4ᵀ u = -u`, nonnormality `Q4 * Q4ᵀ ≠ Q4ᵀ * Q4`, fast-subspace quadratic
  identity `((Q4 + β I)² + ω² I) F = 0`, and both exact characteristic polynomials;
* Exact agreement `completionGenerator pi4 u4 1 = B4`, spectral decomposition of `B4` on `F4`,
  strict ordering `2 < gamma4 < beta4 < Gamma4`, normalized `gamma4`-eigenvector `w4`, and
  verification that the restricted spectral gap of `-B4` on `{1, u}⊥` equals `gamma4`;
* Explicit semigroups `semigroupQ4` (Eq. (2)) and `semigroupB4`, verified as solutions to the
  exact matrix ODEs, the upper approximation bound `‖e^{tQ₄} - e^{tB}‖_max ≤ 15 e^{-γt}`
  (Eq. (3)), and the row-KL bound `D_KL(e^{tQ₄}(i,·) ‖ e^{tB}(i,·)) ≤ 7200 e^{-2γt}` for `t ≥ 6`;
* **Proposition 4.1 (`prop_obstruction`)**: exact `(v, z)` certificate with all six slacks and
  the universal bound `⟨v, -R v⟩_π / ‖v‖_π² ≤ 42611 / 17745 < β` for every uniform-reversible
  four-state generator `R` retaining `R u = -u`.
-/

namespace NonnormalObservationCost

open scoped Matrix

section ExplicitDefinitions

/-- Uniform stationary distribution `π = (1/4, 1/4, 1/4, 1/4)` on four states. -/
noncomputable def pi4 (_ : Fin 4) : ℝ := 1 / 4

/-- Strictly increasing slow eigenvector `u = (-10, -1, 2, 9)ᵀ`. -/
def u4 (i : Fin 4) : ℝ :=
  match i.1 with
  | 0 => -10
  | 1 => -1
  | 2 => 2
  | _ => 9

/-- Integer numerator entries `383160 * Q₄` from Section 4. -/
def Q4Raw (i j : Fin 4) : ℝ :=
  match i.1 with
  | 0 => match j.1 with
    | 0 => -357728 | 1 => 295735  | 2 => 1126    | _ => 60867
  | 1 => match j.1 with
    | 0 => 160327  | 1 => -767390 | 2 => 606361  | _ => 702
  | 2 => match j.1 with
    | 0 => 194566  | 1 => 238825  | 2 => -759812 | _ => 326421
  | _ => match j.1 with
    | 0 => 2835    | 1 => 232830  | 2 => 152325  | _ => -387990

/-- Explicit nonnormal four-state generator `Q₄`. -/
noncomputable def Q4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => Q4Raw i j / 383160

/-- Rank-1 stationary projector `Π = (1/4) 1 1ᵀ`. -/
noncomputable def Pi4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun _ _ => 1 / 4

/-- Rank-1 slow-mode projector `U = u uᵀ / 186`. -/
noncomputable def U4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => u4 i * u4 j / 186

/-- Rank-2 fast-subspace orthogonal projector `F = I - Π - U`. -/
noncomputable def F4 : Matrix (Fin 4) (Fin 4) ℝ :=
  1 - Pi4 - U4

/-- Residual damping rate `β = 254 / 103` of `Q₄`. -/
noncomputable def beta4 : ℝ := 254 / 103

/-- Squared oscillation frequency `ω² = 3887 / 424360` of `Q₄`. -/
noncomputable def omega2_4 : ℝ := 3887 / 424360

/-- Oscillation frequency `ω = √(3887 / 424360)` of `Q₄`. -/
noncomputable def omega4 : ℝ := Real.sqrt omega2_4

/-- Auxiliary fast-block operator `K₄ = (Q₄ + β I) F`. -/
noncomputable def K4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (Q4 + beta4 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * F4

/-- Entries of the symmetric birth--death comparator `B` with consecutive rates `10/9, 11/3, 9/7`. -/
noncomputable def B4Raw (i j : Fin 4) : ℝ :=
  match i.1 with
  | 0 => match j.1 with
    | 0 => -10 / 9 | 1 => 10 / 9   | 2 => 0         | _ => 0
  | 1 => match j.1 with
    | 0 => 10 / 9  | 1 => -43 / 9  | 2 => 11 / 3    | _ => 0
  | 2 => match j.1 with
    | 0 => 0       | 1 => 11 / 3   | 2 => -104 / 21 | _ => 9 / 7
  | _ => match j.1 with
    | 0 => 0       | 1 => 0        | 2 => 9 / 7     | _ => -9 / 7

/-- Reversible birth--death comparator `B` on four states. -/
noncomputable def B4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of B4Raw

/-- Next relaxation rate `γ = (701 - √158761) / 126` of `B`. -/
noncomputable def gamma4 : ℝ := (701 - Real.sqrt 158761) / 126

/-- Largest relaxation rate `Γ = (701 + √158761) / 126` of `B`. -/
noncomputable def Gamma4 : ℝ := (701 + Real.sqrt 158761) / 126

/-- Spectral projector of `B` onto the `-γ` eigenspace. -/
noncomputable def W_gamma4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (Gamma4 - gamma4)) • (Gamma4 • F4 + B4 * F4)

/-- Spectral projector of `B` onto the `-Γ` eigenspace. -/
noncomputable def W_Gamma4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (Gamma4 - gamma4)) • (-gamma4 • F4 - B4 * F4)

/-- Unnormalized closed-form `γ`-eigenvector of `B`: `(70, 70 - 63γ, 90γ - 290, 150 - 27γ)ᵀ`. -/
noncomputable def wGammaRaw (i : Fin 4) : ℝ :=
  match i.1 with
  | 0 => 70
  | 1 => 70 - 63 * gamma4
  | 2 => 90 * gamma4 - 290
  | _ => 150 - 27 * gamma4

/-- Normalized `γ`-eigenvector `w` of `B` with `‖w‖_π = 1` (Sections 5--6). -/
noncomputable def w4 (i : Fin 4) : ℝ :=
  wGammaRaw i / Real.sqrt (piNormSq pi4 wGammaRaw)

/-- Obstruction test vector `v = (-32, 37, 34, -39)ᵀ` of Proposition 4.1. -/
def vObs (i : Fin 4) : ℝ :=
  match i.1 with
  | 0 => -32
  | 1 => 37
  | 2 => 34
  | _ => -39

/-- Obstruction certificate vector `z = (0, 529, 532, 9053/7)ᵀ` of Proposition 4.1. -/
noncomputable def zObs (i : Fin 4) : ℝ :=
  match i.1 with
  | 0 => 0
  | 1 => 529
  | 2 => 532
  | _ => 9053 / 7

end ExplicitDefinitions

section BasicFourStateIdentities

lemma pi4_isProbVec : IsProbVec pi4 := by
  constructor
  · intro i; unfold pi4; norm_num
  · rw [Fin.sum_univ_four]; unfold pi4; norm_num

lemma u4_strictMono : StrictMono u4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [u4] <;> norm_num

lemma u4_mean_zero : ∑ i : Fin 4, pi4 i * u4 i = 0 := by
  rw [Fin.sum_univ_four]
  simp only [pi4, u4]
  norm_num

lemma u4_normSq : piNormSq pi4 u4 = 186 / 4 := by
  unfold piNormSq piInner
  rw [Fin.sum_univ_four]
  simp only [pi4, u4]
  norm_num

lemma omega2_4_pos : 0 < omega2_4 := by
  unfold omega2_4; norm_num

lemma omega4_pos : 0 < omega4 :=
  Real.sqrt_pos.mpr omega2_4_pos

lemma omega4_sq : omega4 ^ 2 = omega2_4 :=
  Real.sq_sqrt (le_of_lt omega2_4_pos)

lemma one_div_omega4_lt_twelve : 1 / omega4 < 12 := by
  have hsq : (1 / 12 : ℝ) ^ 2 < omega2_4 := by unfold omega2_4; norm_num
  have hlt : 1 / 12 < omega4 := by
    have h1 : 0 < (1 / 12 : ℝ) := by norm_num
    nlinarith [omega4_sq, omega4_pos]
  rw [div_lt_iff₀ omega4_pos]
  linarith

lemma Q4_offdiag_pos : ∀ i j : Fin 4, i ≠ j → 0 < Q4 i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp only [Q4, Q4Raw, Matrix.of_apply]; norm_num)

lemma Q4_row_sum_zero : ∀ i : Fin 4, ∑ j : Fin 4, Q4 i j = 0 := by
  intro i
  fin_cases i <;> rw [Fin.sum_univ_four] <;>
    simp only [Q4, Q4Raw, Matrix.of_apply] <;> norm_num

lemma Q4_col_sum_zero : ∀ j : Fin 4, ∑ i : Fin 4, Q4 i j = 0 := by
  intro j
  fin_cases j <;> rw [Fin.sum_univ_four] <;>
    simp only [Q4, Q4Raw, Matrix.of_apply] <;> norm_num

theorem Q4_isRowGenerator : IsRowGenerator Q4 :=
  ⟨fun i j hij => le_of_lt (Q4_offdiag_pos i j hij), Q4_row_sum_zero⟩

theorem Q4_isStationary : IsStationary pi4 Q4 := by
  intro j
  simp only [pi4, ← Finset.mul_sum, Q4_col_sum_zero j, mul_zero]

theorem Q4_mulVec_u4 : Q4.mulVec u4 = fun i => -u4 i := by
  funext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Q4, Q4Raw, u4, Matrix.of_apply] <;>
    norm_num

theorem Q4_transpose_mulVec_u4 : Q4ᵀ.mulVec u4 = fun i => -u4 i := by
  funext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Q4, Q4Raw, u4,
               Matrix.transpose_apply, Matrix.of_apply] <;>
    norm_num

theorem Q4_not_normal : Q4 * Q4ᵀ ≠ Q4ᵀ * Q4 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
             Q4, Q4Raw, Matrix.of_apply] at h00
  norm_num at h00

lemma Pi4_add_U4_add_F4 : Pi4 + U4 + F4 = 1 := by
  ext i j
  simp only [F4, Matrix.add_apply, Matrix.sub_apply]
  ring

lemma Pi4_mul_Pi4 : Pi4 * Pi4 = Pi4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Pi4, Matrix.of_apply] <;> norm_num

lemma U4_mul_U4 : U4 * U4 = U4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, U4, u4, Matrix.of_apply] <;> norm_num

lemma Pi4_mul_U4 : Pi4 * U4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Pi4, U4, u4,
               Matrix.of_apply, Matrix.zero_apply] <;> norm_num

lemma U4_mul_Pi4 : U4 * Pi4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Pi4, U4, u4,
               Matrix.of_apply, Matrix.zero_apply] <;> norm_num

lemma Pi4_mul_F4 : Pi4 * F4 = 0 := by
  unfold F4
  rw [mul_sub, mul_sub, mul_one, Pi4_mul_Pi4, Pi4_mul_U4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.zero_apply]
  ring

lemma F4_mul_Pi4 : F4 * Pi4 = 0 := by
  unfold F4
  rw [sub_mul, sub_mul, one_mul, Pi4_mul_Pi4, U4_mul_Pi4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.zero_apply]
  ring

lemma U4_mul_F4 : U4 * F4 = 0 := by
  unfold F4
  rw [mul_sub, mul_sub, mul_one, U4_mul_Pi4, U4_mul_U4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.zero_apply]
  ring

lemma F4_mul_U4 : F4 * U4 = 0 := by
  unfold F4
  rw [sub_mul, sub_mul, one_mul, Pi4_mul_U4, U4_mul_U4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.zero_apply]
  ring

lemma F4_mul_F4 : F4 * F4 = F4 := by
  unfold F4
  simp only [sub_mul, mul_sub, one_mul, mul_one, Pi4_mul_Pi4, Pi4_mul_U4, U4_mul_Pi4, U4_mul_U4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.zero_apply]
  ring

lemma Q4_mul_Pi4 : Q4 * Pi4 = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Pi4, Matrix.of_apply, Matrix.zero_apply]
  rw [← Finset.sum_mul, Q4_row_sum_zero i, zero_mul]

lemma Pi4_mul_Q4 : Pi4 * Q4 = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Pi4, Matrix.of_apply, Matrix.zero_apply]
  rw [← Finset.mul_sum, Q4_col_sum_zero j, mul_zero]

lemma Q4_mul_U4 : Q4 * U4 = -U4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_four,
               Q4, Q4Raw, U4, u4, Matrix.of_apply] <;> norm_num

lemma U4_mul_Q4 : U4 * Q4 = -U4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_four,
               Q4, Q4Raw, U4, u4, Matrix.of_apply] <;> norm_num

lemma Q4_mul_F4_eq_F4_mul_Q4 : Q4 * F4 = F4 * Q4 := by
  unfold F4
  rw [mul_sub, mul_sub, sub_mul, sub_mul, mul_one, one_mul,
      Q4_mul_Pi4, Pi4_mul_Q4, Q4_mul_U4, U4_mul_Q4]

/-- Exact fast-subspace quadratic identity `[(Q₄ + β I)² + ω² I] F = 0` (Section 4). -/
theorem Q4_fast_quadratic :
    ((Q4 + beta4 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ^ 2 +
      omega2_4 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * F4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
          Q4, Q4Raw, F4, Pi4, U4, u4, beta4, omega2_4] <;>
    norm_num

end BasicFourStateIdentities

section CharacteristicPolynomials

/-- Explicit 4×4 determinant expansion along the first row. -/
lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs0 : Fin.succ (0 : Fin 3) = 1 := by decide
  have hs1 : Fin.succ (1 : Fin 3) = 2 := by decide
  have hs2 : Fin.succ (2 : Fin 3) = 3 := by decide
  have ha00 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have ha01 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have ha02 : (0 : Fin 4).succAbove 2 = 3 := by decide
  have ha10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have ha11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have ha12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have ha20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have ha21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have ha22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have ha30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have ha31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have ha32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := by decide
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := by decide
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := by decide
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := by decide
  simp only [hs0, hs1, hs2, ha00, ha01, ha02, ha10, ha11, ha12,
             ha20, ha21, ha22, ha30, ha31, ha32, hv0, hv1, hv2, hv3]
  ring

/-- Characteristic polynomial of `Q₄`: `det(x I - Q₄) = x (x + 1) ((x + β)² + ω²)`. -/
theorem Q4_charpoly (x : ℝ) :
    (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Q4).det =
      x * (x + 1) * ((x + beta4) ^ 2 + omega2_4) := by
  rw [det_fin_four]
  simp [Q4, Q4Raw, beta4, omega2_4]
  ring

/-- Characteristic polynomial of `-B`: `det(x I + B) = x (x - 1) (x² - (701/63) x + 440/21)`. -/
theorem B4_charpoly (x : ℝ) :
    (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) + B4).det =
      x * (x - 1) * (x ^ 2 - (701 / 63 : ℝ) * x + 440 / 21) := by
  rw [det_fin_four]
  simp [B4, B4Raw]
  ring

end CharacteristicPolynomials

section ComparatorAndRates

/-- Exact agreement of Lemma 3.1's general `completionGenerator` with the explicit matrix `B4`. -/
theorem completionGenerator_eq_B4 : completionGenerator pi4 u4 1 = B4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [completionGenerator, conductance, prefixSumStrict, Fin.sum_univ_four,
          pi4, u4, B4, B4Raw] <;>
    norm_num

theorem B4_isReversible : IsReversibleGenerator pi4 B4 := by
  rw [← completionGenerator_eq_B4]
  exact completionGenerator_isReversible pi4_isProbVec u4_strictMono u4_mean_zero (by norm_num)

theorem B4_symm : B4ᵀ = B4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, B4, B4Raw, Matrix.of_apply]

theorem B4_mulVec_u4 : B4.mulVec u4 = fun i => -u4 i := by
  rw [← completionGenerator_eq_B4]
  have h := completionGenerator_mulVec_u (lam := 1) pi4_isProbVec u4_strictMono u4_mean_zero
  simpa only [neg_one_mul] using h

lemma B4_mul_Pi4 : B4 * Pi4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, B4, B4Raw, Pi4,
               Matrix.of_apply, Matrix.zero_apply] <;> norm_num

lemma B4_mul_U4 : B4 * U4 = -U4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_four,
               B4, B4Raw, U4, u4, Matrix.of_apply] <;> norm_num

lemma B4_mul_F4_eq_F4_mul_B4 : B4 * F4 = F4 * B4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
          B4, B4Raw, F4, Pi4, U4, u4] <;> norm_num

lemma B4_eq_neg_U4_add_B4_mul_F4 : B4 = -U4 + B4 * F4 := by
  calc
    B4 = B4 * (Pi4 + U4 + F4) := by rw [Pi4_add_U4_add_F4, mul_one]
    _ = -U4 + B4 * F4 := by rw [mul_add, mul_add, B4_mul_Pi4, B4_mul_U4, zero_add]

lemma B4_fast_quadratic :
    (B4 * B4 + (701 / 63 : ℝ) • B4 + (440 / 21 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * F4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
          B4, B4Raw, F4, Pi4, U4, u4] <;> norm_num

lemma sqrt_158761_sq : Real.sqrt 158761 ^ 2 = 158761 :=
  Real.sq_sqrt (by norm_num)

lemma gamma4_add_Gamma4 : gamma4 + Gamma4 = 701 / 63 := by
  unfold gamma4 Gamma4; ring

lemma gamma4_mul_Gamma4 : gamma4 * Gamma4 = 440 / 21 := by
  unfold gamma4 Gamma4
  have h := sqrt_158761_sq
  nlinarith

lemma gamma4_sq : gamma4 ^ 2 = (701 / 63 : ℝ) * gamma4 - 440 / 21 := by
  have h1 := gamma4_add_Gamma4
  have h2 := gamma4_mul_Gamma4
  nlinarith

lemma Gamma4_sq : Gamma4 ^ 2 = (701 / 63 : ℝ) * Gamma4 - 440 / 21 := by
  have h1 := gamma4_add_Gamma4
  have h2 := gamma4_mul_Gamma4
  nlinarith

theorem B4_charpoly_factored (x : ℝ) :
    (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) + B4).det =
      x * (x - 1) * (x - gamma4) * (x - Gamma4) := by
  rw [B4_charpoly]
  have h1 := gamma4_add_Gamma4
  have h2 := gamma4_mul_Gamma4
  have hfac : x ^ 2 - (701 / 63 : ℝ) * x + 440 / 21 = (x - gamma4) * (x - Gamma4) := by
    rw [← h1, ← h2]; ring
  rw [hfac]; ring

/-- Strict ordering `2 < γ` (Section 4). -/
theorem two_lt_gamma4 : 2 < gamma4 := by
  unfold gamma4
  have hsq : Real.sqrt 158761 < 449 := by
    have hnn := Real.sqrt_nonneg 158761
    nlinarith [sqrt_158761_sq]
  linarith

/-- Strict ordering `γ < β = 254 / 103` (Section 4). -/
theorem gamma4_lt_beta4 : gamma4 < beta4 := by
  unfold gamma4 beta4
  have hsq : (40199 / 103 : ℝ) < Real.sqrt 158761 := by
    have hnn := Real.sqrt_nonneg 158761
    nlinarith [sqrt_158761_sq]
  linarith

/-- Strict ordering `β < Γ` (Section 4). -/
theorem beta4_lt_Gamma4 : beta4 < Gamma4 := by
  unfold beta4 Gamma4
  have hnn := Real.sqrt_nonneg 158761
  linarith

lemma gamma4_lt_Gamma4 : gamma4 < Gamma4 :=
  lt_trans gamma4_lt_beta4 beta4_lt_Gamma4

lemma W_gamma4_add_W_Gamma4 : W_gamma4 + W_Gamma4 = F4 := by
  unfold W_gamma4 W_Gamma4
  have hne : Gamma4 - gamma4 ≠ 0 := ne_of_gt (sub_pos.mpr gamma4_lt_Gamma4)
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_add]
  have hcomb : (Gamma4 * F4 i j + (B4 * F4) i j) + (-gamma4 * F4 i j - (B4 * F4) i j) =
      (Gamma4 - gamma4) * F4 i j := by ring
  rw [hcomb]
  calc
    1 / (Gamma4 - gamma4) * ((Gamma4 - gamma4) * F4 i j)
        = (1 / (Gamma4 - gamma4) * (Gamma4 - gamma4)) * F4 i j := by ring
    _ = 1 * F4 i j := by rw [div_mul_cancel₀ _ hne]
    _ = F4 i j := one_mul _

lemma B4_mul_B4_mul_F4 :
    B4 * (B4 * F4) = -(gamma4 + Gamma4) • (B4 * F4) - (gamma4 * Gamma4) • F4 := by
  have hquad := B4_fast_quadratic
  ext i j
  have hmul :
      ((B4 * B4 + (701 / 63 : ℝ) • B4 +
          (440 / 21 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * F4) i j =
        (B4 * (B4 * F4)) i j + (701 / 63 : ℝ) * (B4 * F4) i j + (440 / 21 : ℝ) * F4 i j := by
    rw [add_mul, add_mul, Matrix.add_apply, Matrix.add_apply, Matrix.mul_assoc,
        smul_mul_assoc, smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]
  rw [hquad] at hmul
  simp only [Matrix.zero_apply] at hmul
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [gamma4_add_Gamma4, gamma4_mul_Gamma4]
  linarith

lemma B4_mul_W_gamma4 : B4 * W_gamma4 = (-gamma4) • W_gamma4 := by
  unfold W_gamma4
  rw [mul_smul_comm, mul_add, mul_smul_comm, B4_mul_B4_mul_F4]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma B4_mul_W_Gamma4 : B4 * W_Gamma4 = (-Gamma4) • W_Gamma4 := by
  unfold W_Gamma4
  rw [mul_smul_comm, mul_sub, mul_smul_comm, B4_mul_B4_mul_F4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma Pi4_mul_W_gamma4 : Pi4 * W_gamma4 = 0 := by
  unfold W_gamma4
  rw [mul_smul_comm, mul_add, mul_smul_comm, Pi4_mul_F4,
      B4_mul_F4_eq_F4_mul_B4, ← Matrix.mul_assoc, Pi4_mul_F4]
  simp

lemma Pi4_mul_W_Gamma4 : Pi4 * W_Gamma4 = 0 := by
  unfold W_Gamma4
  rw [mul_smul_comm, mul_sub, mul_smul_comm, Pi4_mul_F4,
      B4_mul_F4_eq_F4_mul_B4, ← Matrix.mul_assoc, Pi4_mul_F4]
  simp

lemma U4_mul_W_gamma4 : U4 * W_gamma4 = 0 := by
  unfold W_gamma4
  rw [mul_smul_comm, mul_add, mul_smul_comm, U4_mul_F4,
      B4_mul_F4_eq_F4_mul_B4, ← Matrix.mul_assoc, U4_mul_F4]
  simp

lemma U4_mul_W_Gamma4 : U4 * W_Gamma4 = 0 := by
  unfold W_Gamma4
  rw [mul_smul_comm, mul_sub, mul_smul_comm, U4_mul_F4,
      B4_mul_F4_eq_F4_mul_B4, ← Matrix.mul_assoc, U4_mul_F4]
  simp

lemma F4_mul_W_gamma4 : F4 * W_gamma4 = W_gamma4 := by
  unfold W_gamma4
  rw [mul_smul_comm, mul_add, mul_smul_comm, F4_mul_F4,
      ← Matrix.mul_assoc, ← B4_mul_F4_eq_F4_mul_B4, Matrix.mul_assoc, F4_mul_F4]

lemma F4_mul_W_Gamma4 : F4 * W_Gamma4 = W_Gamma4 := by
  unfold W_Gamma4
  rw [mul_smul_comm, mul_sub, mul_smul_comm, F4_mul_F4,
      ← Matrix.mul_assoc, ← B4_mul_F4_eq_F4_mul_B4, Matrix.mul_assoc, F4_mul_F4]

lemma F4_symm : F4ᵀ = F4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, F4, Pi4, U4, u4] <;> norm_num

lemma W_gamma4_symm : W_gamma4ᵀ = W_gamma4 := by
  unfold W_gamma4
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, F4_symm, B4_symm, B4_mul_F4_eq_F4_mul_B4]

lemma W_Gamma4_symm : W_Gamma4ᵀ = W_Gamma4 := by
  unfold W_Gamma4
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, F4_symm, B4_symm, B4_mul_F4_eq_F4_mul_B4]

lemma W_gamma4_mul_Pi4 : W_gamma4 * Pi4 = 0 := by
  have hPi4T : Pi4ᵀ = Pi4 := by ext i j; simp [Pi4]
  rw [← W_gamma4_symm, ← hPi4T, ← Matrix.transpose_mul, Pi4_mul_W_gamma4, Matrix.transpose_zero]

lemma W_Gamma4_mul_Pi4 : W_Gamma4 * Pi4 = 0 := by
  have hPi4T : Pi4ᵀ = Pi4 := by ext i j; simp [Pi4]
  rw [← W_Gamma4_symm, ← hPi4T, ← Matrix.transpose_mul, Pi4_mul_W_Gamma4, Matrix.transpose_zero]

lemma W_gamma4_mul_U4 : W_gamma4 * U4 = 0 := by
  have hU4T : U4ᵀ = U4 := by
    ext i j; simp only [Matrix.transpose_apply, U4, Matrix.of_apply]; ring
  rw [← W_gamma4_symm, ← hU4T, ← Matrix.transpose_mul, U4_mul_W_gamma4, Matrix.transpose_zero]

lemma W_Gamma4_mul_U4 : W_Gamma4 * U4 = 0 := by
  have hU4T : U4ᵀ = U4 := by
    ext i j; simp only [Matrix.transpose_apply, U4, Matrix.of_apply]; ring
  rw [← W_Gamma4_symm, ← hU4T, ← Matrix.transpose_mul, U4_mul_W_Gamma4, Matrix.transpose_zero]

lemma W_gamma4_mul_W_gamma4 : W_gamma4 * W_gamma4 = W_gamma4 := by
  have hne : Gamma4 - gamma4 ≠ 0 := ne_of_gt (sub_pos.mpr gamma4_lt_Gamma4)
  conv_lhs => lhs; rw [show W_gamma4 = (1 / (Gamma4 - gamma4)) • (Gamma4 • F4 + B4 * F4) from rfl]
  rw [smul_mul_assoc, add_mul, smul_mul_assoc, F4_mul_W_gamma4,
      Matrix.mul_assoc, F4_mul_W_gamma4, B4_mul_W_gamma4]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  calc
    1 / (Gamma4 - gamma4) * (Gamma4 * W_gamma4 i j + -gamma4 * W_gamma4 i j)
        = (1 / (Gamma4 - gamma4) * (Gamma4 - gamma4)) * W_gamma4 i j := by ring
    _ = 1 * W_gamma4 i j := by rw [div_mul_cancel₀ _ hne]
    _ = W_gamma4 i j := one_mul _

lemma W_Gamma4_mul_W_Gamma4 : W_Gamma4 * W_Gamma4 = W_Gamma4 := by
  have hne : Gamma4 - gamma4 ≠ 0 := ne_of_gt (sub_pos.mpr gamma4_lt_Gamma4)
  conv_lhs => lhs; rw [show W_Gamma4 = (1 / (Gamma4 - gamma4)) • (-gamma4 • F4 - B4 * F4) from rfl]
  rw [smul_mul_assoc, sub_mul, smul_mul_assoc, F4_mul_W_Gamma4,
      Matrix.mul_assoc, F4_mul_W_Gamma4, B4_mul_W_Gamma4]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  calc
    1 / (Gamma4 - gamma4) * (-gamma4 * W_Gamma4 i j - -Gamma4 * W_Gamma4 i j)
        = (1 / (Gamma4 - gamma4) * (Gamma4 - gamma4)) * W_Gamma4 i j := by ring
    _ = 1 * W_Gamma4 i j := by rw [div_mul_cancel₀ _ hne]
    _ = W_Gamma4 i j := one_mul _

lemma W_gamma4_mul_W_Gamma4 : W_gamma4 * W_Gamma4 = 0 := by
  conv_lhs => rw [show W_gamma4 = (1 / (Gamma4 - gamma4)) • (Gamma4 • F4 + B4 * F4) from rfl]
  rw [smul_mul_assoc, add_mul, smul_mul_assoc, F4_mul_W_Gamma4,
      Matrix.mul_assoc, F4_mul_W_Gamma4, B4_mul_W_Gamma4]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul]
  ring

lemma W_Gamma4_mul_W_gamma4 : W_Gamma4 * W_gamma4 = 0 := by
  rw [← W_Gamma4_symm, ← W_gamma4_symm, ← Matrix.transpose_mul,
      W_gamma4_mul_W_Gamma4, Matrix.transpose_zero]

lemma B4_spectral_decomp : B4 = -U4 - gamma4 • W_gamma4 - Gamma4 • W_Gamma4 := by
  rw [B4_eq_neg_U4_add_B4_mul_F4, ← W_gamma4_add_W_Gamma4, mul_add,
      B4_mul_W_gamma4, B4_mul_W_Gamma4]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Any symmetric idempotent matrix has all entries bounded in absolute value by `1`. -/
lemma abs_entry_le_one_of_symm_idem {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hT : Pᵀ = P) (hsq : P * P = P) (i j : Fin n) :
    |P i j| ≤ 1 := by
  have hdiag : P i i = ∑ k : Fin n, (P i k) ^ 2 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hsq.symm
    rw [Matrix.mul_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : P k i = P i k := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i k) hT
      simpa only [Matrix.transpose_apply] using this
    rw [hk, sq]
  have hii_sq : (P i i) ^ 2 ≤ P i i := by
    conv_rhs => rw [hdiag]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (P i k)) (Finset.mem_univ i)
  have hii_le : P i i ≤ 1 := by nlinarith
  have hij_sq : (P i j) ^ 2 ≤ 1 := by
    have hle : (P i j) ^ 2 ≤ P i i := by
      rw [hdiag]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (P i k)) (Finset.mem_univ j)
    linarith
  have habs_sq : |P i j| ^ 2 ≤ 1 := by rw [sq_abs]; exact hij_sq
  nlinarith [abs_nonneg (P i j)]

lemma abs_W_gamma4_le_one (i j : Fin 4) : |W_gamma4 i j| ≤ 1 :=
  abs_entry_le_one_of_symm_idem W_gamma4_symm W_gamma4_mul_W_gamma4 i j

lemma abs_W_Gamma4_le_one (i j : Fin 4) : |W_Gamma4 i j| ≤ 1 :=
  abs_entry_le_one_of_symm_idem W_Gamma4_symm W_Gamma4_mul_W_Gamma4 i j

lemma wGammaRaw_eigen : B4.mulVec wGammaRaw = fun i => -gamma4 * wGammaRaw i := by
  have hsq := gamma4_sq
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B4, B4Raw, wGammaRaw] <;>
    nlinarith [hsq]

lemma wGammaRaw_orth_one : piInner pi4 (fun _ => 1) wGammaRaw = 0 := by
  unfold piInner
  rw [Fin.sum_univ_four]
  simp [pi4, wGammaRaw]
  ring

lemma wGammaRaw_orth_u4 : piInner pi4 u4 wGammaRaw = 0 := by
  unfold piInner
  rw [Fin.sum_univ_four]
  simp [pi4, u4, wGammaRaw]
  ring

lemma wGammaRaw_normSq_pos : 0 < piNormSq pi4 wGammaRaw := by
  refine piNormSq_pos_of_ne_zero pi4_isProbVec.1 ?_
  intro h
  have h0 := congrFun h 0
  simp only [wGammaRaw, Pi.zero_apply] at h0
  norm_num at h0

/-- Normalized `γ`-eigenvector `w` of `B`: `B w = -γ w`, `‖w‖_π² = 1`, `w ⊥ 1, u`. -/
theorem w4_spec :
    B4.mulVec w4 = (fun i => -gamma4 * w4 i) ∧
    piNormSq pi4 w4 = 1 ∧
    piInner pi4 (fun _ => 1) w4 = 0 ∧
    piInner pi4 u4 w4 = 0 := by
  set s := Real.sqrt (piNormSq pi4 wGammaRaw)
  have hs_def : Real.sqrt (piNormSq pi4 wGammaRaw) = s := rfl
  have hs_sq : s ^ 2 = piNormSq pi4 wGammaRaw := Real.sq_sqrt (le_of_lt wGammaRaw_normSq_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    have hmul : B4.mulVec w4 i = (B4.mulVec wGammaRaw i) / s := by
      simp only [Matrix.mulVec, dotProduct, w4, hs_def]
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, wGammaRaw_eigen]
    simp only [w4, hs_def]
    ring
  · unfold piNormSq piInner
    simp only [w4, hs_def]
    calc
      ∑ i : Fin 4, pi4 i * (wGammaRaw i / s) * (wGammaRaw i / s)
          = (∑ i : Fin 4, pi4 i * wGammaRaw i * wGammaRaw i) / s ^ 2 := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ = piNormSq pi4 wGammaRaw / piNormSq pi4 wGammaRaw := by rw [hs_sq]; rfl
      _ = 1 := div_self (ne_of_gt wGammaRaw_normSq_pos)
  · have hrew : w4 = fun i => (1 / s) * wGammaRaw i := by
      funext i; simp only [w4, hs_def]; ring
    rw [hrew, piInner_smul_right, wGammaRaw_orth_one, mul_zero]
  · have hrew : w4 = fun i => (1 / s) * wGammaRaw i := by
      funext i; simp only [w4, hs_def]; ring
    rw [hrew, piInner_smul_right, wGammaRaw_orth_u4, mul_zero]

lemma F4_mulVec_of_orth {v : Fin 4 → ℝ}
    (h1 : piInner pi4 (fun _ => 1) v = 0) (hu : piInner pi4 u4 v = 0) :
    F4.mulVec v = v := by
  have hPi : Pi4.mulVec v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi4, Matrix.of_apply, Pi.zero_apply]
    unfold piInner pi4 at h1
    simpa only [mul_one] using h1
  have hU : U4.mulVec v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, U4, Matrix.of_apply, Pi.zero_apply]
    have hsum : ∑ j : Fin 4, u4 j * v j = 0 := by
      unfold piInner pi4 at hu
      have hu' : (1 / 4 : ℝ) * ∑ j : Fin 4, u4 j * v j = 0 := by
        rw [Finset.mul_sum, ← hu]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    calc
      ∑ j : Fin 4, u4 i * u4 j / 186 * v j
          = (u4 i / 186) * ∑ j : Fin 4, u4 j * v j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hsum, mul_zero]
  unfold F4
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hPi, hU, sub_zero, sub_zero]

/-- Exact restricted spectral gap of `-B` on `X = {1, u}⊥`: for every `v ⊥ 1, u`,
`γ ‖v‖_π² ≤ ⟨v, -B v⟩_π`, with equality attained at `w4`. -/
theorem B4_restricted_gap_eq_gamma4 :
    (∀ v : Fin 4 → ℝ, piInner pi4 (fun _ => 1) v = 0 → piInner pi4 u4 v = 0 →
      gamma4 * piNormSq pi4 v ≤ dirichletForm pi4 B4 v v) ∧
    dirichletForm pi4 B4 w4 w4 = gamma4 * piNormSq pi4 w4 := by
  constructor
  · intro v h1 hu
    have hFv : F4.mulVec v = v := F4_mulVec_of_orth h1 hu
    set v1 := W_gamma4.mulVec v
    set v2 := W_Gamma4.mulVec v
    have hv_split : v = fun i => v1 i + v2 i := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.mulVec v) W_gamma4_add_W_Gamma4
      rw [Matrix.add_mulVec, hFv] at h
      exact h.symm
    have horth : piInner pi4 v1 v2 = 0 := by
      unfold piInner pi4
      have hW : (W_gamma4 * W_Gamma4).mulVec v = 0 := by
        rw [W_gamma4_mul_W_Gamma4, Matrix.zero_mulVec]
      have hsym : ∀ i k : Fin 4, W_gamma4 i k = W_gamma4 k i := fun i k => by
        have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i k) W_gamma4_symm.symm
        simpa only [Matrix.transpose_apply] using this
      have hL :
          (∑ i : Fin 4, (1 / 4 : ℝ) * v1 i * v2 i) =
            ∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
              (1 / 4 : ℝ) * v k * W_gamma4 k i * W_Gamma4 i l * v l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [v1, v2, Matrix.mulVec, dotProduct]
        calc
          (1 / 4 : ℝ) * (∑ k : Fin 4, W_gamma4 i k * v k) * (∑ l : Fin 4, W_Gamma4 i l * v l)
              = (∑ k : Fin 4, (1 / 4 : ℝ) * (W_gamma4 i k * v k)) * (∑ l : Fin 4, W_Gamma4 i l * v l) := by
                  conv_lhs => arg 1; rw [Finset.mul_sum]
          _ = ∑ k : Fin 4, ((1 / 4 : ℝ) * (W_gamma4 i k * v k)) * (∑ l : Fin 4, W_Gamma4 i l * v l) :=
                  Finset.sum_mul _ _ _
          _ = ∑ k : Fin 4, ∑ l : Fin 4, (1 / 4 : ℝ) * v k * W_gamma4 k i * W_Gamma4 i l * v l := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [hsym i k]; ring
      have hR :
          (1 / 4 : ℝ) * ∑ k : Fin 4, v k * ((W_gamma4 * W_Gamma4).mulVec v k) =
            ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4,
              (1 / 4 : ℝ) * v k * W_gamma4 k i * W_Gamma4 i l * v l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hstep :
          (∑ i : Fin 4, (1 / 4 : ℝ) * v1 i * v2 i) =
            (1 / 4 : ℝ) * ∑ k : Fin 4, v k * ((W_gamma4 * W_Gamma4).mulVec v k) := by
        rw [hL, hR]
        calc
          ∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
              (1 / 4 : ℝ) * v k * W_gamma4 k i * W_Gamma4 i l * v l
              = ∑ k : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4,
                  (1 / 4 : ℝ) * v k * W_gamma4 k i * W_Gamma4 i l * v l := Finset.sum_comm
          _ = ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4,
                  (1 / 4 : ℝ) * v k * W_gamma4 k i * W_Gamma4 i l * v l :=
                Finset.sum_congr rfl fun k _ => Finset.sum_comm
      rw [hstep, hW]
      simp
    have hnorm : piNormSq pi4 v = piNormSq pi4 v1 + piNormSq pi4 v2 := by
      unfold piNormSq
      rw [hv_split, piInner_add_left, piInner_add_right, piInner_add_right,
          piInner_comm pi4 v2 v1, horth]
      ring
    have hBv : B4.mulVec v = fun i => -gamma4 * v1 i + -Gamma4 * v2 i := by
      have hBF : B4.mulVec v = (B4 * F4).mulVec v := by rw [← Matrix.mulVec_mulVec, hFv]
      rw [hBF, ← W_gamma4_add_W_Gamma4, mul_add, B4_mul_W_gamma4, B4_mul_W_Gamma4,
          Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, v2]
    have hdir : dirichletForm pi4 B4 v v =
        gamma4 * piNormSq pi4 v1 + Gamma4 * piNormSq pi4 v2 := by
      unfold dirichletForm
      rw [hBv]
      have hneg : (fun i => -(-gamma4 * v1 i + -Gamma4 * v2 i)) =
          fun i => gamma4 * v1 i + Gamma4 * v2 i := by funext i; ring
      rw [hneg, hv_split, piInner_add_left, piInner_add_right, piInner_add_right,
          piInner_smul_right, piInner_smul_right, piInner_smul_right, piInner_smul_right,
          piInner_comm pi4 v2 v1, horth]
      unfold piNormSq
      ring
    rw [hnorm, hdir]
    have hv2_nn : 0 ≤ piNormSq pi4 v2 := piNormSq_nonneg (fun i => le_of_lt (pi4_isProbVec.1 i)) v2
    nlinarith [gamma4_lt_Gamma4]
  · unfold dirichletForm
    rw [w4_spec.1]
    have hneg : (fun i => -(-gamma4 * w4 i)) = fun i => gamma4 * w4 i := by funext i; ring
    rw [hneg, piInner_smul_right]
    rfl

end ComparatorAndRates

section SemigroupsAndRowKL

/-- Explicit semigroup `e^{t Q₄}` (Eq. (2) in the paper). -/
noncomputable def semigroupQ4 (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Pi4 + Real.exp (-t) • U4 +
    Real.exp (-beta4 * t) •
      (Real.cos (omega4 * t) • F4 + (Real.sin (omega4 * t) / omega4) • K4)

/-- Explicit semigroup `e^{t B}` of the reversible birth--death comparator `B`. -/
noncomputable def semigroupB4 (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Pi4 + Real.exp (-t) • U4 +
    Real.exp (-gamma4 * t) • W_gamma4 + Real.exp (-Gamma4 * t) • W_Gamma4

lemma Pi4_mul_K4 : Pi4 * K4 = 0 := by
  unfold K4
  rw [← Matrix.mul_assoc, mul_add, Pi4_mul_Q4, mul_smul_comm, mul_one, zero_add,
      smul_mul_assoc, Pi4_mul_F4, smul_zero]

lemma K4_mul_Pi4 : K4 * Pi4 = 0 := by
  unfold K4; rw [Matrix.mul_assoc, F4_mul_Pi4, mul_zero]

lemma U4_mul_K4 : U4 * K4 = 0 := by
  unfold K4
  rw [← Matrix.mul_assoc, mul_add, U4_mul_Q4, mul_smul_comm, mul_one,
      add_mul, neg_mul, U4_mul_F4, smul_mul_assoc, U4_mul_F4, neg_zero, smul_zero, add_zero]

lemma K4_mul_U4 : K4 * U4 = 0 := by
  unfold K4; rw [Matrix.mul_assoc, F4_mul_U4, mul_zero]

lemma F4_mul_K4 : F4 * K4 = K4 := by
  unfold K4
  rw [← Matrix.mul_assoc, mul_add, ← Q4_mul_F4_eq_F4_mul_Q4, mul_smul_comm, mul_one,
      add_mul, Matrix.mul_assoc, F4_mul_F4, smul_mul_assoc, F4_mul_F4]
  rw [add_mul, smul_mul_assoc, one_mul]

lemma K4_mul_F4 : K4 * F4 = K4 := by
  unfold K4; rw [Matrix.mul_assoc, F4_mul_F4]

lemma K4_mul_K4 : K4 * K4 = (-omega2_4) • F4 := by
  have hcomm : (Q4 + beta4 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * F4 =
      F4 * (Q4 + beta4 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    rw [add_mul, mul_add, Q4_mul_F4_eq_F4_mul_Q4, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hsq : K4 * K4 = (Q4 + beta4 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ^ 2 * F4 := by
    unfold K4
    rw [sq, Matrix.mul_assoc, ← Matrix.mul_assoc F4, ← hcomm, Matrix.mul_assoc, F4_mul_F4,
        ← Matrix.mul_assoc]
  have hq := Q4_fast_quadratic
  rw [add_mul, smul_mul_assoc, one_mul] at hq
  rw [hsq]
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hq
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
  simp only [Matrix.smul_apply, smul_eq_mul]
  linarith

lemma Q4_mul_F4_eq : Q4 * F4 = (-beta4) • F4 + K4 := by
  unfold K4
  rw [add_mul, smul_mul_assoc, one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma Q4_mul_K4_eq : Q4 * K4 = (-beta4) • K4 - omega2_4 • F4 := by
  have h : (Q4 + beta4 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * K4 = K4 * K4 := by
    conv_rhs => lhs; unfold K4
    rw [Matrix.mul_assoc, F4_mul_K4]
  rw [add_mul, smul_mul_assoc, one_mul, K4_mul_K4] at h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linarith

theorem semigroupQ4_zero : semigroupQ4 0 = 1 := by
  unfold semigroupQ4
  simp only [neg_zero, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, zero_div,
             one_smul, zero_smul, add_zero]
  exact Pi4_add_U4_add_F4

theorem semigroupQ4_add (s t : ℝ) : semigroupQ4 (s + t) = semigroupQ4 s * semigroupQ4 t := by
  set cs := Real.cos (omega4 * s)
  set ss := Real.sin (omega4 * s) / omega4
  set ct := Real.cos (omega4 * t)
  set st := Real.sin (omega4 * t) / omega4
  have hFpart :
      (cs • F4 + ss • K4) * (ct • F4 + st • K4) =
        (cs * ct - omega2_4 * ss * st) • F4 + (cs * st + ss * ct) • K4 := by
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, F4_mul_F4,
        smul_mul_assoc, mul_smul_comm, F4_mul_K4,
        smul_mul_assoc, mul_smul_comm, K4_mul_F4,
        smul_mul_assoc, mul_smul_comm, K4_mul_K4]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcos : cs * ct - omega2_4 * ss * st = Real.cos (omega4 * (s + t)) := by
    have hmul : omega4 * (s + t) = omega4 * s + omega4 * t := by ring
    rw [hmul, Real.cos_add]
    have hne : omega4 ≠ 0 := ne_of_gt omega4_pos
    have hsq : omega2_4 = omega4 ^ 2 := omega4_sq.symm
    dsimp only [cs, ss, ct, st]
    rw [hsq]
    have hc : omega4 ^ 2 * (Real.sin (omega4 * s) / omega4) * (Real.sin (omega4 * t) / omega4) =
        Real.sin (omega4 * s) * Real.sin (omega4 * t) := by
      have h1 : Real.sin (omega4 * s) / omega4 * omega4 = Real.sin (omega4 * s) :=
        div_mul_cancel₀ _ hne
      have h2 : Real.sin (omega4 * t) / omega4 * omega4 = Real.sin (omega4 * t) :=
        div_mul_cancel₀ _ hne
      calc
        omega4 ^ 2 * (Real.sin (omega4 * s) / omega4) * (Real.sin (omega4 * t) / omega4)
            = (Real.sin (omega4 * s) / omega4 * omega4) *
                (Real.sin (omega4 * t) / omega4 * omega4) := by ring
        _ = Real.sin (omega4 * s) * Real.sin (omega4 * t) := by rw [h1, h2]
    linarith
  have hsin : cs * st + ss * ct = Real.sin (omega4 * (s + t)) / omega4 := by
    have hmul : omega4 * (s + t) = omega4 * s + omega4 * t := by ring
    rw [hmul, Real.sin_add]
    dsimp only [cs, ss, ct, st]
    ring
  unfold semigroupQ4
  have hPiF : Pi4 * (ct • F4 + st • K4) = 0 := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, Pi4_mul_F4, Pi4_mul_K4]; simp
  have hFPi : (cs • F4 + ss • K4) * Pi4 = 0 := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, F4_mul_Pi4, K4_mul_Pi4]; simp
  have hUF : U4 * (ct • F4 + st • K4) = 0 := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, U4_mul_F4, U4_mul_K4]; simp
  have hFU : (cs • F4 + ss • K4) * U4 = 0 := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, F4_mul_U4, K4_mul_U4]; simp
  have hexp1 : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-beta4 * (s + t)) = Real.exp (-beta4 * s) * Real.exp (-beta4 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  set Ms := cs • F4 + ss • K4
  set Mt := ct • F4 + st • K4
  change Pi4 + Real.exp (-(s + t)) • U4 +
      Real.exp (-beta4 * (s + t)) •
        (Real.cos (omega4 * (s + t)) • F4 + (Real.sin (omega4 * (s + t)) / omega4) • K4) =
    (Pi4 + Real.exp (-s) • U4 + Real.exp (-beta4 * s) • Ms) *
      (Pi4 + Real.exp (-t) • U4 + Real.exp (-beta4 * t) • Mt)
  rw [hexp1, hexp2, ← hcos, ← hsin]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      Pi4_mul_Pi4, Pi4_mul_U4, hPiF, U4_mul_Pi4, U4_mul_U4, hUF, hFPi, hFU, hFpart,
      smul_zero, add_zero, zero_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact entrywise Kolmogorov ODE `d/dt (e^{t Q₄})_{ij} = (Q₄ e^{t Q₄})_{ij}`. -/
theorem semigroupQ4_hasDerivAt (i j : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => semigroupQ4 s i j) ((Q4 * semigroupQ4 t) i j) t := by
  have hQmul : Q4 * semigroupQ4 t =
      (-Real.exp (-t)) • U4 +
        Real.exp (-beta4 * t) •
          ((-beta4 * Real.cos (omega4 * t) - omega4 * Real.sin (omega4 * t)) • F4 +
            (Real.cos (omega4 * t) - beta4 * (Real.sin (omega4 * t) / omega4)) • K4) := by
    unfold semigroupQ4
    rw [mul_add, mul_add, Q4_mul_Pi4, zero_add, mul_smul_comm, Q4_mul_U4,
        mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, Q4_mul_F4_eq, Q4_mul_K4_eq]
    have hne : omega4 ≠ 0 := ne_of_gt omega4_pos
    have hmul : (Real.sin (omega4 * t) / omega4) * omega2_4 = omega4 * Real.sin (omega4 * t) := by
      rw [← omega4_sq]
      calc
        Real.sin (omega4 * t) / omega4 * omega4 ^ 2
            = (Real.sin (omega4 * t) / omega4 * omega4) * omega4 := by ring
        _ = omega4 * Real.sin (omega4 * t) := by rw [div_mul_cancel₀ _ hne]; ring
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    calc
      Real.exp (-t) * -U4 a b +
          Real.exp (-beta4 * t) *
            (Real.cos (omega4 * t) * (-beta4 * F4 a b + K4 a b) +
              Real.sin (omega4 * t) / omega4 * (-beta4 * K4 a b - omega2_4 * F4 a b))
          = -Real.exp (-t) * U4 a b +
              Real.exp (-beta4 * t) *
                ((-beta4 * Real.cos (omega4 * t) -
                    (Real.sin (omega4 * t) / omega4 * omega2_4)) * F4 a b +
                  (Real.cos (omega4 * t) - beta4 * (Real.sin (omega4 * t) / omega4)) * K4 a b) := by
            ring
      _ = -Real.exp (-t) * U4 a b +
            Real.exp (-beta4 * t) *
              ((-beta4 * Real.cos (omega4 * t) - omega4 * Real.sin (omega4 * t)) * F4 a b +
                (Real.cos (omega4 * t) - beta4 * (Real.sin (omega4 * t) / omega4)) * K4 a b) := by
            rw [hmul]
  rw [hQmul]
  have hd_pi : HasDerivAt (fun _ : ℝ => Pi4 i j) 0 t := hasDerivAt_const t (Pi4 i j)
  have hd_u : HasDerivAt (fun s : ℝ => Real.exp (-s) * U4 i j) (-Real.exp (-t) * U4 i j) t := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := h1.exp
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s) * U4 i j)
        (Real.exp (-t) * (-1) * U4 i j) t := h2.mul_const (U4 i j)
    have heq : Real.exp (-t) * (-1) * U4 i j = -Real.exp (-t) * U4 i j := by ring
    rwa [heq] at h3
  have hd_eb : HasDerivAt (fun s : ℝ => Real.exp (-beta4 * s))
      (Real.exp (-beta4 * t) * (-beta4)) t := by
    have h1 : HasDerivAt (fun s : ℝ => -beta4 * s) (-beta4 * 1) t :=
      (hasDerivAt_id t).const_mul (-beta4)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-beta4 * s))
        (Real.exp (-beta4 * t) * (-beta4 * 1)) t := h1.exp
    have heq : Real.exp (-beta4 * t) * (-beta4 * 1) = Real.exp (-beta4 * t) * (-beta4) := by ring
    rwa [heq] at h2
  have hd_cos : HasDerivAt (fun s : ℝ => Real.cos (omega4 * s) * F4 i j)
      ((-Real.sin (omega4 * t) * omega4) * F4 i j) t := by
    have h1 : HasDerivAt (fun s : ℝ => omega4 * s) (omega4 * 1) t :=
      (hasDerivAt_id t).const_mul omega4
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (omega4 * s))
        (-Real.sin (omega4 * t) * (omega4 * 1)) t := h1.cos
    have h3 : HasDerivAt (fun s : ℝ => Real.cos (omega4 * s) * F4 i j)
        ((-Real.sin (omega4 * t) * (omega4 * 1)) * F4 i j) t := h2.mul_const (F4 i j)
    have heq : (-Real.sin (omega4 * t) * (omega4 * 1)) * F4 i j =
        (-Real.sin (omega4 * t) * omega4) * F4 i j := by ring
    rwa [heq] at h3
  have hd_sin : HasDerivAt (fun s : ℝ => (Real.sin (omega4 * s) / omega4) * K4 i j)
      (Real.cos (omega4 * t) * K4 i j) t := by
    have hne : omega4 ≠ 0 := ne_of_gt omega4_pos
    have h1 : HasDerivAt (fun s : ℝ => omega4 * s) (omega4 * 1) t :=
      (hasDerivAt_id t).const_mul omega4
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (omega4 * s))
        (Real.cos (omega4 * t) * (omega4 * 1)) t := h1.sin
    have h3 : HasDerivAt (fun s : ℝ => (Real.sin (omega4 * s) / omega4) * K4 i j)
        (Real.cos (omega4 * t) * (omega4 * 1) / omega4 * K4 i j) t :=
      (h2.div_const omega4).mul_const (K4 i j)
    have hsimp : Real.cos (omega4 * t) * (omega4 * 1) / omega4 * K4 i j =
        Real.cos (omega4 * t) * K4 i j := by
      rw [mul_one, mul_div_cancel_right₀ _ hne]
    rwa [hsimp] at h3
  have hd_fast : HasDerivAt
      (fun s : ℝ => Real.exp (-beta4 * s) *
        (Real.cos (omega4 * s) * F4 i j + (Real.sin (omega4 * s) / omega4) * K4 i j))
      (Real.exp (-beta4 * t) * (-beta4) *
          (Real.cos (omega4 * t) * F4 i j + (Real.sin (omega4 * t) / omega4) * K4 i j) +
        Real.exp (-beta4 * t) *
          ((-Real.sin (omega4 * t) * omega4) * F4 i j + Real.cos (omega4 * t) * K4 i j)) t :=
    hd_eb.mul (hd_cos.add hd_sin)
  have hd_all : HasDerivAt
      (fun s : ℝ => (Pi4 i j + Real.exp (-s) * U4 i j) +
        Real.exp (-beta4 * s) *
          (Real.cos (omega4 * s) * F4 i j + (Real.sin (omega4 * s) / omega4) * K4 i j))
      ((0 + -Real.exp (-t) * U4 i j) +
        (Real.exp (-beta4 * t) * (-beta4) *
            (Real.cos (omega4 * t) * F4 i j + (Real.sin (omega4 * t) / omega4) * K4 i j) +
          Real.exp (-beta4 * t) *
            ((-Real.sin (omega4 * t) * omega4) * F4 i j + Real.cos (omega4 * t) * K4 i j))) t :=
    (hd_pi.add hd_u).add hd_fast
  have hfun : (fun s => semigroupQ4 s i j) =
      fun s => (Pi4 i j + Real.exp (-s) * U4 i j) +
        Real.exp (-beta4 * s) *
          (Real.cos (omega4 * s) * F4 i j + (Real.sin (omega4 * s) / omega4) * K4 i j) := by
    funext s
    simp only [semigroupQ4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  have hdeq :
      (0 + -Real.exp (-t) * U4 i j) +
        (Real.exp (-beta4 * t) * (-beta4) *
            (Real.cos (omega4 * t) * F4 i j + (Real.sin (omega4 * t) / omega4) * K4 i j) +
          Real.exp (-beta4 * t) *
            ((-Real.sin (omega4 * t) * omega4) * F4 i j + Real.cos (omega4 * t) * K4 i j)) =
      ((-Real.exp (-t)) • U4 +
        Real.exp (-beta4 * t) •
          ((-beta4 * Real.cos (omega4 * t) - omega4 * Real.sin (omega4 * t)) • F4 +
            (Real.cos (omega4 * t) - beta4 * (Real.sin (omega4 * t) / omega4)) • K4)) i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rwa [hdeq] at hd_all

theorem semigroupB4_zero : semigroupB4 0 = 1 := by
  unfold semigroupB4
  simp only [neg_zero, mul_zero, Real.exp_zero, one_smul]
  rw [add_assoc, W_gamma4_add_W_Gamma4, Pi4_add_U4_add_F4]

theorem semigroupB4_add (s t : ℝ) : semigroupB4 (s + t) = semigroupB4 s * semigroupB4 t := by
  unfold semigroupB4
  have he1 : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-gamma4 * (s + t)) = Real.exp (-gamma4 * s) * Real.exp (-gamma4 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (-Gamma4 * (s + t)) = Real.exp (-Gamma4 * s) * Real.exp (-Gamma4 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he1, he2, he3]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      Pi4_mul_Pi4, Pi4_mul_U4, Pi4_mul_W_gamma4, Pi4_mul_W_Gamma4,
      U4_mul_Pi4, U4_mul_U4, U4_mul_W_gamma4, U4_mul_W_Gamma4,
      W_gamma4_mul_Pi4, W_gamma4_mul_U4, W_gamma4_mul_W_gamma4, W_gamma4_mul_W_Gamma4,
      W_Gamma4_mul_Pi4, W_Gamma4_mul_U4, W_Gamma4_mul_W_gamma4, W_Gamma4_mul_W_Gamma4,
      smul_zero, add_zero, zero_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact entrywise Kolmogorov ODE `d/dt (e^{t B})_{ij} = (B e^{t B})_{ij}`. -/
theorem semigroupB4_hasDerivAt (i j : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => semigroupB4 s i j) ((B4 * semigroupB4 t) i j) t := by
  have hBmul : B4 * semigroupB4 t =
      (-Real.exp (-t)) • U4 + (-gamma4 * Real.exp (-gamma4 * t)) • W_gamma4 +
        (-Gamma4 * Real.exp (-Gamma4 * t)) • W_Gamma4 := by
    unfold semigroupB4
    rw [mul_add, mul_add, mul_add, B4_mul_Pi4, zero_add,
        mul_smul_comm, B4_mul_U4,
        mul_smul_comm, B4_mul_W_gamma4,
        mul_smul_comm, B4_mul_W_Gamma4]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hBmul]
  have hd0 : HasDerivAt (fun _ : ℝ => Pi4 i j) 0 t := hasDerivAt_const t (Pi4 i j)
  have hd1 : HasDerivAt (fun s : ℝ => Real.exp (-s) * U4 i j) (-Real.exp (-t) * U4 i j) t := by
    have h : HasDerivAt (fun s : ℝ => Real.exp (-s) * U4 i j)
        (Real.exp (-t) * (-1) * U4 i j) t :=
      ((hasDerivAt_id t).neg.exp).mul_const (U4 i j)
    have heq : Real.exp (-t) * (-1) * U4 i j = -Real.exp (-t) * U4 i j := by ring
    rwa [heq] at h
  have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-gamma4 * s) * W_gamma4 i j)
      (-gamma4 * Real.exp (-gamma4 * t) * W_gamma4 i j) t := by
    have h1 : HasDerivAt (fun s : ℝ => -gamma4 * s) (-gamma4 * 1) t :=
      (hasDerivAt_id t).const_mul (-gamma4)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-gamma4 * s) * W_gamma4 i j)
        (Real.exp (-gamma4 * t) * (-gamma4 * 1) * W_gamma4 i j) t :=
      h1.exp.mul_const (W_gamma4 i j)
    have heq : Real.exp (-gamma4 * t) * (-gamma4 * 1) * W_gamma4 i j =
        -gamma4 * Real.exp (-gamma4 * t) * W_gamma4 i j := by ring
    rwa [heq] at h2
  have hd3 : HasDerivAt (fun s : ℝ => Real.exp (-Gamma4 * s) * W_Gamma4 i j)
      (-Gamma4 * Real.exp (-Gamma4 * t) * W_Gamma4 i j) t := by
    have h1 : HasDerivAt (fun s : ℝ => -Gamma4 * s) (-Gamma4 * 1) t :=
      (hasDerivAt_id t).const_mul (-Gamma4)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-Gamma4 * s) * W_Gamma4 i j)
        (Real.exp (-Gamma4 * t) * (-Gamma4 * 1) * W_Gamma4 i j) t :=
      h1.exp.mul_const (W_Gamma4 i j)
    have heq : Real.exp (-Gamma4 * t) * (-Gamma4 * 1) * W_Gamma4 i j =
        -Gamma4 * Real.exp (-Gamma4 * t) * W_Gamma4 i j := by ring
    rwa [heq] at h2
  have hd_all : HasDerivAt
      (fun s : ℝ => ((Pi4 i j + Real.exp (-s) * U4 i j) +
        Real.exp (-gamma4 * s) * W_gamma4 i j) +
        Real.exp (-Gamma4 * s) * W_Gamma4 i j)
      (((0 + -Real.exp (-t) * U4 i j) +
        -gamma4 * Real.exp (-gamma4 * t) * W_gamma4 i j) +
        -Gamma4 * Real.exp (-Gamma4 * t) * W_Gamma4 i j) t :=
    ((hd0.add hd1).add hd2).add hd3
  have hfun : (fun s => semigroupB4 s i j) =
      fun s => ((Pi4 i j + Real.exp (-s) * U4 i j) +
        Real.exp (-gamma4 * s) * W_gamma4 i j) +
        Real.exp (-Gamma4 * s) * W_Gamma4 i j := by
    funext s
    simp only [semigroupB4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  have hdeq :
      (((0 + -Real.exp (-t) * U4 i j) +
        -gamma4 * Real.exp (-gamma4 * t) * W_gamma4 i j) +
        -Gamma4 * Real.exp (-Gamma4 * t) * W_Gamma4 i j) =
      ((-Real.exp (-t)) • U4 + (-gamma4 * Real.exp (-gamma4 * t)) • W_gamma4 +
        (-Gamma4 * Real.exp (-Gamma4 * t)) • W_Gamma4) i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rwa [hdeq] at hd_all

lemma abs_F4_le_one (i j : Fin 4) : |F4 i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [F4, Pi4, U4, u4] <;>
    norm_num

lemma abs_K4_le_one (i j : Fin 4) : |K4 i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [K4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
          Q4, Q4Raw, F4, Pi4, U4, u4, beta4] <;>
    norm_num

lemma abs_U4_le_one (i j : Fin 4) : |U4 i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [U4, u4] <;> norm_num

lemma semigroupQ4_row_sum (t : ℝ) (i : Fin 4) : ∑ j : Fin 4, semigroupQ4 t i j = 1 := by
  have hPi : ∑ j : Fin 4, Pi4 i j = 1 := by rw [Fin.sum_univ_four]; simp [Pi4]; norm_num
  have hU : ∑ j : Fin 4, U4 i j = 0 := by
    fin_cases i <;> rw [Fin.sum_univ_four] <;> simp [U4, u4] <;> norm_num
  have hF : ∑ j : Fin 4, F4 i j = 0 := by
    fin_cases i <;> rw [Fin.sum_univ_four] <;>
      simp [F4, Pi4, U4, u4] <;> norm_num
  have hK : ∑ j : Fin 4, K4 i j = 0 := by
    have hKPi : (K4 * Pi4) i 0 = 0 := by rw [K4_mul_Pi4]; rfl
    simp only [Matrix.mul_apply, Pi4, Matrix.of_apply] at hKPi
    rw [← Finset.sum_mul] at hKPi
    linarith
  simp only [semigroupQ4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
             Finset.sum_add_distrib, ← Finset.mul_sum, hPi, hU, hF, hK]
  ring

lemma semigroupB4_row_sum (t : ℝ) (i : Fin 4) : ∑ j : Fin 4, semigroupB4 t i j = 1 := by
  have hPi : ∑ j : Fin 4, Pi4 i j = 1 := by rw [Fin.sum_univ_four]; simp only [Pi4, Matrix.of_apply]; norm_num
  have hU : ∑ j : Fin 4, U4 i j = 0 := by
    fin_cases i <;> rw [Fin.sum_univ_four] <;> simp only [U4, u4, Matrix.of_apply] <;> norm_num
  have hWg : ∑ j : Fin 4, W_gamma4 i j = 0 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i 0) W_gamma4_mul_Pi4
    simp only [Matrix.mul_apply, Pi4, Matrix.of_apply, Matrix.zero_apply] at h
    rw [← Finset.sum_mul] at h
    linarith
  have hWG : ∑ j : Fin 4, W_Gamma4 i j = 0 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i 0) W_Gamma4_mul_Pi4
    simp only [Matrix.mul_apply, Pi4, Matrix.of_apply, Matrix.zero_apply] at h
    rw [← Finset.sum_mul] at h
    linarith
  simp only [semigroupB4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
             Finset.sum_add_distrib, ← Finset.mul_sum, hPi, hU, hWg, hWG]
  ring

/-- Upper approximation bound (Eq. (3) in the paper):
`|e^{tQ₄}(i,j) - e^{tB}(i,j)| ≤ 15 e^{-γt}` for all `t ≥ 0` and `i, j : Fin 4`. -/
theorem semigroupQ4_sub_semigroupB4_bound {t : ℝ} (ht : 0 ≤ t) (i j : Fin 4) :
    |semigroupQ4 t i j - semigroupB4 t i j| ≤ 15 * Real.exp (-gamma4 * t) := by
  have hdiff :
      semigroupQ4 t i j - semigroupB4 t i j =
        Real.exp (-beta4 * t) * (Real.cos (omega4 * t) * F4 i j +
            (Real.sin (omega4 * t) / omega4) * K4 i j) -
          Real.exp (-gamma4 * t) * W_gamma4 i j -
          Real.exp (-Gamma4 * t) * W_Gamma4 i j := by
    simp only [semigroupQ4, semigroupB4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hfast :
      |Real.cos (omega4 * t) * F4 i j + (Real.sin (omega4 * t) / omega4) * K4 i j| ≤ 13 := by
    have h1 : |Real.cos (omega4 * t) * F4 i j| ≤ 1 := by
      rw [abs_mul]
      calc
        |Real.cos (omega4 * t)| * |F4 i j| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_cos_le_one _) (abs_F4_le_one i j) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have h2 : |(Real.sin (omega4 * t) / omega4) * K4 i j| ≤ 12 := by
      rw [abs_mul, abs_div, abs_of_pos omega4_pos]
      have hs : |Real.sin (omega4 * t)| / omega4 ≤ 1 / omega4 :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt omega4_pos)
      have hs12 : |Real.sin (omega4 * t)| / omega4 ≤ 12 :=
        le_trans hs (le_of_lt one_div_omega4_lt_twelve)
      calc
        |Real.sin (omega4 * t)| / omega4 * |K4 i j| ≤ 12 * 1 :=
          mul_le_mul hs12 (abs_K4_le_one i j) (abs_nonneg _) (by norm_num)
        _ = 12 := mul_one 12
    linarith [abs_add_le (Real.cos (omega4 * t) * F4 i j)
        ((Real.sin (omega4 * t) / omega4) * K4 i j)]
  have heb : Real.exp (-beta4 * t) ≤ Real.exp (-gamma4 * t) :=
    Real.exp_le_exp.mpr (by nlinarith [gamma4_lt_beta4])
  have heG : Real.exp (-Gamma4 * t) ≤ Real.exp (-gamma4 * t) :=
    Real.exp_le_exp.mpr (by nlinarith [gamma4_lt_Gamma4])
  rw [hdiff]
  have htri1 := abs_sub
      (Real.exp (-beta4 * t) * (Real.cos (omega4 * t) * F4 i j +
        (Real.sin (omega4 * t) / omega4) * K4 i j) - Real.exp (-gamma4 * t) * W_gamma4 i j)
      (Real.exp (-Gamma4 * t) * W_Gamma4 i j)
  have htri2 := abs_sub
      (Real.exp (-beta4 * t) * (Real.cos (omega4 * t) * F4 i j +
        (Real.sin (omega4 * t) / omega4) * K4 i j))
      (Real.exp (-gamma4 * t) * W_gamma4 i j)
  have ht1 : |Real.exp (-beta4 * t) * (Real.cos (omega4 * t) * F4 i j +
        (Real.sin (omega4 * t) / omega4) * K4 i j)| ≤ 13 * Real.exp (-gamma4 * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-beta4 * t) * |Real.cos (omega4 * t) * F4 i j +
          (Real.sin (omega4 * t) / omega4) * K4 i j|
          ≤ Real.exp (-gamma4 * t) * 13 :=
            mul_le_mul heb hfast (abs_nonneg _) (le_of_lt (Real.exp_pos _))
      _ = 13 * Real.exp (-gamma4 * t) := mul_comm _ _
  have ht2 : |Real.exp (-gamma4 * t) * W_gamma4 i j| ≤ Real.exp (-gamma4 * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-gamma4 * t) * |W_gamma4 i j| ≤ Real.exp (-gamma4 * t) * 1 :=
        mul_le_mul_of_nonneg_left (abs_W_gamma4_le_one i j) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-gamma4 * t) := mul_one _
  have ht3 : |Real.exp (-Gamma4 * t) * W_Gamma4 i j| ≤ Real.exp (-gamma4 * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-Gamma4 * t) * |W_Gamma4 i j| ≤ Real.exp (-gamma4 * t) * 1 :=
        mul_le_mul heG (abs_W_Gamma4_le_one i j) (abs_nonneg _) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-gamma4 * t) := mul_one _
  linarith

lemma exp_neg_le_inv_64 {t : ℝ} (ht : 6 ≤ t) : Real.exp (-t) ≤ 1 / 64 := by
  have h1 : (2 : ℝ) ≤ Real.exp (t / 6) := by
    have h := Real.add_one_le_exp (t / 6)
    linarith
  have h6 : (64 : ℝ) ≤ Real.exp t := by
    have hpow : (2 : ℝ) ^ 6 ≤ (Real.exp (t / 6)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) h1 6
    have hexp : (Real.exp (t / 6)) ^ 6 = Real.exp t := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [hexp] at hpow
    norm_num at hpow
    exact hpow
  rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
  have hmul : (Real.exp t)⁻¹ * 64 ≤ (Real.exp t)⁻¹ * Real.exp t :=
    mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr (le_of_lt (Real.exp_pos t)))
  rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos t))] at hmul
  linarith

lemma semigroupB4_entry_ge_eighth {t : ℝ} (ht : 6 ≤ t) (i j : Fin 4) :
    1 / 8 ≤ semigroupB4 t i j := by
  have ht0 : 0 ≤ t := by linarith
  have he : Real.exp (-t) ≤ 1 / 64 := exp_neg_le_inv_64 ht
  have heg : Real.exp (-gamma4 * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith [two_lt_gamma4])
  have heG : Real.exp (-Gamma4 * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith [two_lt_gamma4, gamma4_lt_Gamma4])
  have h1 : -(1 / 64 : ℝ) ≤ Real.exp (-t) * U4 i j := by
    have h := neg_abs_le (Real.exp (-t) * U4 i j)
    have ha : |Real.exp (-t) * U4 i j| ≤ 1 / 64 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-t) * |U4 i j| ≤ (1 / 64) * 1 :=
          mul_le_mul he (abs_U4_le_one i j) (abs_nonneg _) (by norm_num)
        _ = 1 / 64 := mul_one _
    linarith
  have h2 : -(1 / 64 : ℝ) ≤ Real.exp (-gamma4 * t) * W_gamma4 i j := by
    have h := neg_abs_le (Real.exp (-gamma4 * t) * W_gamma4 i j)
    have ha : |Real.exp (-gamma4 * t) * W_gamma4 i j| ≤ 1 / 64 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-gamma4 * t) * |W_gamma4 i j| ≤ (1 / 64) * 1 :=
          mul_le_mul (le_trans heg he) (abs_W_gamma4_le_one i j) (abs_nonneg _) (by norm_num)
        _ = 1 / 64 := mul_one _
    linarith
  have h3 : -(1 / 64 : ℝ) ≤ Real.exp (-Gamma4 * t) * W_Gamma4 i j := by
    have h := neg_abs_le (Real.exp (-Gamma4 * t) * W_Gamma4 i j)
    have ha : |Real.exp (-Gamma4 * t) * W_Gamma4 i j| ≤ 1 / 64 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-Gamma4 * t) * |W_Gamma4 i j| ≤ (1 / 64) * 1 :=
          mul_le_mul (le_trans heG he) (abs_W_Gamma4_le_one i j) (abs_nonneg _) (by norm_num)
        _ = 1 / 64 := mul_one _
    linarith
  simp only [semigroupB4, Matrix.add_apply, Matrix.smul_apply, Pi4, Matrix.of_apply, smul_eq_mul]
  linarith

lemma semigroupQ4_entry_nonneg {t : ℝ} (ht : 6 ≤ t) (i j : Fin 4) :
    0 ≤ semigroupQ4 t i j := by
  have ht0 : 0 ≤ t := by linarith
  have he : Real.exp (-t) ≤ 1 / 64 := exp_neg_le_inv_64 ht
  have heb : Real.exp (-beta4 * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith [two_lt_gamma4, gamma4_lt_beta4])
  have h1 : |Real.exp (-t) * U4 i j| ≤ 1 / 64 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-t) * |U4 i j| ≤ (1 / 64) * 1 :=
        mul_le_mul he (abs_U4_le_one i j) (abs_nonneg _) (by norm_num)
      _ = 1 / 64 := mul_one _
  have hfast : |Real.cos (omega4 * t) * F4 i j + (Real.sin (omega4 * t) / omega4) * K4 i j| ≤ 13 := by
    have ha : |Real.cos (omega4 * t) * F4 i j| ≤ 1 := by
      rw [abs_mul]
      calc
        |Real.cos (omega4 * t)| * |F4 i j| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_cos_le_one _) (abs_F4_le_one i j) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hb : |(Real.sin (omega4 * t) / omega4) * K4 i j| ≤ 12 := by
      rw [abs_mul, abs_div, abs_of_pos omega4_pos]
      have hs : |Real.sin (omega4 * t)| / omega4 ≤ 12 :=
        le_trans (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt omega4_pos))
          (le_of_lt one_div_omega4_lt_twelve)
      calc
        |Real.sin (omega4 * t)| / omega4 * |K4 i j| ≤ 12 * 1 :=
          mul_le_mul hs (abs_K4_le_one i j) (abs_nonneg _) (by norm_num)
        _ = 12 := mul_one 12
    linarith [abs_add_le (Real.cos (omega4 * t) * F4 i j)
        ((Real.sin (omega4 * t) / omega4) * K4 i j)]
  have h2 : |Real.exp (-beta4 * t) * (Real.cos (omega4 * t) * F4 i j +
      (Real.sin (omega4 * t) / omega4) * K4 i j)| ≤ 13 / 64 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-beta4 * t) * |Real.cos (omega4 * t) * F4 i j +
          (Real.sin (omega4 * t) / omega4) * K4 i j|
          ≤ (1 / 64) * 13 :=
            mul_le_mul (le_trans heb he) hfast (abs_nonneg _) (by norm_num)
      _ = 13 / 64 := by norm_num
  have h1' := neg_abs_le (Real.exp (-t) * U4 i j)
  have h2' := neg_abs_le (Real.exp (-beta4 * t) *
      (Real.cos (omega4 * t) * F4 i j + (Real.sin (omega4 * t) / omega4) * K4 i j))
  simp only [semigroupQ4, Matrix.add_apply, Matrix.smul_apply, Pi4, Matrix.of_apply, smul_eq_mul]
  linarith

/-- Explicit row-KL bound of Section 6.2:
for all `t ≥ 6` and every state `i : Fin 4`,
`D_KL(e^{tQ₄}(i,·) ‖ e^{tB}(i,·)) ≤ 7200 e^{-2γt}`. -/
theorem semigroupQ4_semigroupB4_row_kl_bound {t : ℝ} (ht : 6 ≤ t) (i : Fin 4) :
    klDiv (semigroupQ4 t i) (semigroupB4 t i) ≤ 7200 * Real.exp (-2 * gamma4 * t) := by
  have ht0 : 0 ≤ t := by linarith
  have hkl : klDiv (semigroupQ4 t i) (semigroupB4 t i) ≤
      chiSqDiv (semigroupQ4 t i) (semigroupB4 t i) :=
    klDiv_le_chiSqDiv (fun j => semigroupQ4_entry_nonneg ht i j)
      (fun j => lt_of_lt_of_le (by norm_num) (semigroupB4_entry_ge_eighth ht i j))
      (semigroupQ4_row_sum t i) (semigroupB4_row_sum t i)
  have hchi : chiSqDiv (semigroupQ4 t i) (semigroupB4 t i) ≤ 7200 * Real.exp (-2 * gamma4 * t) := by
    unfold chiSqDiv
    have hterm : ∀ j : Fin 4,
        (semigroupQ4 t i j - semigroupB4 t i j) ^ 2 / semigroupB4 t i j ≤
          1800 * Real.exp (-2 * gamma4 * t) := by
      intro j
      have hdiff := semigroupQ4_sub_semigroupB4_bound ht0 i j
      have hsq : (semigroupQ4 t i j - semigroupB4 t i j) ^ 2 ≤
          225 * Real.exp (-2 * gamma4 * t) := by
        have h1 : (semigroupQ4 t i j - semigroupB4 t i j) ^ 2 ≤ (15 * Real.exp (-gamma4 * t)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        have h2 : (15 * Real.exp (-gamma4 * t)) ^ 2 = 225 * Real.exp (-2 * gamma4 * t) := by
          have he : Real.exp (-gamma4 * t) * Real.exp (-gamma4 * t) = Real.exp (-2 * gamma4 * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            (15 * Real.exp (-gamma4 * t)) ^ 2
                = 225 * (Real.exp (-gamma4 * t) * Real.exp (-gamma4 * t)) := by ring
            _ = 225 * Real.exp (-2 * gamma4 * t) := by rw [he]
        linarith
      have hfloor : (1 / 8 : ℝ) ≤ semigroupB4 t i j := semigroupB4_entry_ge_eighth ht i j
      have hpos : 0 < semigroupB4 t i j := lt_of_lt_of_le (by norm_num) hfloor
      rw [div_le_iff₀ hpos]
      have hge : 225 * Real.exp (-2 * gamma4 * t) ≤ 1800 * Real.exp (-2 * gamma4 * t) * semigroupB4 t i j := by
        have hpos_e : 0 ≤ Real.exp (-2 * gamma4 * t) := le_of_lt (Real.exp_pos _)
        nlinarith
      linarith
    calc
      ∑ j : Fin 4, (semigroupQ4 t i j - semigroupB4 t i j) ^ 2 / semigroupB4 t i j
          ≤ ∑ _j : Fin 4, (1800 * Real.exp (-2 * gamma4 * t)) :=
            Finset.sum_le_sum fun j _ => hterm j
      _ = 7200 * Real.exp (-2 * gamma4 * t) := by
            rw [Fin.sum_univ_four]; ring
  exact le_trans hkl hchi

end SemigroupsAndRowKL

section PropositionObstruction

lemma vObs_orth_one : piInner pi4 (fun _ => 1) vObs = 0 := by
  unfold piInner
  rw [Fin.sum_univ_four]
  simp only [pi4, vObs]
  norm_num

lemma vObs_orth_u4 : piInner pi4 u4 vObs = 0 := by
  unfold piInner
  rw [Fin.sum_univ_four]
  simp only [pi4, u4, vObs]
  norm_num

lemma vObs_normSq : piNormSq pi4 vObs = 2535 / 2 := by
  unfold piNormSq piInner
  rw [Fin.sum_univ_four]
  simp only [pi4, vObs]
  norm_num

lemma vObs_ne_zero : vObs ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [vObs, Pi.zero_apply] at h0
  norm_num at h0

/-- Exact slacks `(u_j - u_i)(z_j - z_i) - (v_j - v_i)²` for the six pairs `i < j`. -/
theorem prop_obstruction_slacks :
    (u4 1 - u4 0) * (zObs 1 - zObs 0) - (vObs 1 - vObs 0) ^ 2 = 0 ∧
    (u4 2 - u4 0) * (zObs 2 - zObs 0) - (vObs 2 - vObs 0) ^ 2 = 2028 ∧
    (u4 3 - u4 0) * (zObs 3 - zObs 0) - (vObs 3 - vObs 0) ^ 2 = 171664 / 7 ∧
    (u4 2 - u4 1) * (zObs 2 - zObs 1) - (vObs 2 - vObs 1) ^ 2 = 0 ∧
    (u4 3 - u4 1) * (zObs 3 - zObs 1) - (vObs 3 - vObs 1) ^ 2 = 13068 / 7 ∧
    (u4 3 - u4 2) * (zObs 3 - zObs 2) - (vObs 3 - vObs 2) ^ 2 = 0 := by
  simp only [u4, zObs, vObs]
  norm_num

lemma zObs_eq_certificateVec : zObs = certificateVec u4 vObs := by
  funext i
  fin_cases i <;>
    simp [zObs, certificateVec, certStep, u4, vObs, Finset.sum_range_succ] <;>
    norm_num

lemma prop_obstruction_exact_ratios :
    piInner pi4 zObs u4 / piNormSq pi4 vObs = 42611 / 17745 ∧
    dirichletForm pi4 B4 vObs vObs / piNormSq pi4 vObs = 42611 / 17745 ∧
    beta4 - 42611 / 17745 = 118297 / 1827735 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold piNormSq piInner
    simp only [Fin.sum_univ_four, pi4, zObs, u4, vObs]
    norm_num
  · unfold dirichletForm piNormSq piInner
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pi4, B4, B4Raw, vObs, Matrix.of_apply]
    norm_num
  · unfold beta4; norm_num

/-- **Proposition 4.1 (No same-state completion reaches `β`).**
Every four-state generator `R` reversible with respect to uniform `π` and retaining `R u = -u`
satisfies `⟨v, -R v⟩_π / ‖v‖_π² ≤ 42611 / 17745 < β`, with `v ⊥ 1, u`. -/
theorem prop_obstruction {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : IsReversibleGenerator pi4 R)
    (hRu : R.mulVec u4 = fun i => -u4 i) :
    dirichletForm pi4 R vObs vObs / piNormSq pi4 vObs ≤ 42611 / 17745 ∧
    dirichletForm pi4 R vObs vObs / piNormSq pi4 vObs < beta4 := by
  have hRu' : R.mulVec u4 = fun i => -(1 : ℝ) * u4 i := by
    funext i; rw [hRu]; ring
  have hle := ordered_completion_rayleigh_le pi4_isProbVec u4_strictMono u4_mean_zero
      (by norm_num : (0 : ℝ) < 1) hR hRu' vObs_ne_zero
  rw [completionGenerator_eq_B4, prop_obstruction_exact_ratios.2.1] at hle
  have hgap := prop_obstruction_exact_ratios.2.2
  exact ⟨hle, by linarith⟩

end PropositionObstruction

end NonnormalObservationCost
