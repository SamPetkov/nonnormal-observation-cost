import NonnormalObservationCost.FourState
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The uniform four-parameter nonnormal family (Section 7, Theorem 7.1)

This module formalizes the affine four-parameter deformation family `Q_θ` (`|θ|_∞ ≤ δ = 1/1000`)
around `Q₄` from Section 7 of Samuil Petkov's paper:

* Basis operators `A = (Q₄ - Q₄ᵀ)/2`, `S = (Q₄ + Q₄ᵀ)/2 + U + β F`, `C = A S - S A`,
  and exact parameters `a² = 125736 / 265225`, `σ² = 986453 / 2121800`, `δ = 1 / 1000`,
  `entryBound = 1276299 / 1644395000`, `omegaSqBound = 4097319615580243 / 562754405000000000`,
  `betaStar = 253897 / 103000`;
* Clifford-type algebra on the two-dimensional fast space: `A² = -a² F`, `S² = σ² F`,
  `C² = 4 a² σ² F`, vanishing pairwise anticommutators, two-sided annihilation of `1, u`,
  and linear independence of `(F, S, C, A)` (affine dimension 4);
* Uniform continuous-box properties for **all** `θ = (h, k, l, m)` with `|h|,|k|,|l|,|m| ≤ δ`:
  - uniform off-diagonal lower bound `(Q_θ)_{ij} ≥ 1276299 / 1644395000 > 0`, zero row and
    column sums (uniform stationarity), and two-sided eigenpair `Q_θ u = Q_θᵀ u = -u`;
  - uniform diagonal escape-rate bound `-Q_θ(a, a) < 4` (used in Section 8);
  - uniform frequency bounds `7/1000 < Ω_*² ≤ ω_θ² < 1/50` and damping `β + h ≥ β_* > γ > 2`;
  - fast-subspace quadratic identity `((Q_θ + (β + h) I)² + ω_θ² I) F = 0` for all `(h,k,l,m)`;
  - exact commutator `[Q_θ, Q_θᵀ] = 2(1 + m)((1 + k) C - 4 a² l S)` and uniform nonnormality
    `Q_θ Q_θᵀ ≠ Q_θᵀ Q_θ` throughout the entire continuous box;
  - explicit semigroup `semigroupQbox`, verified as a solution to the matrix ODE, and uniform
    semigroup comparison `|e^{t Q_θ}(i,j) - e^{t B}(i,j)| ≤ 15 e^{-γ t}` for all `t ≥ 0` and
    all `θ` in the box.
-/

namespace NonnormalObservationCost

open scoped Matrix

section BoxDefinitions

/-- Skew-symmetric part `A = (Q₄ - Q₄ᵀ) / 2`. -/
noncomputable def A4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (Q4 - Q4ᵀ)

/-- Traceless symmetric fast part `S = (Q₄ + Q₄ᵀ) / 2 + U + β F`. -/
noncomputable def S4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (Q4 + Q4ᵀ) + U4 + beta4 • F4

/-- Commutator `C = A S - S A`. -/
noncomputable def C4 : Matrix (Fin 4) (Fin 4) ℝ :=
  A4 * S4 - S4 * A4

/-- Exact rational entries of `A4` (for fast evaluation). -/
noncomputable def A4Raw (i j : Fin 4) : ℝ :=
  match i.1 with
  | 0 => match j.1 with
    | 0 => 0 | 1 => 91 / 515 | 2 => -26 / 103 | _ => 39 / 515
  | 1 => match j.1 with
    | 0 => -91 / 515 | 1 => 0 | 2 => 247 / 515 | _ => -156 / 515
  | 2 => match j.1 with
    | 0 => 26 / 103 | 1 => -247 / 515 | 2 => 0 | _ => 117 / 515
  | _ => match j.1 with
    | 0 => -39 / 515 | 1 => 156 / 515 | 2 => -117 / 515 | _ => 0

/-- Exact rational entries of `S4` (for fast evaluation). -/
noncomputable def S4Raw (i j : Fin 4) : ℝ :=
  match i.1 with
  | 0 => match j.1 with
    | 0 => 12233 / 95790 | 1 => -38389 / 383160 | 2 => -38987 / 191580 | _ => 22477 / 127720
  | 1 => match j.1 with
    | 0 => -38389 / 383160 | 1 => -6175 / 38316 | 2 => 192413 / 383160 | _ => -15379 / 63860
  | 2 => match j.1 with
    | 0 => -38987 / 191580 | 1 => 192413 / 383160 | 2 => -7904 / 47895 | _ => -17069 / 127720
  | _ => match j.1 with
    | 0 => 22477 / 127720 | 1 => -15379 / 63860 | 2 => -17069 / 127720 | _ => 2535 / 12772

/-- Exact rational entries of `C4` (for fast evaluation). -/
noncomputable def C4Raw (i j : Fin 4) : ℝ :=
  match i.1 with
  | 0 => match j.1 with
    | 0 => 9971 / 106090 | 1 => -184041 / 530450 | 2 => 25519 / 106090 | _ => 6591 / 530450
  | 1 => match j.1 with
    | 0 => -184041 / 530450 | 1 => 351689 / 530450 | 2 => -2873 / 530450 | _ => -6591 / 21218
  | 2 => match j.1 with
    | 0 => 25519 / 106090 | 1 => -2873 / 530450 | 2 => -13689 / 21218 | _ => 217503 / 530450
  | _ => match j.1 with
    | 0 => 6591 / 530450 | 1 => -6591 / 21218 | 2 => 217503 / 530450 | _ => -59319 / 530450

/-- Exact rational constant `a² = -(1/2) tr(A²) = 125736 / 265225`. -/
noncomputable def a2_val : ℝ := 125736 / 265225

/-- Exact rational constant `σ² = (1/2) tr(S²) = 986453 / 2121800`. -/
noncomputable def s2_val : ℝ := 986453 / 2121800

/-- Box half-width `δ = 1 / 1000`. -/
noncomputable def deltaBox : ℝ := 1 / 1000

/-- Uniform off-diagonal entry lower bound `1276299 / 1644395000`. -/
noncomputable def entryBound : ℝ := 1276299 / 1644395000

/-- Uniform squared-frequency lower bound `Ω_*² = 4097319615580243 / 562754405000000000`. -/
noncomputable def omegaSqBound : ℝ := 4097319615580243 / 562754405000000000

/-- Uniform fast-damping lower bound `β_* = β - δ = 253897 / 103000`. -/
noncomputable def betaStar : ℝ := 253897 / 103000

/-- Membership in the four-parameter box `|h|, |k|, |l|, |m| ≤ δ`. -/
def InBox (h k l m : ℝ) : Prop :=
  |h| ≤ deltaBox ∧ |k| ≤ deltaBox ∧ |l| ≤ deltaBox ∧ |m| ≤ deltaBox

/-- Fast-subspace operator `J_θ = (1 + k) S + l C + (1 + m) A`. -/
noncomputable def Jbox (k l m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 + k) • S4 + l • C4 + (1 + m) • A4

/-- Four-parameter deformation generator `Q_θ = -U - (β + h) F + (1 + k) S + l C + (1 + m) A`. -/
noncomputable def Qbox (h k l m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  -U4 - (beta4 + h) • F4 + (1 + k) • S4 + l • C4 + (1 + m) • A4

/-- Fast-mode squared frequency `ω_θ² = (1 + m)² a² - (1 + k)² σ² - 4 l² a² σ²`. -/
noncomputable def omegaSqBox (k l m : ℝ) : ℝ :=
  (1 + m) ^ 2 * a2_val - (1 + k) ^ 2 * s2_val - 4 * l ^ 2 * a2_val * s2_val

/-- Fast-mode oscillation frequency `ω_θ = √(ω_θ²)`. -/
noncomputable def omegaBox (k l m : ℝ) : ℝ :=
  Real.sqrt (omegaSqBox k l m)

/-- Explicit semigroup `e^{t Q_θ}` for the four-parameter box (Section 7, line 643). -/
noncomputable def semigroupQbox (h k l m t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Pi4 + Real.exp (-t) • U4 +
    Real.exp (-(beta4 + h) * t) •
      (Real.cos (omegaBox k l m * t) • F4 +
        (Real.sin (omegaBox k l m * t) / omegaBox k l m) • Jbox k l m)

end BoxDefinitions

section BasisAlgebra

lemma A4_eq_raw : A4 = Matrix.of A4Raw := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A4, A4Raw, Q4, Q4Raw] <;> norm_num

lemma S4_eq_raw : S4 = Matrix.of S4Raw := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S4, S4Raw, Q4, Q4Raw, U4, F4, Pi4, u4, beta4] <;> norm_num

lemma C4_eq_raw : C4 = Matrix.of C4Raw := by
  ext i j
  unfold C4
  rw [A4_eq_raw, S4_eq_raw]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, A4Raw, S4Raw, C4Raw] <;> norm_num

lemma Q4_eq_decomp : Q4 = -U4 - beta4 • F4 + S4 + A4 := by
  unfold S4 A4
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
             Matrix.transpose_apply, smul_eq_mul]
  ring

lemma Qbox_zero : Qbox 0 0 0 0 = Q4 := by
  unfold Qbox
  rw [Q4_eq_decomp]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma A4_transpose : A4ᵀ = -A4 := by
  rw [A4_eq_raw]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A4Raw] <;> norm_num

lemma S4_transpose : S4ᵀ = S4 := by
  rw [S4_eq_raw]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S4Raw]

lemma C4_transpose : C4ᵀ = C4 := by
  unfold C4
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, A4_transpose, S4_transpose]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, mul_neg, neg_mul]
  ring

lemma F4_mul_A4 : F4 * A4 = A4 := by
  rw [A4_eq_raw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, F4, Pi4, U4, u4, A4Raw] <;>
    norm_num

lemma A4_mul_F4 : A4 * F4 = A4 := by
  have h := congrArg Matrix.transpose F4_mul_A4
  rw [Matrix.transpose_mul, F4_symm, A4_transpose] at h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) h
  simp only [neg_mul, Matrix.neg_apply] at hij
  linarith

lemma F4_mul_S4 : F4 * S4 = S4 := by
  rw [S4_eq_raw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, F4, Pi4, U4, u4, S4Raw] <;>
    norm_num

lemma S4_mul_F4 : S4 * F4 = S4 := by
  have h := congrArg Matrix.transpose F4_mul_S4
  rw [Matrix.transpose_mul, F4_symm, S4_transpose] at h
  exact h

lemma A4_mul_A4 : A4 * A4 = (-a2_val) • F4 := by
  rw [A4_eq_raw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four,
          A4Raw, F4, Pi4, U4, u4, a2_val] <;> norm_num

lemma S4_mul_S4 : S4 * S4 = s2_val • F4 := by
  rw [S4_eq_raw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four,
          S4Raw, F4, Pi4, U4, u4, s2_val] <;> norm_num

lemma A4_mul_S4_add_S4_mul_A4 : A4 * S4 + S4 * A4 = 0 := by
  rw [A4_eq_raw, S4_eq_raw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, A4Raw, S4Raw] <;> norm_num

lemma S4_mul_A4_eq_neg : S4 * A4 = -(A4 * S4) := by
  have h := A4_mul_S4_add_S4_mul_A4
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) h
  simp only [Matrix.add_apply, Matrix.zero_apply] at hij
  simp only [Matrix.neg_apply]
  linarith

lemma C4_eq_two_mul_A4_mul_S4 : C4 = (2 : ℝ) • (A4 * S4) := by
  unfold C4
  rw [S4_mul_A4_eq_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma F4_mul_C4 : F4 * C4 = C4 := by
  rw [C4_eq_two_mul_A4_mul_S4, mul_smul_comm, ← Matrix.mul_assoc, F4_mul_A4]

lemma C4_mul_F4 : C4 * F4 = C4 := by
  rw [C4_eq_two_mul_A4_mul_S4, smul_mul_assoc, Matrix.mul_assoc, S4_mul_F4]

lemma A4_mul_C4 : A4 * C4 = (-2 * a2_val) • S4 := by
  rw [C4_eq_two_mul_A4_mul_S4, mul_smul_comm, ← Matrix.mul_assoc, A4_mul_A4,
      smul_mul_assoc, F4_mul_S4, smul_smul]
  congr 1; ring

lemma C4_mul_A4 : C4 * A4 = (2 * a2_val) • S4 := by
  rw [C4_eq_two_mul_A4_mul_S4, smul_mul_assoc, Matrix.mul_assoc, S4_mul_A4_eq_neg,
      mul_neg, ← Matrix.mul_assoc, A4_mul_A4, smul_mul_assoc, F4_mul_S4]
  ext i j
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

lemma S4_mul_C4 : S4 * C4 = (-2 * s2_val) • A4 := by
  rw [C4_eq_two_mul_A4_mul_S4, mul_smul_comm, ← Matrix.mul_assoc, S4_mul_A4_eq_neg,
      neg_mul, Matrix.mul_assoc, S4_mul_S4, mul_smul_comm, A4_mul_F4]
  ext i j
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

lemma C4_mul_S4 : C4 * S4 = (2 * s2_val) • A4 := by
  rw [C4_eq_two_mul_A4_mul_S4, smul_mul_assoc, Matrix.mul_assoc, S4_mul_S4,
      mul_smul_comm, A4_mul_F4, smul_smul]

lemma A4_mul_C4_add_C4_mul_A4 : A4 * C4 + C4 * A4 = 0 := by
  rw [A4_mul_C4, C4_mul_A4]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

lemma S4_mul_C4_add_C4_mul_S4 : S4 * C4 + C4 * S4 = 0 := by
  rw [S4_mul_C4, C4_mul_S4]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

lemma C4_mul_C4 : C4 * C4 = (4 * a2_val * s2_val) • F4 := by
  calc
    C4 * C4 = (2 : ℝ) • (A4 * S4) * C4 := by rw [C4_eq_two_mul_A4_mul_S4]
    _ = (2 : ℝ) • (A4 * (S4 * C4)) := by rw [smul_mul_assoc, Matrix.mul_assoc]
    _ = (2 : ℝ) • (A4 * ((-2 * s2_val) • A4)) := by rw [S4_mul_C4]
    _ = (2 : ℝ) • ((-2 * s2_val) • (A4 * A4)) := by rw [mul_smul_comm]
    _ = (2 : ℝ) • ((-2 * s2_val) • ((-a2_val) • F4)) := by rw [A4_mul_A4]
    _ = (4 * a2_val * s2_val) • F4 := by
          ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; ring

lemma trace_F4 : F4.trace = 2 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, F4, Pi4, U4, u4]
  norm_num

lemma trace_A4 : A4.trace = 0 := by
  rw [A4_eq_raw]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, A4Raw]

lemma trace_S4 : S4.trace = 0 := by
  rw [S4_eq_raw]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, S4Raw]
  norm_num

lemma trace_C4 : C4.trace = 0 := by
  rw [C4_eq_raw]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, C4Raw]
  norm_num

lemma trace_A4_sq_and_S4_sq :
    -(1 / 2 : ℝ) * (A4 * A4).trace = a2_val ∧
    (1 / 2 : ℝ) * (S4 * S4).trace = s2_val ∧
    a2_val - s2_val = omega2_4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [A4_mul_A4, Matrix.trace_smul, smul_eq_mul, trace_F4]; ring
  · rw [S4_mul_S4, Matrix.trace_smul, smul_eq_mul, trace_F4]; ring
  · unfold a2_val s2_val omega2_4; norm_num

/-- Linear independence of the four fast-space basis matrices `(F, S, C, A)` (affine dimension 4). -/
theorem affine_basis_linear_independent {c1 c2 c3 c4 : ℝ}
    (h : c1 • F4 + c2 • S4 + c3 • C4 + c4 • A4 = 0) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
  have htr : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, (M * (c1 • F4 + c2 • S4 + c3 • C4 + c4 • A4)).trace = 0 := by
    intro M; rw [h, mul_zero, Matrix.trace_zero]
  have hc1 : c1 = 0 := by
    have ht := congrArg Matrix.trace h
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul,
               trace_F4, trace_S4, trace_C4, trace_A4] at ht
    linarith
  have hc2 : c2 = 0 := by
    have ht := htr S4
    rw [mul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        S4_mul_F4, S4_mul_S4, S4_mul_C4, S4_mul_A4_eq_neg] at ht
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul,
               trace_S4, trace_F4, trace_A4] at ht
    have htrAS : (A4 * S4).trace = 0 := by
      have hC := congrArg Matrix.trace C4_eq_two_mul_A4_mul_S4
      rw [trace_C4, Matrix.trace_smul, smul_eq_mul] at hC
      linarith
    rw [htrAS] at ht
    have hs2_pos : 0 < s2_val := by unfold s2_val; norm_num
    nlinarith
  have hc3 : c3 = 0 := by
    have ht := htr C4
    rw [mul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        C4_mul_F4, C4_mul_S4, C4_mul_C4, C4_mul_A4] at ht
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
               trace_C4, trace_A4, trace_F4, trace_S4] at ht
    have hpos : 0 < a2_val * s2_val := by unfold a2_val s2_val; norm_num
    nlinarith
  have hc4 : c4 = 0 := by
    have ht := htr A4
    rw [mul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        A4_mul_F4, A4_mul_C4, A4_mul_A4] at ht
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
               trace_A4, trace_S4, trace_F4] at ht
    have htrAS : (A4 * S4).trace = 0 := by
      have hC := congrArg Matrix.trace C4_eq_two_mul_A4_mul_S4
      rw [trace_C4, Matrix.trace_smul, smul_eq_mul] at hC
      linarith
    rw [htrAS] at ht
    have ha2_pos : 0 < a2_val := by unfold a2_val; norm_num
    nlinarith
  exact ⟨hc1, hc2, hc3, hc4⟩

end BasisAlgebra

section UniformBoxProperties

lemma Qbox_sub_Q4 (h k l m : ℝ) :
    Qbox h k l m = Q4 + (-h) • F4 + k • S4 + l • C4 + m • A4 := by
  unfold Qbox
  rw [Q4_eq_decomp]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma entryBound_pos : 0 < entryBound := by unfold entryBound; norm_num

lemma omegaSqBound_pos : 0 < omegaSqBound := by unfold omegaSqBound; norm_num

lemma betaStar_eq : beta4 - deltaBox = betaStar := by
  unfold beta4 deltaBox betaStar; norm_num

lemma gamma4_lt_betaStar : gamma4 < betaStar := by
  unfold gamma4 betaStar
  have hsq : Real.sqrt 158761 ^ 2 = 158761 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 158761 := Real.sqrt_nonneg 158761
  have hgt : (391 : ℝ) < Real.sqrt 158761 := by nlinarith
  linarith

/-- Uniform off-diagonal entry lower bound across the entire continuous box `InBox h k l m`
(Section 7, line 618): `(Q_θ)_{ij} ≥ 1276299 / 1644395000 > 0` for all `i ≠ j`. -/
theorem Qbox_offdiag_ge {h k l m : ℝ} (hbox : InBox h k l m) :
    ∀ i j : Fin 4, i ≠ j → entryBound ≤ Qbox h k l m i j := by
  intro i j hij
  have hdiff : Qbox h k l m i j =
      Q4 i j - h * F4 i j + k * S4 i j + l * C4 i j + m * A4 i j := by
    rw [Qbox_sub_Q4]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hlow :
      Q4 i j - deltaBox * (|F4 i j| + |S4 i j| + |C4 i j| + |A4 i j|) ≤ Qbox h k l m i j := by
    rw [hdiff]
    have h1 : -(deltaBox * |F4 i j|) ≤ -h * F4 i j := by
      have ha := neg_abs_le (-h * F4 i j)
      rw [abs_mul, abs_neg] at ha
      have hm := mul_le_mul_of_nonneg_right hbox.1 (abs_nonneg (F4 i j))
      linarith
    have h2 : -(deltaBox * |S4 i j|) ≤ k * S4 i j := by
      have ha := neg_abs_le (k * S4 i j)
      rw [abs_mul] at ha
      have hm := mul_le_mul_of_nonneg_right hbox.2.1 (abs_nonneg (S4 i j))
      linarith
    have h3 : -(deltaBox * |C4 i j|) ≤ l * C4 i j := by
      have ha := neg_abs_le (l * C4 i j)
      rw [abs_mul] at ha
      have hm := mul_le_mul_of_nonneg_right hbox.2.2.1 (abs_nonneg (C4 i j))
      linarith
    have h4 : -(deltaBox * |A4 i j|) ≤ m * A4 i j := by
      have ha := neg_abs_le (m * A4 i j)
      rw [abs_mul] at ha
      have hm := mul_le_mul_of_nonneg_right hbox.2.2.2 (abs_nonneg (A4 i j))
      linarith
    linarith
  have hnum : entryBound ≤ Q4 i j - deltaBox * (|F4 i j| + |S4 i j| + |C4 i j| + |A4 i j|) := by
    rw [A4_eq_raw, S4_eq_raw, C4_eq_raw]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [Q4, Q4Raw, F4, Pi4, U4, u4, A4Raw, S4Raw, C4Raw, deltaBox, entryBound]; norm_num)
  linarith

/-- Uniform diagonal escape-rate bound `-Q_θ(a, a) < 4` throughout the box (used in Section 8). -/
theorem Qbox_diag_neg_lt_four {h k l m : ℝ} (hbox : InBox h k l m) (a : Fin 4) :
    -Qbox h k l m a a < 4 := by
  have hdiff : Qbox h k l m a a =
      Q4 a a - h * F4 a a + k * S4 a a + l * C4 a a + m * A4 a a := by
    rw [Qbox_sub_Q4]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hup :
      -Qbox h k l m a a ≤ -Q4 a a + deltaBox * (|F4 a a| + |S4 a a| + |C4 a a| + |A4 a a|) := by
    rw [hdiff]
    have h1 : h * F4 a a ≤ deltaBox * |F4 a a| :=
      le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbox.1 (abs_nonneg _))
    have h2 : -(k * S4 a a) ≤ deltaBox * |S4 a a| :=
      le_trans (neg_le_abs _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbox.2.1 (abs_nonneg _))
    have h3 : -(l * C4 a a) ≤ deltaBox * |C4 a a| :=
      le_trans (neg_le_abs _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbox.2.2.1 (abs_nonneg _))
    have h4 : -(m * A4 a a) ≤ deltaBox * |A4 a a| :=
      le_trans (neg_le_abs _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbox.2.2.2 (abs_nonneg _))
    linarith
  have hnum : -Q4 a a + deltaBox * (|F4 a a| + |S4 a a| + |C4 a a| + |A4 a a|) < 4 := by
    rw [A4_eq_raw, S4_eq_raw, C4_eq_raw]
    fin_cases a <;>
      simp [Q4, Q4Raw, F4, Pi4, U4, u4, A4Raw, S4Raw, C4Raw, deltaBox] <;>
      norm_num
  linarith

lemma A4_mul_Pi4 : A4 * Pi4 = 0 := by rw [← A4_mul_F4, Matrix.mul_assoc, F4_mul_Pi4, mul_zero]
lemma Pi4_mul_A4 : Pi4 * A4 = 0 := by rw [← F4_mul_A4, ← Matrix.mul_assoc, Pi4_mul_F4, zero_mul]
lemma A4_mul_U4 : A4 * U4 = 0 := by rw [← A4_mul_F4, Matrix.mul_assoc, F4_mul_U4, mul_zero]
lemma U4_mul_A4 : U4 * A4 = 0 := by rw [← F4_mul_A4, ← Matrix.mul_assoc, U4_mul_F4, zero_mul]
lemma S4_mul_Pi4 : S4 * Pi4 = 0 := by rw [← S4_mul_F4, Matrix.mul_assoc, F4_mul_Pi4, mul_zero]
lemma Pi4_mul_S4 : Pi4 * S4 = 0 := by rw [← F4_mul_S4, ← Matrix.mul_assoc, Pi4_mul_F4, zero_mul]
lemma S4_mul_U4 : S4 * U4 = 0 := by rw [← S4_mul_F4, Matrix.mul_assoc, F4_mul_U4, mul_zero]
lemma U4_mul_S4 : U4 * S4 = 0 := by rw [← F4_mul_S4, ← Matrix.mul_assoc, U4_mul_F4, zero_mul]
lemma C4_mul_Pi4 : C4 * Pi4 = 0 := by rw [← C4_mul_F4, Matrix.mul_assoc, F4_mul_Pi4, mul_zero]
lemma Pi4_mul_C4 : Pi4 * C4 = 0 := by rw [← F4_mul_C4, ← Matrix.mul_assoc, Pi4_mul_F4, zero_mul]
lemma C4_mul_U4 : C4 * U4 = 0 := by rw [← C4_mul_F4, Matrix.mul_assoc, F4_mul_U4, mul_zero]
lemma U4_mul_C4 : U4 * C4 = 0 := by rw [← F4_mul_C4, ← Matrix.mul_assoc, U4_mul_F4, zero_mul]

lemma Qbox_mul_Pi4 (h k l m : ℝ) : Qbox h k l m * Pi4 = 0 := by
  unfold Qbox
  rw [add_mul, add_mul, add_mul, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, U4_mul_Pi4, F4_mul_Pi4,
      S4_mul_Pi4, C4_mul_Pi4, A4_mul_Pi4]
  simp

theorem Qbox_row_sum_zero (h k l m : ℝ) (i : Fin 4) : ∑ j : Fin 4, Qbox h k l m i j = 0 := by
  have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i 0) (Qbox_mul_Pi4 h k l m)
  simp only [Matrix.mul_apply, Pi4, Matrix.of_apply, Matrix.zero_apply] at h0
  rw [← Finset.sum_mul] at h0
  linarith

theorem Qbox_col_sum_zero (h k l m : ℝ) (j : Fin 4) : ∑ i : Fin 4, Qbox h k l m i j = 0 := by
  have hPiQ : Pi4 * Qbox h k l m = 0 := by
    unfold Qbox
    rw [mul_add, mul_add, mul_add, mul_sub, mul_neg, mul_smul_comm, mul_smul_comm,
        mul_smul_comm, mul_smul_comm, Pi4_mul_U4, Pi4_mul_F4,
        Pi4_mul_S4, Pi4_mul_C4, Pi4_mul_A4]
    simp
  have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 j) hPiQ
  simp only [Matrix.mul_apply, Pi4, Matrix.of_apply, Matrix.zero_apply] at h0
  rw [← Finset.mul_sum] at h0
  linarith

theorem Qbox_isRowGenerator {h k l m : ℝ} (hbox : InBox h k l m) :
    IsRowGenerator (Qbox h k l m) :=
  ⟨fun i j hij => le_trans (le_of_lt entryBound_pos) (Qbox_offdiag_ge hbox i j hij),
   Qbox_row_sum_zero h k l m⟩

theorem Qbox_isStationary (h k l m : ℝ) : IsStationary pi4 (Qbox h k l m) := by
  intro j
  simp only [pi4, ← Finset.mul_sum, Qbox_col_sum_zero h k l m j, mul_zero]

lemma Qbox_mul_U4 (h k l m : ℝ) : Qbox h k l m * U4 = -U4 := by
  unfold Qbox
  rw [add_mul, add_mul, add_mul, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, U4_mul_U4, F4_mul_U4,
      S4_mul_U4, C4_mul_U4, A4_mul_U4]
  simp

lemma U4_mul_Qbox (h k l m : ℝ) : U4 * Qbox h k l m = -U4 := by
  unfold Qbox
  rw [mul_add, mul_add, mul_add, mul_sub, mul_neg, mul_smul_comm, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, U4_mul_U4, U4_mul_F4,
      U4_mul_S4, U4_mul_C4, U4_mul_A4]
  simp

theorem Qbox_mulVec_u4 (h k l m : ℝ) : (Qbox h k l m).mulVec u4 = fun i => -u4 i := by
  have hU_u : U4.mulVec u4 = u4 := by
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, U4, u4] <;> norm_num
  have h1 : (Qbox h k l m).mulVec u4 = (Qbox h k l m * U4).mulVec u4 := by
    rw [← Matrix.mulVec_mulVec, hU_u]
  rw [h1, Qbox_mul_U4, Matrix.neg_mulVec, hU_u]
  rfl

theorem Qbox_transpose_mulVec_u4 (h k l m : ℝ) : (Qbox h k l m)ᵀ.mulVec u4 = fun i => -u4 i := by
  have hU_T : U4ᵀ = U4 := by ext i j; simp only [Matrix.transpose_apply, U4, Matrix.of_apply]; ring
  have hQT_U : (Qbox h k l m)ᵀ * U4 = -U4 := by
    have h1 := congrArg Matrix.transpose (U4_mul_Qbox h k l m)
    rw [Matrix.transpose_mul, Matrix.transpose_neg, hU_T] at h1
    exact h1
  have hU_u : U4.mulVec u4 = u4 := by
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, U4, u4] <;> norm_num
  have h1 : (Qbox h k l m)ᵀ.mulVec u4 = ((Qbox h k l m)ᵀ * U4).mulVec u4 := by
    rw [← Matrix.mulVec_mulVec, hU_u]
  rw [h1, hQT_U, Matrix.neg_mulVec, hU_u]
  rfl

/-- Exact fast-subspace square identity `J_θ² = -ω_θ² F` for all `(k, l, m)`. -/
lemma Jbox_mul_Jbox (k l m : ℝ) : Jbox k l m * Jbox k l m = (-omegaSqBox k l m) • F4 := by
  unfold Jbox
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      S4_mul_S4, S4_mul_C4, S4_mul_A4_eq_neg,
      C4_mul_S4, C4_mul_C4, C4_mul_A4,
      A4_mul_C4, A4_mul_A4]
  ext i j
  simp only [omegaSqBox, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Fast-subspace quadratic identity `[(Q_θ + (β + h) I)² + ω_θ² I] F = 0` for all `(h, k, l, m)`. -/
theorem Qbox_fast_quadratic (h k l m : ℝ) :
    ((Qbox h k l m + (beta4 + h) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ^ 2 +
      omegaSqBox k l m • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * F4 = 0 := by
  have hFJ : F4 * Jbox k l m = Jbox k l m := by
    unfold Jbox
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        F4_mul_S4, F4_mul_C4, F4_mul_A4]
  have hQF : (Qbox h k l m + (beta4 + h) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * F4 = Jbox k l m := by
    unfold Qbox Jbox
    rw [add_mul, add_mul, add_mul, add_mul, sub_mul, neg_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        one_mul, U4_mul_F4, F4_mul_F4, S4_mul_F4, C4_mul_F4, A4_mul_F4]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
               Matrix.zero_apply, smul_eq_mul]
    ring
  have hcomm : (Qbox h k l m + (beta4 + h) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * Jbox k l m =
      Jbox k l m * Jbox k l m := by
    conv_lhs => rw [← hFJ, ← Matrix.mul_assoc, hQF]
  rw [add_mul, sq, Matrix.mul_assoc, hQF, hcomm, Jbox_mul_Jbox, smul_mul_assoc, one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

/-- Uniform squared-frequency bounds `7/1000 < Ω_*² ≤ ω_θ² < 1/50` throughout the box. -/
theorem omegaSqBox_bounds {h k l m : ℝ} (hbox : InBox h k l m) :
    (7 / 1000 : ℝ) < omegaSqBound ∧
    omegaSqBound ≤ omegaSqBox k l m ∧
    omegaSqBox k l m < 1 / 50 := by
  have hm_lo : 1 - deltaBox ≤ 1 + m := by linarith [(abs_le.mp hbox.2.2.2).1]
  have hm_hi : 1 + m ≤ 1 + deltaBox := by linarith [(abs_le.mp hbox.2.2.2).2]
  have hk_lo : 1 - deltaBox ≤ 1 + k := by linarith [(abs_le.mp hbox.2.1).1]
  have hk_hi : 1 + k ≤ 1 + deltaBox := by linarith [(abs_le.mp hbox.2.1).2]
  have hl_sq : l ^ 2 ≤ deltaBox ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg l) hbox.2.2.1 2
  have hm_sq_lo : (1 - deltaBox) ^ 2 ≤ (1 + m) ^ 2 :=
    pow_le_pow_left₀ (by unfold deltaBox; norm_num) hm_lo 2
  have hm_sq_hi : (1 + m) ^ 2 ≤ (1 + deltaBox) ^ 2 :=
    pow_le_pow_left₀ (by unfold deltaBox at hm_lo; linarith) hm_hi 2
  have hk_sq_lo : (1 - deltaBox) ^ 2 ≤ (1 + k) ^ 2 :=
    pow_le_pow_left₀ (by unfold deltaBox; norm_num) hk_lo 2
  have hk_sq_hi : (1 + k) ^ 2 ≤ (1 + deltaBox) ^ 2 :=
    pow_le_pow_left₀ (by unfold deltaBox at hk_lo; linarith) hk_hi 2
  have ha2_pos : 0 < a2_val := by unfold a2_val; norm_num
  have hs2_pos : 0 < s2_val := by unfold s2_val; norm_num
  have h1 : (7 / 1000 : ℝ) < omegaSqBound := by unfold omegaSqBound; norm_num
  have h2 : omegaSqBound ≤ omegaSqBox k l m := by
    have heq : omegaSqBound =
        (1 - deltaBox) ^ 2 * a2_val - (1 + deltaBox) ^ 2 * s2_val -
          4 * deltaBox ^ 2 * a2_val * s2_val := by
      unfold omegaSqBound deltaBox a2_val s2_val; norm_num
    rw [heq]
    unfold omegaSqBox
    have hprod : 0 < 4 * a2_val * s2_val := by positivity
    have ha := mul_le_mul_of_nonneg_right hm_sq_lo (le_of_lt ha2_pos)
    have hb := mul_le_mul_of_nonneg_right hk_sq_hi (le_of_lt hs2_pos)
    have hc : 4 * l ^ 2 * a2_val * s2_val ≤ 4 * deltaBox ^ 2 * a2_val * s2_val := by
      have hm := mul_le_mul_of_nonneg_right hl_sq (le_of_lt hprod)
      have hL : 4 * l ^ 2 * a2_val * s2_val = l ^ 2 * (4 * a2_val * s2_val) := by ring
      have hR : 4 * deltaBox ^ 2 * a2_val * s2_val = deltaBox ^ 2 * (4 * a2_val * s2_val) := by ring
      linarith
    linarith
  have h3 : omegaSqBox k l m < 1 / 50 := by
    have hup : (1 + deltaBox) ^ 2 * a2_val - (1 - deltaBox) ^ 2 * s2_val < 1 / 50 := by
      unfold deltaBox a2_val s2_val; norm_num
    unfold omegaSqBox
    have ha := mul_le_mul_of_nonneg_right hm_sq_hi (le_of_lt ha2_pos)
    have hb := mul_le_mul_of_nonneg_right hk_sq_lo (le_of_lt hs2_pos)
    have hnn : 0 ≤ 4 * l ^ 2 * a2_val * s2_val := by positivity
    linarith
  exact ⟨h1, h2, h3⟩

/-- Exact commutator formula `[Q_θ, Q_θᵀ] = 2(1 + m)((1 + k) C - 4 a² l S)` for all `(h,k,l,m)`. -/
theorem Qbox_commutator (h k l m : ℝ) :
    Qbox h k l m * (Qbox h k l m)ᵀ - (Qbox h k l m)ᵀ * Qbox h k l m =
      (2 * (1 + m)) • ((1 + k) • C4 - (4 * a2_val * l) • S4) := by
  have hU_T : U4ᵀ = U4 := by ext i j; simp only [Matrix.transpose_apply, U4, Matrix.of_apply]; ring
  set Sym := -U4 - (beta4 + h) • F4 + (1 + k) • S4 + l • C4
  have hSym_T : Symᵀ = Sym := by
    simp only [Sym, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
               Matrix.transpose_smul, hU_T, F4_symm, S4_transpose, C4_transpose]
  have hQ : Qbox h k l m = Sym + (1 + m) • A4 := rfl
  have hQT : (Qbox h k l m)ᵀ = Sym - (1 + m) • A4 := by
    rw [hQ, Matrix.transpose_add, Matrix.transpose_smul, hSym_T, A4_transpose]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hcomm_SA : A4 * Sym - Sym * A4 = (1 + k) • C4 - (4 * a2_val * l) • S4 := by
    dsimp only [Sym]
    simp only [mul_add, mul_sub, mul_neg, mul_smul_comm,
        add_mul, sub_mul, neg_mul, smul_mul_assoc,
        A4_mul_U4, U4_mul_A4, A4_mul_F4, F4_mul_A4, A4_mul_C4, C4_mul_A4,
        S4_mul_A4_eq_neg]
    rw [C4_eq_two_mul_A4_mul_S4]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
               Matrix.zero_apply, smul_eq_mul]
    ring
  rw [hQT, hQ]
  calc
    (Sym + (1 + m) • A4) * (Sym - (1 + m) • A4) - (Sym - (1 + m) • A4) * (Sym + (1 + m) • A4)
        = (2 * (1 + m)) • (A4 * Sym - Sym * A4) := by
            simp only [add_mul, sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
    _ = (2 * (1 + m)) • ((1 + k) • C4 - (4 * a2_val * l) • S4) := by rw [hcomm_SA]

/-- Uniform nonnormality across the entire continuous four-parameter box `InBox h k l m`
(Section 7, Theorem 7.1). -/
theorem Qbox_not_normal {h k l m : ℝ} (hbox : InBox h k l m) :
    Qbox h k l m * (Qbox h k l m)ᵀ ≠ (Qbox h k l m)ᵀ * Qbox h k l m := by
  intro heq
  have h0 : Qbox h k l m * (Qbox h k l m)ᵀ - (Qbox h k l m)ᵀ * Qbox h k l m = 0 :=
    sub_eq_zero.mpr heq
  rw [Qbox_commutator] at h0
  have htr := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => (C4 * M).trace) h0
  rw [mul_zero, Matrix.trace_zero, mul_smul_comm, mul_sub, mul_smul_comm, mul_smul_comm,
      C4_mul_C4, C4_mul_S4] at htr
  simp only [Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
             trace_F4, trace_A4, mul_zero, sub_zero] at htr
  have hm_pos : 0 < 1 + m := by
    have hm_lo := (abs_le.mp hbox.2.2.2).1
    unfold deltaBox at hm_lo; linarith
  have hk_pos : 0 < 1 + k := by
    have hk_lo := (abs_le.mp hbox.2.1).1
    unfold deltaBox at hk_lo; linarith
  have ha2_pos : 0 < a2_val := by unfold a2_val; norm_num
  have hs2_pos : 0 < s2_val := by unfold s2_val; norm_num
  have hprod_pos : 0 < 2 * (1 + m) * ((1 + k) * (4 * a2_val * s2_val * 2)) := by positivity
  linarith

end UniformBoxProperties

section UniformBoxSemigroup

lemma omegaBox_pos {h k l m : ℝ} (hbox : InBox h k l m) : 0 < omegaBox k l m :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le omegaSqBound_pos (omegaSqBox_bounds hbox).2.1)

lemma one_div_omegaBox_lt_twelve {h k l m : ℝ} (hbox : InBox h k l m) :
    1 / omegaBox k l m < 12 := by
  have hlo := (omegaSqBox_bounds hbox).2.1
  have h144 : (1 / 144 : ℝ) < omegaSqBound := by unfold omegaSqBound; norm_num
  have hsq : omegaBox k l m ^ 2 = omegaSqBox k l m :=
    Real.sq_sqrt (le_of_lt (lt_of_lt_of_le omegaSqBound_pos hlo))
  have hpos := omegaBox_pos hbox
  have hgt : 1 / 12 < omegaBox k l m := by nlinarith
  rw [div_lt_iff₀ hpos]
  linarith

lemma abs_Jbox_le_one {h k l m : ℝ} (hbox : InBox h k l m) (i j : Fin 4) :
    |Jbox k l m i j| ≤ 1 := by
  have h1 : |Jbox k l m i j| ≤
      (1 + deltaBox) * |S4 i j| + deltaBox * |C4 i j| + (1 + deltaBox) * |A4 i j| := by
    unfold Jbox
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hk : |1 + k| ≤ 1 + deltaBox := by
      have ha := abs_le.mp hbox.2.1
      rw [abs_of_nonneg (by unfold deltaBox at ha; linarith)]
      linarith
    have hm : |1 + m| ≤ 1 + deltaBox := by
      have ha := abs_le.mp hbox.2.2.2
      rw [abs_of_nonneg (by unfold deltaBox at ha; linarith)]
      linarith
    have ht1 := abs_add_le ((1 + k) * S4 i j + l * C4 i j) ((1 + m) * A4 i j)
    have ht2 := abs_add_le ((1 + k) * S4 i j) (l * C4 i j)
    rw [abs_mul] at ht1
    rw [abs_mul, abs_mul] at ht2
    have hm1 := mul_le_mul_of_nonneg_right hk (abs_nonneg (S4 i j))
    have hm2 := mul_le_mul_of_nonneg_right hbox.2.2.1 (abs_nonneg (C4 i j))
    have hm3 := mul_le_mul_of_nonneg_right hm (abs_nonneg (A4 i j))
    linarith
  have h2 : (1 + deltaBox) * |S4 i j| + deltaBox * |C4 i j| + (1 + deltaBox) * |A4 i j| ≤ 1 := by
    rw [A4_eq_raw, S4_eq_raw, C4_eq_raw]
    fin_cases i <;> fin_cases j <;>
      simp [A4Raw, S4Raw, C4Raw, deltaBox] <;> norm_num
  linarith

theorem semigroupQbox_zero (h k l m : ℝ) : semigroupQbox h k l m 0 = 1 := by
  unfold semigroupQbox
  simp only [neg_zero, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, zero_div,
             one_smul, zero_smul, add_zero]
  exact Pi4_add_U4_add_F4

/-- Exact entrywise Kolmogorov ODE `d/dt (e^{t Q_θ})_{ij} = (Q_θ e^{t Q_θ})_{ij}` on the box. -/
theorem semigroupQbox_hasDerivAt {h k l m : ℝ} (hbox : InBox h k l m) (i j : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => semigroupQbox h k l m s i j)
      ((Qbox h k l m * semigroupQbox h k l m t) i j) t := by
  set βh := beta4 + h
  set ω := omegaBox k l m
  have hω_pos : 0 < ω := omegaBox_pos hbox
  have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
  have hω_sq : ω ^ 2 = omegaSqBox k l m :=
    Real.sq_sqrt (le_of_lt (lt_of_lt_of_le omegaSqBound_pos (omegaSqBox_bounds hbox).2.1))
  have hQPi : Qbox h k l m * Pi4 = 0 := Qbox_mul_Pi4 h k l m
  have hQF : Qbox h k l m * F4 = (-βh) • F4 + Jbox k l m := by
    unfold Qbox Jbox
    rw [add_mul, add_mul, add_mul, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, U4_mul_F4, F4_mul_F4, S4_mul_F4, C4_mul_F4, A4_mul_F4]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
               Matrix.zero_apply, smul_eq_mul, βh]
    ring
  have hQJ : Qbox h k l m * Jbox k l m = (-βh) • Jbox k l m - omegaSqBox k l m • F4 := by
    have hFJ : F4 * Jbox k l m = Jbox k l m := by
      unfold Jbox
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
          F4_mul_S4, F4_mul_C4, F4_mul_A4]
    calc
      Qbox h k l m * Jbox k l m = (Qbox h k l m * F4) * Jbox k l m := by
            rw [Matrix.mul_assoc, hFJ]
      _ = ((-βh) • F4 + Jbox k l m) * Jbox k l m := by rw [hQF]
      _ = (-βh) • Jbox k l m + (-omegaSqBox k l m) • F4 := by
            rw [add_mul, smul_mul_assoc, hFJ, Jbox_mul_Jbox]
      _ = (-βh) • Jbox k l m - omegaSqBox k l m • F4 := by
            ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hQmul : Qbox h k l m * semigroupQbox h k l m t =
      (-Real.exp (-t)) • U4 +
        Real.exp (-βh * t) •
          ((-βh * Real.cos (ω * t) - ω * Real.sin (ω * t)) • F4 +
            (Real.cos (ω * t) - βh * (Real.sin (ω * t) / ω)) • Jbox k l m) := by
    unfold semigroupQbox
    rw [mul_add, mul_add, hQPi, zero_add, mul_smul_comm, Qbox_mul_U4,
        mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, hQF, hQJ]
    have hmul : (Real.sin (omegaBox k l m * t) / omegaBox k l m) * omegaSqBox k l m =
        omegaBox k l m * Real.sin (omegaBox k l m * t) := by
      dsimp only [ω] at hω_sq hω_ne
      rw [← hω_sq]
      calc
        Real.sin (omegaBox k l m * t) / omegaBox k l m * omegaBox k l m ^ 2
            = (Real.sin (omegaBox k l m * t) / omegaBox k l m * omegaBox k l m) *
                omegaBox k l m := by ring
        _ = omegaBox k l m * Real.sin (omegaBox k l m * t) := by
              rw [div_mul_cancel₀ _ hω_ne]; ring
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
               smul_eq_mul, βh, ω]
    calc
      Real.exp (-t) * -U4 a b +
          Real.exp (-(beta4 + h) * t) *
            (Real.cos (omegaBox k l m * t) * (-(beta4 + h) * F4 a b + Jbox k l m a b) +
              Real.sin (omegaBox k l m * t) / omegaBox k l m *
                (-(beta4 + h) * Jbox k l m a b - omegaSqBox k l m * F4 a b))
          = -Real.exp (-t) * U4 a b +
              Real.exp (-(beta4 + h) * t) *
                ((-(beta4 + h) * Real.cos (omegaBox k l m * t) -
                    (Real.sin (omegaBox k l m * t) / omegaBox k l m * omegaSqBox k l m)) * F4 a b +
                  (Real.cos (omegaBox k l m * t) -
                    (beta4 + h) * (Real.sin (omegaBox k l m * t) / omegaBox k l m)) *
                    Jbox k l m a b) := by ring
      _ = -Real.exp (-t) * U4 a b +
            Real.exp (-(beta4 + h) * t) *
              ((-(beta4 + h) * Real.cos (omegaBox k l m * t) -
                  omegaBox k l m * Real.sin (omegaBox k l m * t)) * F4 a b +
                (Real.cos (omegaBox k l m * t) -
                  (beta4 + h) * (Real.sin (omegaBox k l m * t) / omegaBox k l m)) *
                  Jbox k l m a b) := by rw [hmul]
  rw [hQmul]
  have hd_pi : HasDerivAt (fun _ : ℝ => Pi4 i j) 0 t := hasDerivAt_const t (Pi4 i j)
  have hd_u : HasDerivAt (fun s : ℝ => Real.exp (-s) * U4 i j) (-Real.exp (-t) * U4 i j) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s) * U4 i j)
        (Real.exp (-t) * (-1) * U4 i j) t :=
      ((hasDerivAt_id t).neg.exp).mul_const (U4 i j)
    have heq : Real.exp (-t) * (-1) * U4 i j = -Real.exp (-t) * U4 i j := by ring
    rwa [heq] at h1
  have hd_eb : HasDerivAt (fun s : ℝ => Real.exp (-βh * s)) (Real.exp (-βh * t) * (-βh)) t := by
    have h1 : HasDerivAt (fun s : ℝ => -βh * s) (-βh * 1) t := (hasDerivAt_id t).const_mul (-βh)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-βh * s))
        (Real.exp (-βh * t) * (-βh * 1)) t := h1.exp
    have heq : Real.exp (-βh * t) * (-βh * 1) = Real.exp (-βh * t) * (-βh) := by ring
    rwa [heq] at h2
  have hd_cos : HasDerivAt (fun s : ℝ => Real.cos (ω * s) * F4 i j)
      ((-Real.sin (ω * t) * ω) * F4 i j) t := by
    have h1 : HasDerivAt (fun s : ℝ => ω * s) (ω * 1) t := (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (ω * s) * F4 i j)
        ((-Real.sin (ω * t) * (ω * 1)) * F4 i j) t := h1.cos.mul_const (F4 i j)
    have heq : (-Real.sin (ω * t) * (ω * 1)) * F4 i j = (-Real.sin (ω * t) * ω) * F4 i j := by ring
    rwa [heq] at h2
  have hd_sin : HasDerivAt (fun s : ℝ => (Real.sin (ω * s) / ω) * Jbox k l m i j)
      (Real.cos (ω * t) * Jbox k l m i j) t := by
    have h1 : HasDerivAt (fun s : ℝ => ω * s) (ω * 1) t := (hasDerivAt_id t).const_mul ω
    have h3 : HasDerivAt (fun s : ℝ => (Real.sin (ω * s) / ω) * Jbox k l m i j)
        (Real.cos (ω * t) * (ω * 1) / ω * Jbox k l m i j) t :=
      (h1.sin.div_const ω).mul_const (Jbox k l m i j)
    have hsimp : Real.cos (ω * t) * (ω * 1) / ω * Jbox k l m i j =
        Real.cos (ω * t) * Jbox k l m i j := by
      rw [mul_one, mul_div_cancel_right₀ _ hω_ne]
    rwa [hsimp] at h3
  have hd_all : HasDerivAt
      (fun s : ℝ => (Pi4 i j + Real.exp (-s) * U4 i j) +
        Real.exp (-βh * s) *
          (Real.cos (ω * s) * F4 i j + (Real.sin (ω * s) / ω) * Jbox k l m i j))
      ((0 + -Real.exp (-t) * U4 i j) +
        (Real.exp (-βh * t) * (-βh) *
            (Real.cos (ω * t) * F4 i j + (Real.sin (ω * t) / ω) * Jbox k l m i j) +
          Real.exp (-βh * t) *
            ((-Real.sin (ω * t) * ω) * F4 i j + Real.cos (ω * t) * Jbox k l m i j))) t :=
    (hd_pi.add hd_u).add (hd_eb.mul (hd_cos.add hd_sin))
  have hfun : (fun s => semigroupQbox h k l m s i j) =
      fun s => (Pi4 i j + Real.exp (-s) * U4 i j) +
        Real.exp (-βh * s) *
          (Real.cos (ω * s) * F4 i j + (Real.sin (ω * s) / ω) * Jbox k l m i j) := by
    funext s
    simp only [semigroupQbox, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, βh, ω]
  rw [hfun]
  have hdeq :
      (0 + -Real.exp (-t) * U4 i j) +
        (Real.exp (-βh * t) * (-βh) *
            (Real.cos (ω * t) * F4 i j + (Real.sin (ω * t) / ω) * Jbox k l m i j) +
          Real.exp (-βh * t) *
            ((-Real.sin (ω * t) * ω) * F4 i j + Real.cos (ω * t) * Jbox k l m i j)) =
      ((-Real.exp (-t)) • U4 +
        Real.exp (-βh * t) •
          ((-βh * Real.cos (ω * t) - ω * Real.sin (ω * t)) • F4 +
            (Real.cos (ω * t) - βh * (Real.sin (ω * t) / ω)) • Jbox k l m)) i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rwa [hdeq] at hd_all

/-- Uniform semigroup comparison across the entire four-parameter box (Section 7, line 657):
`|e^{t Q_θ}(i,j) - e^{t B}(i,j)| ≤ 15 e^{-γ t}` for all `θ ∈ [-δ, δ]⁴` and `t ≥ 0`. -/
theorem semigroupQbox_sub_semigroupB4_uniform {h k l m t : ℝ}
    (hbox : InBox h k l m) (ht : 0 ≤ t) (i j : Fin 4) :
    |semigroupQbox h k l m t i j - semigroupB4 t i j| ≤ 15 * Real.exp (-gamma4 * t) := by
  have hβh : betaStar ≤ beta4 + h := by
    have hh := (abs_le.mp hbox.1).1
    rw [← betaStar_eq]; linarith
  have hγβ : gamma4 < beta4 + h := lt_of_lt_of_le gamma4_lt_betaStar hβh
  have hω_pos : 0 < omegaBox k l m := omegaBox_pos hbox
  have h12 : 1 / omegaBox k l m < 12 := one_div_omegaBox_lt_twelve hbox
  have hdiff :
      semigroupQbox h k l m t i j - semigroupB4 t i j =
        Real.exp (-(beta4 + h) * t) *
            (Real.cos (omegaBox k l m * t) * F4 i j +
              (Real.sin (omegaBox k l m * t) / omegaBox k l m) * Jbox k l m i j) -
          Real.exp (-gamma4 * t) * W_gamma4 i j -
          Real.exp (-Gamma4 * t) * W_Gamma4 i j := by
    simp only [semigroupQbox, semigroupB4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hfast :
      |Real.cos (omegaBox k l m * t) * F4 i j +
          (Real.sin (omegaBox k l m * t) / omegaBox k l m) * Jbox k l m i j| ≤ 13 := by
    have h1 : |Real.cos (omegaBox k l m * t) * F4 i j| ≤ 1 := by
      rw [abs_mul]
      calc
        |Real.cos (omegaBox k l m * t)| * |F4 i j| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_cos_le_one _) (abs_F4_le_one i j) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have h2 : |(Real.sin (omegaBox k l m * t) / omegaBox k l m) * Jbox k l m i j| ≤ 12 := by
      rw [abs_mul, abs_div, abs_of_pos hω_pos]
      have hs : |Real.sin (omegaBox k l m * t)| / omegaBox k l m ≤ 12 :=
        le_trans (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt hω_pos))
          (le_of_lt h12)
      calc
        |Real.sin (omegaBox k l m * t)| / omegaBox k l m * |Jbox k l m i j| ≤ 12 * 1 :=
          mul_le_mul hs (abs_Jbox_le_one hbox i j) (abs_nonneg _) (by norm_num)
        _ = 12 := mul_one 12
    linarith [abs_add_le (Real.cos (omegaBox k l m * t) * F4 i j)
        ((Real.sin (omegaBox k l m * t) / omegaBox k l m) * Jbox k l m i j)]
  have heb : Real.exp (-(beta4 + h) * t) ≤ Real.exp (-gamma4 * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have heG : Real.exp (-Gamma4 * t) ≤ Real.exp (-gamma4 * t) :=
    Real.exp_le_exp.mpr (by nlinarith [gamma4_lt_Gamma4])
  rw [hdiff]
  have htri1 := abs_sub
      (Real.exp (-(beta4 + h) * t) *
          (Real.cos (omegaBox k l m * t) * F4 i j +
            (Real.sin (omegaBox k l m * t) / omegaBox k l m) * Jbox k l m i j) -
        Real.exp (-gamma4 * t) * W_gamma4 i j)
      (Real.exp (-Gamma4 * t) * W_Gamma4 i j)
  have htri2 := abs_sub
      (Real.exp (-(beta4 + h) * t) *
          (Real.cos (omegaBox k l m * t) * F4 i j +
            (Real.sin (omegaBox k l m * t) / omegaBox k l m) * Jbox k l m i j))
      (Real.exp (-gamma4 * t) * W_gamma4 i j)
  have ht1 :
      |Real.exp (-(beta4 + h) * t) *
          (Real.cos (omegaBox k l m * t) * F4 i j +
            (Real.sin (omegaBox k l m * t) / omegaBox k l m) * Jbox k l m i j)| ≤
        13 * Real.exp (-gamma4 * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-(beta4 + h) * t) *
          |Real.cos (omegaBox k l m * t) * F4 i j +
            (Real.sin (omegaBox k l m * t) / omegaBox k l m) * Jbox k l m i j|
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

end UniformBoxSemigroup

end NonnormalObservationCost
