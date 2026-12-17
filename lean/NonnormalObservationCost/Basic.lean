import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Basic definitions: weighted `L²(π)` space, reversible generators, Dirichlet forms, and KL bounds

This module establishes the finite-state inner product, generator, reversibility, Dirichlet-form,
and divergence foundations used throughout Samuil Petkov's paper
*Observation cost of nonequilibrium in nonnormal networks: a matched exponent for an explicit
four-state generator* (Hexagon 2611.00661v1), specifically:

* Section 2: weighted inner product `⟨f, g⟩_π`, elementary chi-square relative entropy bound
  (Eq. (1)), and the binary data-processing constant `h_α = (1 - 2α) log((1 - α)/α) > 0`;
* Sections 3 and 5: the Dirichlet-form edge-sum identity and the finite-lag hidden-model
  Dirichlet identity (Eq. (4)).
-/

namespace NonnormalObservationCost

section WeightedL2

/-- Weighted inner product `⟨f, g⟩_π = ∑ i, π i * f i * g i` on a finite state space. -/
def piInner {ι : Type*} [Fintype ι] (π f g : ι → ℝ) : ℝ :=
  ∑ i : ι, π i * f i * g i

/-- Squared weighted `L²(π)` norm `‖f‖_π² = ⟨f, f⟩_π`. -/
def piNormSq {ι : Type*} [Fintype ι] (π f : ι → ℝ) : ℝ :=
  piInner π f f

/-- Positive finite probability distribution on `ι`. -/
def IsProbVec {ι : Type*} [Fintype ι] (π : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < π i) ∧ ∑ i : ι, π i = 1

/-- Finite continuous-time Markov chain row generator: nonnegative off-diagonals and zero row sums. -/
def IsRowGenerator {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) : Prop :=
  (∀ i j : ι, i ≠ j → 0 ≤ Q i j) ∧ ∀ i : ι, ∑ j : ι, Q i j = 0

/-- Stationarity of `π` for a row generator `Q`: `πᵀ Q = 0`. -/
def IsStationary {ι : Type*} [Fintype ι] (π : ι → ℝ) (Q : Matrix ι ι ℝ) : Prop :=
  ∀ j : ι, ∑ i : ι, π i * Q i j = 0

/-- `π`-reversibility (detailed balance) of a row generator `R`: `π_i R_{ij} = π_j R_{ji}`. -/
def IsReversibleGenerator {ι : Type*} [Fintype ι] (π : ι → ℝ) (R : Matrix ι ι ℝ) : Prop :=
  IsRowGenerator R ∧ ∀ i j : ι, π i * R i j = π j * R j i

/-- The `L²(π)`-adjoint `Q^♯ = D_π⁻¹ Qᵀ D_π` of a matrix `Q`. -/
noncomputable def piAdjoint {ι : Type*} (π : ι → ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (π j / π i) * Q j i

/-- Bilinear Dirichlet form `⟨f, -R g⟩_π`. -/
def dirichletForm {ι : Type*} [Fintype ι] (π : ι → ℝ) (R : Matrix ι ι ℝ) (f g : ι → ℝ) : ℝ :=
  piInner π f (fun i => -(R.mulVec g i))

lemma piInner_comm {ι : Type*} [Fintype ι] (π f g : ι → ℝ) :
    piInner π f g = piInner π g f := by
  unfold piInner
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma piInner_add_left {ι : Type*} [Fintype ι] (π f₁ f₂ g : ι → ℝ) :
    piInner π (fun i => f₁ i + f₂ i) g = piInner π f₁ g + piInner π f₂ g := by
  unfold piInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma piInner_add_right {ι : Type*} [Fintype ι] (π f g₁ g₂ : ι → ℝ) :
    piInner π f (fun i => g₁ i + g₂ i) = piInner π f g₁ + piInner π f g₂ := by
  rw [piInner_comm, piInner_add_left, piInner_comm π g₁ f, piInner_comm π g₂ f]

lemma piInner_sub_left {ι : Type*} [Fintype ι] (π f₁ f₂ g : ι → ℝ) :
    piInner π (fun i => f₁ i - f₂ i) g = piInner π f₁ g - piInner π f₂ g := by
  unfold piInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma piInner_sub_right {ι : Type*} [Fintype ι] (π f g₁ g₂ : ι → ℝ) :
    piInner π f (fun i => g₁ i - g₂ i) = piInner π f g₁ - piInner π f g₂ := by
  rw [piInner_comm, piInner_sub_left, piInner_comm π g₁ f, piInner_comm π g₂ f]

lemma piInner_smul_left {ι : Type*} [Fintype ι] (π : ι → ℝ) (c : ℝ) (f g : ι → ℝ) :
    piInner π (fun i => c * f i) g = c * piInner π f g := by
  unfold piInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma piInner_smul_right {ι : Type*} [Fintype ι] (π : ι → ℝ) (c : ℝ) (f g : ι → ℝ) :
    piInner π f (fun i => c * g i) = c * piInner π f g := by
  rw [piInner_comm, piInner_smul_left, piInner_comm]

lemma piInner_neg_right {ι : Type*} [Fintype ι] (π f g : ι → ℝ) :
    piInner π f (fun i => -g i) = -piInner π f g := by
  have h := piInner_smul_right π (-1) f g
  simpa only [neg_one_mul] using h

lemma piNormSq_nonneg {ι : Type*} [Fintype ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (f : ι → ℝ) :
    0 ≤ piNormSq π f := by
  unfold piNormSq piInner
  refine Finset.sum_nonneg fun i _ => ?_
  have hsq : 0 ≤ f i * f i := mul_self_nonneg (f i)
  have hrew : π i * f i * f i = π i * (f i * f i) := by ring
  rw [hrew]
  exact mul_nonneg (hπ i) hsq

lemma piNormSq_pos_of_ne_zero {ι : Type*} [Fintype ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) {f : ι → ℝ} (hf : f ≠ 0) :
    0 < piNormSq π f := by
  have hne : ∃ i : ι, f i ≠ 0 :=
    Classical.not_forall.mp fun hall => hf (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  have hterm : 0 < π i₀ * f i₀ * f i₀ := by
    have hsq : 0 < f i₀ * f i₀ := mul_self_pos.mpr hi₀
    have hrew : π i₀ * f i₀ * f i₀ = π i₀ * (f i₀ * f i₀) := by ring
    rw [hrew]
    exact mul_pos (hπ i₀) hsq
  unfold piNormSq piInner
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, hterm⟩
  have hrew : π i * f i * f i = π i * (f i * f i) := by ring
  rw [hrew]
  exact mul_nonneg (le_of_lt (hπ i)) (mul_self_nonneg (f i))

lemma piInner_cauchy_schwarz {ι : Type*} [Fintype ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (f g : ι → ℝ) :
    (piInner π f g) ^ 2 ≤ piNormSq π f * piNormSq π g := by
  by_cases hg : piNormSq π g = 0
  · have hzero : piInner π f g = 0 := by
      have hall : ∀ i ∈ (Finset.univ : Finset ι), π i * g i * g i = 0 := by
        rw [← Finset.sum_eq_zero_iff_of_nonneg]
        · exact hg
        · intro i _
          have hrew : π i * g i * g i = π i * (g i * g i) := by ring
          rw [hrew]
          exact mul_nonneg (hπ i) (mul_self_nonneg (g i))
      unfold piInner
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi0 := hall i hi
      by_cases hpi : π i = 0
      · simp [hpi]
      · have hgg : g i * g i = 0 := by
          have hmul0 : π i * (g i * g i) = 0 := by rw [← mul_assoc]; exact hi0
          exact (mul_eq_zero.mp hmul0).resolve_left hpi
        have hgi : g i = 0 := mul_self_eq_zero.mp hgg
        simp [hgi]
    rw [hzero, hg]
    norm_num
  · have hgpos : 0 < piNormSq π g :=
      lt_of_le_of_ne (piNormSq_nonneg hπ g) (Ne.symm hg)
    set t : ℝ := piInner π f g / piNormSq π g
    have hnn : 0 ≤ piNormSq π (fun i => f i - t * g i) :=
      piNormSq_nonneg hπ _
    have hexp :
        piNormSq π (fun i => f i - t * g i) =
          piNormSq π f - 2 * t * piInner π f g + t ^ 2 * piNormSq π g := by
      unfold piNormSq piInner
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hexp] at hnn
    have hmul : 0 ≤ piNormSq π g *
        (piNormSq π f - 2 * t * piInner π f g + t ^ 2 * piNormSq π g) :=
      mul_nonneg (le_of_lt hgpos) hnn
    have ht : t * piNormSq π g = piInner π f g := div_mul_cancel₀ _ hg
    have hsim :
        piNormSq π g * (piNormSq π f - 2 * t * piInner π f g + t ^ 2 * piNormSq π g) =
          piNormSq π f * piNormSq π g - (piInner π f g) ^ 2 := by
      calc
        piNormSq π g * (piNormSq π f - 2 * t * piInner π f g + t ^ 2 * piNormSq π g)
            = piNormSq π f * piNormSq π g
              - 2 * (t * piNormSq π g) * piInner π f g
              + (t * piNormSq π g) ^ 2 := by ring
        _ = piNormSq π f * piNormSq π g - (piInner π f g) ^ 2 := by rw [ht]; ring
    linarith

lemma abs_piInner_le_sqrt {ι : Type*} [Fintype ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (f g : ι → ℝ) :
    |piInner π f g| ≤ Real.sqrt (piNormSq π f) * Real.sqrt (piNormSq π g) := by
  have hcs := piInner_cauchy_schwarz hπ f g
  have h1 : 0 ≤ Real.sqrt (piNormSq π f) * Real.sqrt (piNormSq π g) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (|piInner π f g|) ^ 2 ≤ (Real.sqrt (piNormSq π f) * Real.sqrt (piNormSq π g)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (piNormSq_nonneg hπ f), Real.sq_sqrt (piNormSq_nonneg hπ g)]
    exact hcs
  nlinarith [abs_nonneg (piInner π f g)]

lemma piAdjoint_inner {ι : Type*} [Fintype ι] {π : ι → ℝ}
    (hπ : ∀ i, π i ≠ 0) (Q : Matrix ι ι ℝ) (f g : ι → ℝ) :
    piInner π f ((piAdjoint π Q).mulVec g) = piInner π (Q.mulVec f) g := by
  unfold piInner piAdjoint
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hpi : π i ≠ 0 := hπ i
  have hmul : π i * (π j / π i) = π j := by
    rw [mul_comm (π i), div_mul_cancel₀ (π j) hpi]
  calc
    π i * f i * (π j / π i * Q j i * g j)
        = (π i * (π j / π i)) * f i * Q j i * g j := by ring
    _ = π j * f i * Q j i * g j := by rw [hmul]
    _ = π j * (Q j i * f i) * g j := by ring

lemma isStationary_of_isReversible {ι : Type*} [Fintype ι] {π : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsReversibleGenerator π R) : IsStationary π R := by
  intro j
  calc
    ∑ i : ι, π i * R i j = ∑ i : ι, π j * R j i := by
      refine Finset.sum_congr rfl fun i _ => hR.2 i j
    _ = π j * ∑ i : ι, R j i := by rw [← Finset.mul_sum]
    _ = π j * 0 := by rw [hR.1.2 j]
    _ = 0 := mul_zero _

end WeightedL2

section DirichletForm

/-- Exact edge-sum identity for the Dirichlet form of any `π`-reversible generator:
`⟨f, -R g⟩_π = (1/2) ∑_{i,j} π_i R_{ij} (f_i - f_j)(g_i - g_j)`. -/
theorem dirichletForm_eq_half_sum {ι : Type*} [Fintype ι] {π : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsReversibleGenerator π R) (f g : ι → ℝ) :
    dirichletForm π R f g =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, π i * R i j * (f i - f j) * (g i - g j) := by
  have hrow := hR.1.2
  have hrev := hR.2
  have hT1 : (∑ i : ι, ∑ j : ι, π i * R i j * f i * g i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    calc
      ∑ j : ι, π i * R i j * f i * g i
          = ∑ j : ι, (π i * f i * g i) * R i j :=
              Finset.sum_congr rfl fun j _ => by ring
      _ = (π i * f i * g i) * ∑ j : ι, R i j := by rw [← Finset.mul_sum]
      _ = (π i * f i * g i) * 0 := by rw [hrow i]
      _ = 0 := mul_zero _
  have hT3 : (∑ i : ι, ∑ j : ι, π i * R i j * f j * g j) = 0 := by
    calc
      ∑ i : ι, ∑ j : ι, π i * R i j * f j * g j
          = ∑ i : ι, ∑ j : ι, π j * R j i * f j * g j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hrev i j]
      _ = ∑ j : ι, ∑ i : ι, π j * R j i * f j * g j := Finset.sum_comm
      _ = 0 := hT1
  have hT4 :
      (∑ i : ι, ∑ j : ι, π i * R i j * f j * g i) =
        ∑ i : ι, ∑ j : ι, π i * R i j * f i * g j := by
    calc
      ∑ i : ι, ∑ j : ι, π i * R i j * f j * g i
          = ∑ i : ι, ∑ j : ι, π j * R j i * f j * g i := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hrev i j]
      _ = ∑ j : ι, ∑ i : ι, π j * R j i * f j * g i := Finset.sum_comm
  have hsplit :
      (∑ i : ι, ∑ j : ι, π i * R i j * (f i - f j) * (g i - g j)) =
        -2 * ∑ i : ι, ∑ j : ι, π i * R i j * f i * g j := by
    have hrew :
        ∀ i j : ι,
          π i * R i j * (f i - f j) * (g i - g j) =
            (π i * R i j * f i * g i - π i * R i j * f i * g j) +
              (π i * R i j * f j * g j - π i * R i j * f j * g i) := by
      intro i j; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hT1, hT3, hT4]
    ring
  have hdir :
      dirichletForm π R f g = -∑ i : ι, ∑ j : ι, π i * R i j * f i * g j := by
    unfold dirichletForm piInner
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, hdir]
  ring

lemma dirichletForm_symm {ι : Type*} [Fintype ι] {π : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : IsReversibleGenerator π R) (f g : ι → ℝ) :
    dirichletForm π R f g = dirichletForm π R g f := by
  rw [dirichletForm_eq_half_sum hR f g, dirichletForm_eq_half_sum hR g f]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dirichletForm_self_nonneg {ι : Type*} [Fintype ι] {π : ι → ℝ} {R : Matrix ι ι ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hR : IsReversibleGenerator π R) (f : ι → ℝ) :
    0 ≤ dirichletForm π R f f := by
  rw [dirichletForm_eq_half_sum hR f f]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hrew : π i * R i j * (f i - f j) * (f i - f j) =
        (π i * R i j) * ((f i - f j) * (f i - f j)) := by ring
    rw [hrew]
    exact mul_nonneg (mul_nonneg (hπ i) (hR.1.1 i j hij)) (mul_self_nonneg _)

/-- Finite-lag Dirichlet identity (Eq. (4) in the paper) for any finite stationary reversible
hidden transition-pair kernel `J x y = μ_x P(s)_{xy} = J y x` with marginals `∑ y, J x y = μ x`. -/
theorem finiteLag_dirichlet_eq_half_sum {ι α : Type*} [Fintype ι]
    (μ : ι → ℝ) (J : ι → ι → ℝ) (ℓ : ι → α)
    (hJ_symm : ∀ x y : ι, J x y = J y x)
    (hJ_row : ∀ x : ι, ∑ y : ι, J x y = μ x)
    (a c : α → ℝ) :
    (∑ x : ι, μ x * a (ℓ x) * c (ℓ x)) - (∑ x : ι, ∑ y : ι, J x y * a (ℓ x) * c (ℓ y)) =
      (1 / 2 : ℝ) * ∑ x : ι, ∑ y : ι, J x y * (a (ℓ x) - a (ℓ y)) * (c (ℓ x) - c (ℓ y)) := by
  have hA : (∑ x : ι, ∑ y : ι, J x y * a (ℓ x) * c (ℓ x)) =
      ∑ x : ι, μ x * a (ℓ x) * c (ℓ x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      ∑ y : ι, J x y * a (ℓ x) * c (ℓ x)
          = (∑ y : ι, J x y) * (a (ℓ x) * c (ℓ x)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => by ring
      _ = μ x * a (ℓ x) * c (ℓ x) := by rw [hJ_row x]; ring
  have hB : (∑ x : ι, ∑ y : ι, J x y * a (ℓ y) * c (ℓ y)) =
      ∑ x : ι, μ x * a (ℓ x) * c (ℓ x) := by
    calc
      ∑ x : ι, ∑ y : ι, J x y * a (ℓ y) * c (ℓ y)
          = ∑ x : ι, ∑ y : ι, J y x * a (ℓ y) * c (ℓ y) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [hJ_symm x y]
      _ = ∑ y : ι, ∑ x : ι, J y x * a (ℓ y) * c (ℓ y) := Finset.sum_comm
      _ = ∑ x : ι, μ x * a (ℓ x) * c (ℓ x) := hA
  have hC : (∑ x : ι, ∑ y : ι, J x y * a (ℓ y) * c (ℓ x)) =
      ∑ x : ι, ∑ y : ι, J x y * a (ℓ x) * c (ℓ y) := by
    calc
      ∑ x : ι, ∑ y : ι, J x y * a (ℓ y) * c (ℓ x)
          = ∑ x : ι, ∑ y : ι, J y x * a (ℓ y) * c (ℓ x) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [hJ_symm x y]
      _ = ∑ y : ι, ∑ x : ι, J y x * a (ℓ y) * c (ℓ x) := Finset.sum_comm
  have hrew :
      ∀ x y : ι,
        J x y * (a (ℓ x) - a (ℓ y)) * (c (ℓ x) - c (ℓ y)) =
          (J x y * a (ℓ x) * c (ℓ x) - J x y * a (ℓ x) * c (ℓ y)) +
            (J x y * a (ℓ y) * c (ℓ y) - J x y * a (ℓ y) * c (ℓ x)) := by
    intro x y; ring
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hA, hB, hC]
  ring

/-- Grouping the hidden finite-lag Dirichlet sum by observed label pairs `(i, j)` (Eq. (4)). -/
theorem finiteLag_dirichlet_label_sum {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (J : ι → ι → ℝ) (ℓ : ι → α) (a c : α → ℝ) :
    (∑ x : ι, ∑ y : ι, J x y * (a (ℓ x) - a (ℓ y)) * (c (ℓ x) - c (ℓ y))) =
      ∑ i : α, ∑ j : α,
        (∑ x : ι, ∑ y : ι, if ℓ x = i ∧ ℓ y = j then J x y else 0) *
          (a i - a j) * (c i - c j) := by
  let G : α → α → ι → ι → ℝ := fun i j x y =>
    if ℓ x = i ∧ ℓ y = j then J x y * (a i - a j) * (c i - c j) else 0
  have hinner :
      ∀ i j : α,
        (∑ x : ι, ∑ y : ι, if ℓ x = i ∧ ℓ y = j then J x y else 0) *
            (a i - a j) * (c i - c j) =
          ∑ x : ι, ∑ y : ι, G i j x y := by
    intro i j
    simp only [G, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : ℓ x = i ∧ ℓ y = j
    · simp only [if_pos h]
    · simp only [if_neg h, zero_mul]
  have hswap :
      (∑ i : α, ∑ j : α, ∑ x : ι, ∑ y : ι, G i j x y) =
        ∑ x : ι, ∑ y : ι, ∑ i : α, ∑ j : α, G i j x y := by
    calc
      ∑ i : α, ∑ j : α, ∑ x : ι, ∑ y : ι, G i j x y
          = ∑ i : α, ∑ x : ι, ∑ j : α, ∑ y : ι, G i j x y :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ x : ι, ∑ i : α, ∑ j : α, ∑ y : ι, G i j x y := Finset.sum_comm
      _ = ∑ x : ι, ∑ i : α, ∑ y : ι, ∑ j : α, G i j x y :=
              Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ x : ι, ∑ y : ι, ∑ i : α, ∑ j : α, G i j x y :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
  simp_rw [hinner]
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hpoint :
      (∑ i : α, ∑ j : α, G i j x y) =
        J x y * (a (ℓ x) - a (ℓ y)) * (c (ℓ x) - c (ℓ y)) := by
    have hsplit :
        ∀ i j : α,
          G i j x y =
            if ℓ x = i then (if ℓ y = j then J x y * (a i - a j) * (c i - c j) else 0) else 0 := by
      intro i j
      simp only [G]
      by_cases h1 : ℓ x = i <;> by_cases h2 : ℓ y = j <;> simp [h1, h2]
    simp_rw [hsplit]
    have hstep1 :
        ∀ i : α,
          (∑ j : α, if ℓ x = i then
              (if ℓ y = j then J x y * (a i - a j) * (c i - c j) else 0) else 0) =
            if ℓ x = i then J x y * (a i - a (ℓ y)) * (c i - c (ℓ y)) else 0 := by
      intro i
      by_cases h1 : ℓ x = i
      · simp only [h1, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
      · simp only [h1, ite_false, Finset.sum_const_zero]
    simp_rw [hstep1]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hpoint.symm

end DirichletForm

section RelativeEntropy

/-- Discrete Kullback-Leibler divergence `D_KL(p ‖ r) = ∑ j, p_j log(p_j / r_j)` (with `0 log 0 = 0`). -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (p r : ι → ℝ) : ℝ :=
  ∑ j : ι, p j * Real.log (p j / r j)

/-- Discrete Pearson chi-square divergence `∑ j, (p_j - r_j)² / r_j`. -/
noncomputable def chiSqDiv {ι : Type*} [Fintype ι] (p r : ι → ℝ) : ℝ :=
  ∑ j : ι, (p j - r j) ^ 2 / r j

/-- Elementary relative entropy bound (Eq. (1) in the paper):
for probability vectors `p, r` with `r > 0`, `D_KL(p ‖ r) ≤ ∑_j (p_j - r_j)² / r_j`. -/
theorem klDiv_le_chiSqDiv {ι : Type*} [Fintype ι] {p r : ι → ℝ}
    (hp : ∀ j : ι, 0 ≤ p j) (hr : ∀ j : ι, 0 < r j)
    (hp_sum : ∑ j : ι, p j = 1) (hr_sum : ∑ j : ι, r j = 1) :
    klDiv p r ≤ chiSqDiv p r := by
  have hterm : ∀ j : ι, p j * Real.log (p j / r j) ≤ (p j - r j) ^ 2 / r j + p j - r j := by
    intro j
    have hrne : r j ≠ 0 := ne_of_gt (hr j)
    by_cases hp0 : p j = 0
    · rw [hp0]
      have hdiv : (0 - r j) ^ 2 / r j = r j := by
        rw [div_eq_iff hrne]
        ring
      simp only [zero_mul, add_zero, hdiv, sub_self, le_refl]
    · have hppos : 0 < p j := lt_of_le_of_ne (hp j) (Ne.symm hp0)
      have hlog : Real.log (p j / r j) ≤ p j / r j - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hppos (hr j))
      have hmul : p j * Real.log (p j / r j) ≤ p j * (p j / r j - 1) :=
        mul_le_mul_of_nonneg_left hlog (hp j)
      have halg : p j * (p j / r j - 1) = (p j - r j) ^ 2 / r j + p j - r j := by
        have h1 : p j * (p j / r j - 1) * r j = ((p j - r j) ^ 2 / r j + p j - r j) * r j := by
          have hc1 : p j / r j * r j = p j := div_mul_cancel₀ (p j) hrne
          have hc2 : (p j - r j) ^ 2 / r j * r j = (p j - r j) ^ 2 := div_mul_cancel₀ _ hrne
          calc
            p j * (p j / r j - 1) * r j
                = p j * (p j / r j * r j) - p j * r j := by ring
            _ = p j * p j - p j * r j := by rw [hc1]
            _ = (p j - r j) ^ 2 + (p j - r j) * r j := by ring
            _ = (p j - r j) ^ 2 / r j * r j + (p j - r j) * r j := by rw [hc2]
            _ = ((p j - r j) ^ 2 / r j + p j - r j) * r j := by ring
        exact mul_right_cancel₀ hrne h1
      linarith
  calc
    klDiv p r = ∑ j : ι, p j * Real.log (p j / r j) := rfl
    _ ≤ ∑ j : ι, ((p j - r j) ^ 2 / r j + p j - r j) :=
          Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : ι, (p j - r j) ^ 2 / r j) + (∑ j : ι, p j) - ∑ j : ι, r j := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = chiSqDiv p r := by
          unfold chiSqDiv
          rw [hp_sum, hr_sum]
          ring

/-- Binary data-processing constant `h_α = (1 - 2α) log((1 - α) / α)` from Theorem 6.1 / 8.1. -/
noncomputable def binaryEntropyGap (α : ℝ) : ℝ :=
  (1 - 2 * α) * Real.log ((1 - α) / α)

theorem binaryEntropyGap_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    0 < binaryEntropyGap α := by
  unfold binaryEntropyGap
  have h1 : 0 < 1 - 2 * α := by linarith
  have h2 : 1 < (1 - α) / α := by
    rw [lt_div_iff₀ hα0]
    linarith
  exact mul_pos h1 (Real.log_pos h2)

theorem binaryEntropyGap_eq_symm_kl {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    (1 - α) * Real.log ((1 - α) / α) + α * Real.log (α / (1 - α)) = binaryEntropyGap α := by
  have h1a : 0 < 1 - α := by linarith
  have hlog : Real.log (α / (1 - α)) = -Real.log ((1 - α) / α) := by
    rw [Real.log_div (ne_of_gt hα0) (ne_of_gt h1a),
        Real.log_div (ne_of_gt h1a) (ne_of_gt hα0)]
    ring
  rw [hlog]
  unfold binaryEntropyGap
  ring

end RelativeEntropy

end NonnormalObservationCost
