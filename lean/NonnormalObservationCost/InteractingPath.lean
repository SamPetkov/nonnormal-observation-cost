import NonnormalObservationCost.AffineBox
import NonnormalObservationCost.ScoresAndBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Interacting path families on `Ω_d = {1, 2, 3, 4}^d` for all `d ≥ 2` (Section 8, Theorem 8.1)

This module formalizes the interacting `(5d - 1)`-parameter path families `Q̂` and `B̂` on
`Config d = Fin d → Fin 4` for **all** `d ≥ 2` from Section 8 of Samuil Petkov's paper:

* Single-site tensor embedding `embed1` and commuting two-site product `embed1 i M₁ * embed1 j M₂`;
* General path generator `pathGenerator L η = ∑_i L_i^{(i)} + ∑_e η_e L_{e_L}^{(e_L)} L_{e_R}^{(e_R)}`;
* Exact equivalence between the tensor-product formula and the explicit jump-rate formula
  (`pathGenerator_single_jump_rate`, `pathGenerator_double_jump_rate`, `pathGenerator_far_jump_zero`);
* Single-jump bracket lower bound `> 99/100` for both `Q̂` and `B̂`, off-diagonal nonnegativity,
  reciprocity, zero row and column sums (uniform stationarity `μ_d(x) = 4^{-d}`), and
  reversibility of `B̂`;
* Coordinate-only invariant subspaces (`pathGenerator_coordLift`, `pathGenerator_transpose_coordLift`)
  and global nonnormality `Q̂ Q̂ᵀ ≠ Q̂ᵀ Q̂` for all `d ≥ 2` and all box parameters;
* All `2^d` shared tensor eigenmodes `u_I(x) = ∏_{i ∈ I} u(x_i)` with exact eigenvalue
  `-r(I) = -(|I| - ∑_{{i, i+1} ⊆ I} η_i)` for both `Q̂` and `B̂`, plus exact separation
  `r(I) < γ` for `|I| ∈ {1, 2}` and `r(I) ≥ 2998/1000 > γ` for `|I| ≥ 3`;
* Path-edge bound `|E(I)| ≤ |I| - 1` for any nonempty active subset `I`, yielding the global
  fast-mode real-part lower bound `r_fast + (919/1000)(m - 1)` and the dimension-independent
  numerical damping bound `m - (16/1000)(m - 1) ≥ 1`;
* Coordinate-averaged scores `R_k(x, y) = (1/d) ∑_i r_k(x_i, y_i)`: symmetry, `[-1, 1]` bound,
  and universal nonpositive null mean over all `ReversibleSpectralModel (Config d)`.
-/

namespace NonnormalObservationCost

open scoped Matrix

section TensorEmbeddings

/-- Configuration space `Ω_d = {0, 1, 2, 3}^d`. -/
abbrev Config (d : ℕ) := Fin d → Fin 4

/-- Left endpoint of path edge `e : Fin (d - 1)`. -/
def edgeLeft {d : ℕ} (e : Fin (d - 1)) : Fin d :=
  ⟨e.1, by have := e.2; omega⟩

/-- Right endpoint of path edge `e : Fin (d - 1)`. -/
def edgeRight {d : ℕ} (e : Fin (d - 1)) : Fin d :=
  ⟨e.1 + 1, by have := e.2; omega⟩

lemma edgeLeft_ne_edgeRight {d : ℕ} (e : Fin (d - 1)) : edgeLeft e ≠ edgeRight e := by
  intro h
  have hv := congrArg Fin.val h
  simp only [edgeLeft, edgeRight] at hv
  omega

/-- Single-site tensor embedding `M^{(i)}` acting on coordinate `i` of `Config d`. -/
def embed1 {d : ℕ} (i : Fin d) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Config d) (Config d) ℝ :=
  Matrix.of fun x y => if ∀ r : Fin d, r ≠ i → x r = y r then M (x i) (y i) else 0

/-- Lifting a four-state function `f` to coordinate `i` of `Config d`. -/
def liftCoord {d : ℕ} (i : Fin d) (f : Fin 4 → ℝ) : Config d → ℝ :=
  fun x => f (x i)

/-- Summing a function supported on configurations agreeing with `x` off site `i`. -/
lemma sum_config_fixed_off_site {d : ℕ} (i : Fin d) (x : Config d) (g : Config d → ℝ) :
    (∑ y : Config d, if ∀ r : Fin d, r ≠ i → x r = y r then g y else 0) =
      ∑ a : Fin 4, g (Function.update x i a) := by
  have hR :
      (∑ a : Fin 4, g (Function.update x i a)) =
        ∑ a : Fin 4, ∑ y : Config d, if y = Function.update x i a then g y else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : ∀ r : Fin d, r ≠ i → x r = y r
  · rw [if_pos hxy]
    have hiff : ∀ a : Fin 4, (y = Function.update x i a) ↔ y i = a := by
      intro a
      constructor
      · intro hy; rw [hy, Function.update_self]
      · intro ha
        funext r
        by_cases hri : r = i
        · subst hri; rw [Function.update_self, ha]
        · rw [Function.update_of_ne hri]; exact (hxy r hri).symm
    simp_rw [hiff]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [if_neg hxy]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : y ≠ Function.update x i a := by
      intro hy
      apply hxy
      intro r hri
      rw [hy, Function.update_of_ne hri]
    simp only [hne, ite_false]

lemma embed1_transpose {d : ℕ} (i : Fin d) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (embed1 i M)ᵀ = embed1 i Mᵀ := by
  ext x y
  simp only [Matrix.transpose_apply, embed1, Matrix.of_apply]
  have hiff : (∀ r : Fin d, r ≠ i → y r = x r) ↔ (∀ r : Fin d, r ≠ i → x r = y r) :=
    ⟨fun h r hr => (h r hr).symm, fun h r hr => (h r hr).symm⟩
  by_cases h : ∀ r : Fin d, r ≠ i → x r = y r
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- Explicit matrix product of single-site embeddings at distinct sites `i ≠ j`. -/
lemma embed1_mul_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ) (x y : Config d) :
    (embed1 i M₁ * embed1 j M₂) x y =
      if ∀ r : Fin d, r ≠ i → r ≠ j → x r = y r then M₁ (x i) (y i) * M₂ (x j) (y j) else 0 := by
  rw [Matrix.mul_apply]
  let z₀ : Config d := Function.update x i (y i)
  by_cases hxy : ∀ r : Fin d, r ≠ i → r ≠ j → x r = y r
  · rw [if_pos hxy]
    have honly :
        ∀ z : Config d,
          embed1 i M₁ x z * embed1 j M₂ z y =
            if z = z₀ then M₁ (x i) (y i) * M₂ (x j) (y j) else 0 := by
      intro z
      by_cases hz : z = z₀
      · subst hz
        rw [if_pos rfl]
        have h1 : ∀ r : Fin d, r ≠ i → x r = z₀ r := fun r hr => (Function.update_of_ne hr _ _).symm
        have h2 : ∀ r : Fin d, r ≠ j → z₀ r = y r := by
          intro r hrj
          by_cases hri : r = i
          · subst hri; exact Function.update_self r (y r) x
          · dsimp only [z₀]; rw [Function.update_of_ne hri]; exact hxy r hri hrj
        unfold embed1
        simp only [Matrix.of_apply, if_pos h1, if_pos h2]
        have hzi : z₀ i = y i := Function.update_self i (y i) x
        have hzj : z₀ j = x j := Function.update_of_ne (Ne.symm hij) (y i) x
        rw [hzi, hzj]
      · rw [if_neg hz]
        unfold embed1
        simp only [Matrix.of_apply]
        by_cases h1 : ∀ r : Fin d, r ≠ i → x r = z r
        · by_cases h2 : ∀ r : Fin d, r ≠ j → z r = y r
          · exfalso
            apply hz
            funext r
            by_cases hri : r = i
            · subst hri
              dsimp only [z₀]
              rw [Function.update_self]
              exact h2 r hij
            · dsimp only [z₀]
              rw [Function.update_of_ne hri]
              exact (h1 r hri).symm
          · simp only [h2, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]
    simp_rw [honly]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    unfold embed1
    simp only [Matrix.of_apply]
    by_cases h1 : ∀ r : Fin d, r ≠ i → x r = z r
    · have h2 : ¬(∀ r : Fin d, r ≠ j → z r = y r) := by
        intro h2
        apply hxy
        intro r hri hrj
        exact (h1 r hri).trans (h2 r hrj)
      simp only [h2, ite_false, mul_zero]
    · simp only [h1, ite_false, zero_mul]

lemma embed1_mulVec_apply {d : ℕ} (i : Fin d) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Config d → ℝ) (x : Config d) :
    (embed1 i M).mulVec F x = ∑ a : Fin 4, M (x i) a * F (Function.update x i a) := by
  simp only [Matrix.mulVec, dotProduct, embed1, Matrix.of_apply]
  have hrew :
      ∀ y : Config d,
        (if ∀ r : Fin d, r ≠ i → x r = y r then M (x i) (y i) else 0) * F y =
          if ∀ r : Fin d, r ≠ i → x r = y r then M (x i) (y i) * F y else 0 := by
    intro y
    by_cases h : ∀ r : Fin d, r ≠ i → x r = y r <;> simp [h]
  simp_rw [hrew]
  rw [sum_config_fixed_off_site i x (fun y => M (x i) (y i) * F y)]
  refine Finset.sum_congr rfl fun a _ => by rw [Function.update_self]

lemma embed1_row_sum {d : ℕ} (i : Fin d) (M : Matrix (Fin 4) (Fin 4) ℝ) (x : Config d) :
    ∑ y : Config d, embed1 i M x y = ∑ a : Fin 4, M (x i) a := by
  have h := embed1_mulVec_apply i M (fun _ => 1) x
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  exact h

lemma embed1_mulVec_liftCoord_same {d : ℕ} (i : Fin d) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (f : Fin 4 → ℝ) :
    (embed1 i M).mulVec (liftCoord i f) = liftCoord i (M.mulVec f) := by
  funext x
  rw [embed1_mulVec_apply]
  simp only [liftCoord, Matrix.mulVec, dotProduct, Function.update_self]

lemma embed1_mulVec_liftCoord_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hrow : ∀ a, ∑ b : Fin 4, M a b = 0)
    (f : Fin 4 → ℝ) :
    (embed1 i M).mulVec (liftCoord j f) = 0 := by
  funext x
  rw [embed1_mulVec_apply]
  simp only [liftCoord, Pi.zero_apply]
  have hconst : ∀ a : Fin 4, f (Function.update x i a j) = f (x j) := fun a => by
    rw [Function.update_of_ne (Ne.symm hij)]
  simp_rw [hconst, ← Finset.sum_mul, hrow (x i), zero_mul]

end TensorEmbeddings

section PathGenerator

lemma sum_matrix_mulVec {ι α β : Type*} [Fintype α] [Fintype β]
    (s : Finset ι) (M : ι → Matrix α β ℝ) (v : β → ℝ) :
    (∑ k ∈ s, M k).mulVec v = ∑ k ∈ s, (M k).mulVec v := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

lemma transpose_sum_matrix {ι α β : Type*}
    (s : Finset ι) (M : ι → Matrix α β ℝ) :
    (∑ k ∈ s, M k)ᵀ = ∑ k ∈ s, (M k)ᵀ := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.sum_apply]

/-- General interacting path generator on `Ω_d = {0,1,2,3}^d`:
`∑_i L_i^{(i)} + ∑_e η_e L_{e_L}^{(e_L)} L_{e_R}^{(e_R)}`. -/
def pathGenerator {d : ℕ} (L : Fin d → Matrix (Fin 4) (Fin 4) ℝ) (η : Fin (d - 1) → ℝ) :
    Matrix (Config d) (Config d) ℝ :=
  (∑ i : Fin d, embed1 i (L i)) +
    ∑ e : Fin (d - 1), η e • (embed1 (edgeLeft e) (L (edgeLeft e)) *
      embed1 (edgeRight e) (L (edgeRight e)))

/-- Exact single-site jump rate formula (paper line 725):
when `x` and `y` differ only at site `i`,
`pathGenerator L η x y = L_i(x_i, y_i) * (1 + left_edge_term + right_edge_term)`. -/
theorem pathGenerator_single_jump_rate {d : ℕ}
    (L : Fin d → Matrix (Fin 4) (Fin 4) ℝ) (η : Fin (d - 1) → ℝ)
    {i : Fin d} {x y : Config d}
    (hdiff : x i ≠ y i) (hsame : ∀ r : Fin d, r ≠ i → x r = y r) :
    pathGenerator L η x y =
      L i (x i) (y i) *
        (1 +
          (if hi0 : 0 < i.1 then
            η ⟨i.1 - 1, by have := i.2; omega⟩ *
              L ⟨i.1 - 1, by have := i.2; omega⟩ (x ⟨i.1 - 1, by have := i.2; omega⟩)
                (x ⟨i.1 - 1, by have := i.2; omega⟩)
          else 0) +
          (if hi1 : i.1 + 1 < d then
            η ⟨i.1, by omega⟩ *
              L ⟨i.1 + 1, hi1⟩ (x ⟨i.1 + 1, hi1⟩) (x ⟨i.1 + 1, hi1⟩)
          else 0)) := by
  unfold pathGenerator
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  -- Single-site sum collapses to term k = i
  have hS1 : (∑ k : Fin d, embed1 k (L k) x y) = L i (x i) (y i) := by
    have hpt : ∀ k : Fin d, embed1 k (L k) x y = if k = i then L i (x i) (y i) else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki
        unfold embed1; simp only [Matrix.of_apply, if_pos hsame, ite_true]
      · unfold embed1
        simp only [Matrix.of_apply, hki, ite_false]
        rw [if_neg]
        intro hall
        exact hdiff (hall i (Ne.symm hki))
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- Two-site sum only receives contributions from edges incident to i
  have hS2 :
      (∑ e : Fin (d - 1),
        η e * (embed1 (edgeLeft e) (L (edgeLeft e)) *
          embed1 (edgeRight e) (L (edgeRight e))) x y) =
      L i (x i) (y i) *
        ((if hi0 : 0 < i.1 then
            η ⟨i.1 - 1, by have := i.2; omega⟩ *
              L ⟨i.1 - 1, by have := i.2; omega⟩ (x ⟨i.1 - 1, by have := i.2; omega⟩)
                (x ⟨i.1 - 1, by have := i.2; omega⟩)
          else 0) +
          (if hi1 : i.1 + 1 < d then
            η ⟨i.1, by omega⟩ *
              L ⟨i.1 + 1, hi1⟩ (x ⟨i.1 + 1, hi1⟩) (x ⟨i.1 + 1, hi1⟩)
          else 0)) := by
    have hpt :
        ∀ e : Fin (d - 1),
          η e * (embed1 (edgeLeft e) (L (edgeLeft e)) *
            embed1 (edgeRight e) (L (edgeRight e))) x y =
          (if e.1 + 1 = i.1 then
            η e * L (edgeLeft e) (x (edgeLeft e)) (x (edgeLeft e)) * L i (x i) (y i)
          else 0) +
          (if e.1 = i.1 then
            η e * L i (x i) (y i) * L (edgeRight e) (x (edgeRight e)) (x (edgeRight e))
          else 0) := by
      intro e
      rw [embed1_mul_of_ne (edgeLeft_ne_edgeRight e)]
      by_cases hR : e.1 + 1 = i.1
      · have hL : e.1 ≠ i.1 := by omega
        have heR : edgeRight e = i := Fin.ext hR
        have heL_ne : edgeLeft e ≠ i := by
          intro h; have := congrArg Fin.val h; simp [edgeLeft] at this; omega
        have hall : ∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r := by
          intro r _ hrR; exact hsame r (by rwa [← heR])
        rw [if_pos hall, if_pos hR, if_neg hL, add_zero, heR, hsame (edgeLeft e) heL_ne]
        ring
      · by_cases hL : e.1 = i.1
        · have heL : edgeLeft e = i := Fin.ext hL
          have heR_ne : edgeRight e ≠ i := by
            intro h; have := congrArg Fin.val h; simp [edgeRight] at this; omega
          have hall : ∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r := by
            intro r hrL _; exact hsame r (by rwa [← heL])
          rw [if_pos hall, if_neg hR, if_pos hL, zero_add, heL, hsame (edgeRight e) heR_ne]
          ring
        · have hall_neg : ¬(∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r) := by
            intro hall
            have hiL : i ≠ edgeLeft e := by
              intro h; have := congrArg Fin.val h; simp [edgeLeft] at this; omega
            have hiR : i ≠ edgeRight e := by
              intro h; have := congrArg Fin.val h; simp [edgeRight] at this; omega
            exact hdiff (hall i hiL hiR)
          rw [if_neg hall_neg, if_neg hR, if_neg hL]
          ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hLeft :
        (∑ e : Fin (d - 1),
          if e.1 + 1 = i.1 then
            η e * L (edgeLeft e) (x (edgeLeft e)) (x (edgeLeft e)) * L i (x i) (y i)
          else 0) =
        L i (x i) (y i) *
          (if hi0 : 0 < i.1 then
            η ⟨i.1 - 1, by have := i.2; omega⟩ *
              L ⟨i.1 - 1, by have := i.2; omega⟩ (x ⟨i.1 - 1, by have := i.2; omega⟩)
                (x ⟨i.1 - 1, by have := i.2; omega⟩)
          else 0) := by
      by_cases hi0 : 0 < i.1
      · rw [dif_pos hi0]
        let e0 : Fin (d - 1) := ⟨i.1 - 1, by have := i.2; omega⟩
        have hiff : ∀ e : Fin (d - 1), (e.1 + 1 = i.1) ↔ e = e0 := by
          intro e
          constructor
          · intro h; exact Fin.ext (by dsimp [e0]; omega)
          · intro h; have := congrArg Fin.val h; dsimp [e0] at this; omega
        simp_rw [hiff]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have heL : edgeLeft e0 = ⟨i.1 - 1, by have := i.2; omega⟩ := Fin.ext rfl
        rw [heL]
        dsimp only [e0]
        ring
      · rw [dif_neg hi0, mul_zero]
        refine Finset.sum_eq_zero fun e _ => ?_
        have hne : e.1 + 1 ≠ i.1 := by omega
        simp only [hne, ite_false]
    have hRight :
        (∑ e : Fin (d - 1),
          if e.1 = i.1 then
            η e * L i (x i) (y i) * L (edgeRight e) (x (edgeRight e)) (x (edgeRight e))
          else 0) =
        L i (x i) (y i) *
          (if hi1 : i.1 + 1 < d then
            η ⟨i.1, by omega⟩ *
              L ⟨i.1 + 1, hi1⟩ (x ⟨i.1 + 1, hi1⟩) (x ⟨i.1 + 1, hi1⟩)
          else 0) := by
      by_cases hi1 : i.1 + 1 < d
      · rw [dif_pos hi1]
        let e1 : Fin (d - 1) := ⟨i.1, by omega⟩
        have hiff : ∀ e : Fin (d - 1), (e.1 = i.1) ↔ e = e1 := by
          intro e
          constructor
          · intro h; exact Fin.ext h
          · intro h; exact congrArg Fin.val h
        simp_rw [hiff]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have heR : edgeRight e1 = ⟨i.1 + 1, hi1⟩ := Fin.ext rfl
        rw [heR]
        dsimp only [e1]
        ring
      · rw [dif_neg hi1, mul_zero]
        refine Finset.sum_eq_zero fun e _ => ?_
        have hne : e.1 ≠ i.1 := by have := e.2; omega
        simp only [hne, ite_false]
    rw [hLeft, hRight]
    ring
  rw [hS1, hS2]
  ring

/-- Exact adjacent double-jump rate formula (paper line 728). -/
theorem pathGenerator_double_jump_rate {d : ℕ}
    (L : Fin d → Matrix (Fin 4) (Fin 4) ℝ) (η : Fin (d - 1) → ℝ)
    {e : Fin (d - 1)} {x y : Config d}
    (hL : x (edgeLeft e) ≠ y (edgeLeft e))
    (hR : x (edgeRight e) ≠ y (edgeRight e))
    (hsame : ∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r) :
    pathGenerator L η x y =
      η e * L (edgeLeft e) (x (edgeLeft e)) (y (edgeLeft e)) *
        L (edgeRight e) (x (edgeRight e)) (y (edgeRight e)) := by
  unfold pathGenerator
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hS1 : (∑ i : Fin d, embed1 i (L i) x y) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold embed1
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro hall
    by_cases hiL : i = edgeLeft e
    · exact hR (hall (edgeRight e) (by rw [hiL]; exact (edgeLeft_ne_edgeRight e).symm))
    · exact hL (hall (edgeLeft e) (Ne.symm hiL))
  have hS2 :
      (∑ e' : Fin (d - 1),
        η e' * (embed1 (edgeLeft e') (L (edgeLeft e')) *
          embed1 (edgeRight e') (L (edgeRight e'))) x y) =
      η e * L (edgeLeft e) (x (edgeLeft e)) (y (edgeLeft e)) *
        L (edgeRight e) (x (edgeRight e)) (y (edgeRight e)) := by
    have hpt :
        ∀ e' : Fin (d - 1),
          η e' * (embed1 (edgeLeft e') (L (edgeLeft e')) *
            embed1 (edgeRight e') (L (edgeRight e'))) x y =
          if e' = e then
            η e * L (edgeLeft e) (x (edgeLeft e)) (y (edgeLeft e)) *
              L (edgeRight e) (x (edgeRight e)) (y (edgeRight e))
          else 0 := by
      intro e'
      rw [embed1_mul_of_ne (edgeLeft_ne_edgeRight e')]
      by_cases hee : e' = e
      · subst hee
        rw [if_pos hsame, if_pos rfl]
        ring
      · rw [if_neg hee]
        rw [if_neg]
        · ring
        · intro hall
          have hval : e'.1 ≠ e.1 := fun h => hee (Fin.ext h)
          by_cases hlt : e.1 < e'.1
          · have h1 : edgeLeft e ≠ edgeLeft e' := by
              intro h; have := congrArg Fin.val h; simp [edgeLeft] at this; omega
            have h2 : edgeLeft e ≠ edgeRight e' := by
              intro h; have := congrArg Fin.val h; simp [edgeLeft, edgeRight] at this; omega
            exact hL (hall (edgeLeft e) h1 h2)
          · have h1 : edgeRight e ≠ edgeLeft e' := by
              intro h; have := congrArg Fin.val h; simp [edgeLeft, edgeRight] at this; omega
            have h2 : edgeRight e ≠ edgeRight e' := by
              intro h; have := congrArg Fin.val h; simp [edgeRight] at this; omega
            exact hR (hall (edgeRight e) h1 h2)
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hS1, zero_add, hS2]

/-- All off-diagonal entries outside single-site and adjacent two-site jumps vanish (paper line 728). -/
theorem pathGenerator_far_jump_zero {d : ℕ}
    (L : Fin d → Matrix (Fin 4) (Fin 4) ℝ) (η : Fin (d - 1) → ℝ)
    {x y : Config d}
    (hno1 : ∀ i : Fin d, ¬(∀ r : Fin d, r ≠ i → x r = y r))
    (hno2 : ∀ e : Fin (d - 1), ¬(∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r)) :
    pathGenerator L η x y = 0 := by
  unfold pathGenerator
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : (∑ i : Fin d, embed1 i (L i) x y) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold embed1; simp only [Matrix.of_apply, if_neg (hno1 i)]
  have h2 :
      (∑ e : Fin (d - 1),
        η e * (embed1 (edgeLeft e) (L (edgeLeft e)) *
          embed1 (edgeRight e) (L (edgeRight e))) x y) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [embed1_mul_of_ne (edgeLeft_ne_edgeRight e), if_neg (hno2 e), mul_zero]
  rw [h1, h2, add_zero]

lemma pathGenerator_row_sum_zero {d : ℕ}
    {L : Fin d → Matrix (Fin 4) (Fin 4) ℝ} (η : Fin (d - 1) → ℝ)
    (hrow : ∀ i a, ∑ b : Fin 4, L i a b = 0) (x : Config d) :
    ∑ y : Config d, pathGenerator L η x y = 0 := by
  unfold pathGenerator
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
             Finset.sum_add_distrib]
  have h1 : (∑ y : Config d, ∑ i : Fin d, embed1 i (L i) x y) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [embed1_row_sum, hrow i (x i)]
  have h2 :
      (∑ y : Config d, ∑ e : Fin (d - 1),
        η e * (embed1 (edgeLeft e) (L (edgeLeft e)) *
          embed1 (edgeRight e) (L (edgeRight e))) x y) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.mul_sum]
    have hmul :
        (∑ y : Config d, (embed1 (edgeLeft e) (L (edgeLeft e)) *
            embed1 (edgeRight e) (L (edgeRight e))) x y) =
          (embed1 (edgeLeft e) (L (edgeLeft e))).mulVec
            (fun z => ∑ y : Config d, embed1 (edgeRight e) (L (edgeRight e)) z y) x := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hmul]
    have hzero : (fun z : Config d => ∑ y : Config d, embed1 (edgeRight e) (L (edgeRight e)) z y) = 0 := by
      funext z; rw [embed1_row_sum, hrow (edgeRight e) (z (edgeRight e))]; rfl
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
  rw [h1, h2, add_zero]

lemma pathGenerator_transpose {d : ℕ}
    (L : Fin d → Matrix (Fin 4) (Fin 4) ℝ) (η : Fin (d - 1) → ℝ) :
    (pathGenerator L η)ᵀ = pathGenerator (fun i => (L i)ᵀ) η := by
  unfold pathGenerator
  rw [Matrix.transpose_add, transpose_sum_matrix, transpose_sum_matrix]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => embed1_transpose i (L i)
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.transpose_smul, Matrix.transpose_mul, embed1_transpose, embed1_transpose]
    congr 1
    ext x y
    rw [embed1_mul_of_ne (edgeLeft_ne_edgeRight e).symm,
        embed1_mul_of_ne (edgeLeft_ne_edgeRight e)]
    have hiff : (∀ r : Fin d, r ≠ edgeRight e → r ≠ edgeLeft e → x r = y r) ↔
        (∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r) :=
      ⟨fun h r h1 h2 => h r h2 h1, fun h r h1 h2 => h r h2 h1⟩
    by_cases h : ∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r
    · rw [if_pos (hiff.mpr h), if_pos h]; ring
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- Coordinate-only invariant subspaces (paper lines 736--739):
`pathGenerator L η` restricts exactly to `L i` on functions depending only on coordinate `i`. -/
theorem pathGenerator_coordLift {d : ℕ}
    {L : Fin d → Matrix (Fin 4) (Fin 4) ℝ} (η : Fin (d - 1) → ℝ)
    (hrow : ∀ i a, ∑ b : Fin 4, L i a b = 0)
    (i : Fin d) (f : Fin 4 → ℝ) :
    (pathGenerator L η).mulVec (liftCoord i f) = liftCoord i ((L i).mulVec f) := by
  unfold pathGenerator
  rw [Matrix.add_mulVec, sum_matrix_mulVec, sum_matrix_mulVec]
  have h1 : (∑ k : Fin d, (embed1 k (L k)).mulVec (liftCoord i f)) =
      liftCoord i ((L i).mulVec f) := by
    have hpt : ∀ k : Fin d, (embed1 k (L k)).mulVec (liftCoord i f) =
        if k = i then liftCoord i ((L i).mulVec f) else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; rw [if_pos rfl, embed1_mulVec_liftCoord_same]
      · rw [if_neg hki, embed1_mulVec_liftCoord_ne hki (hrow k)]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 :
      (∑ e : Fin (d - 1),
        (η e • (embed1 (edgeLeft e) (L (edgeLeft e)) *
          embed1 (edgeRight e) (L (edgeRight e)))).mulVec (liftCoord i f)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Matrix.smul_mulVec]
    by_cases hR : edgeRight e = i
    · have hL : edgeLeft e ≠ i := by rw [← hR]; exact edgeLeft_ne_edgeRight e
      rw [← Matrix.mulVec_mulVec, hR, embed1_mulVec_liftCoord_same,
          embed1_mulVec_liftCoord_ne hL (hrow (edgeLeft e)), smul_zero]
    · rw [← Matrix.mulVec_mulVec,
          embed1_mulVec_liftCoord_ne hR (hrow (edgeRight e)), Matrix.mulVec_zero, smul_zero]
  rw [h1, h2, add_zero]

/-- Product slow mode `u_I(x) = ∏_{i ∈ I} u(x_i)` on `Config d` (paper line 750). -/
def tensorMode {d : ℕ} (I : Finset (Fin d)) (x : Config d) : ℝ :=
  ∏ i ∈ I, u4 (x i)

/-- Exact decay rate `r(I) = |I| - ∑_{{e_L, e_R} ⊆ I} η_e` of `tensorMode I` (paper line 752). -/
def modeRate {d : ℕ} (η : Fin (d - 1) → ℝ) (I : Finset (Fin d)) : ℝ :=
  (I.card : ℝ) - ∑ e : Fin (d - 1), if edgeLeft e ∈ I ∧ edgeRight e ∈ I then η e else 0

lemma embed1_mulVec_tensorMode {d : ℕ} (i : Fin d) {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ a, ∑ b : Fin 4, M a b = 0)
    (hMu : M.mulVec u4 = fun a => -u4 a)
    (I : Finset (Fin d)) :
    (embed1 i M).mulVec (tensorMode I) =
      if i ∈ I then (fun x => -tensorMode I x) else 0 := by
  by_cases hi : i ∈ I
  · rw [if_pos hi]
    funext x
    rw [embed1_mulVec_apply]
    have hprod : ∀ a : Fin 4,
        tensorMode I (Function.update x i a) = u4 a * ∏ r ∈ I.erase i, u4 (x r) := by
      intro a
      unfold tensorMode
      rw [← Finset.mul_prod_erase I (fun r => u4 (Function.update x i a r)) hi,
          Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    simp_rw [hprod]
    calc
      ∑ a : Fin 4, M (x i) a * (u4 a * ∏ r ∈ I.erase i, u4 (x r))
          = (∑ a : Fin 4, M (x i) a * u4 a) * ∏ r ∈ I.erase i, u4 (x r) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
      _ = (M.mulVec u4 (x i)) * ∏ r ∈ I.erase i, u4 (x r) := rfl
      _ = (-u4 (x i)) * ∏ r ∈ I.erase i, u4 (x r) := by rw [hMu]
      _ = -(u4 (x i) * ∏ r ∈ I.erase i, u4 (x r)) := by ring
      _ = -tensorMode I x := by
            unfold tensorMode
            rw [Finset.mul_prod_erase I (fun r => u4 (x r)) hi]
  · rw [if_neg hi]
    funext x
    rw [embed1_mulVec_apply]
    simp only [Pi.zero_apply]
    have hconst : ∀ a : Fin 4, tensorMode I (Function.update x i a) = tensorMode I x := by
      intro a
      unfold tensorMode
      refine Finset.prod_congr rfl fun r hr => ?_
      have hri : r ≠ i := fun heq => hi (heq ▸ hr)
      rw [Function.update_of_ne hri]
    simp_rw [hconst, ← Finset.sum_mul, hrow (x i), zero_mul]

/-- **All `2^d` shared tensor eigenmodes (paper lines 748--753).**
For any local generators `L_i` with zero row sums and `L_i u = -u`, every subset
`I : Finset (Fin d)` gives an exact eigenfunction `u_I` of `pathGenerator L η` with
eigenvalue `-modeRate η I`. -/
theorem pathGenerator_mulVec_tensorMode {d : ℕ}
    {L : Fin d → Matrix (Fin 4) (Fin 4) ℝ} (η : Fin (d - 1) → ℝ)
    (hrow : ∀ i a, ∑ b : Fin 4, L i a b = 0)
    (hLu : ∀ i, (L i).mulVec u4 = fun a => -u4 a)
    (I : Finset (Fin d)) :
    (pathGenerator L η).mulVec (tensorMode I) =
      fun x => -(modeRate η I) * tensorMode I x := by
  unfold pathGenerator
  rw [Matrix.add_mulVec, sum_matrix_mulVec, sum_matrix_mulVec]
  funext x
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ i : Fin d, (embed1 i (L i)).mulVec (tensorMode I) x) =
      -(I.card : ℝ) * tensorMode I x := by
    have hpt : ∀ i : Fin d, (embed1 i (L i)).mulVec (tensorMode I) x =
        if i ∈ I then -tensorMode I x else 0 := by
      intro i
      rw [embed1_mulVec_tensorMode i (hrow i) (hLu i) I]
      by_cases hi : i ∈ I <;> simp [hi]
    simp_rw [hpt]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 :
      (∑ e : Fin (d - 1),
        η e * (embed1 (edgeLeft e) (L (edgeLeft e)) *
          embed1 (edgeRight e) (L (edgeRight e))).mulVec (tensorMode I) x) =
      (∑ e : Fin (d - 1), if edgeLeft e ∈ I ∧ edgeRight e ∈ I then η e else 0) *
        tensorMode I x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Matrix.mulVec_mulVec,
        embed1_mulVec_tensorMode (edgeRight e) (hrow (edgeRight e)) (hLu (edgeRight e)) I]
    by_cases hR : edgeRight e ∈ I
    · rw [if_pos hR]
      have hneg : (fun y => -tensorMode I y) = (-1 : ℝ) • tensorMode I := by
        funext y; simp
      rw [hneg, Matrix.mulVec_smul,
          embed1_mulVec_tensorMode (edgeLeft e) (hrow (edgeLeft e)) (hLu (edgeLeft e)) I]
      by_cases hL : edgeLeft e ∈ I
      · simp only [hL, hR, and_self, ite_true, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [hL, hR, false_and, ite_false, smul_zero, Pi.zero_apply, mul_zero, zero_mul]
    · simp only [hR, and_false, ite_false, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, zero_mul]
  rw [h1, h2]
  unfold modeRate
  ring

end PathGenerator

section PathFamilyTheorems

/-- Uniform stationary distribution `μ_d(x) = 4^{-d}` on `Config d`. -/
noncomputable def uniformConfig (d : ℕ) (_ : Config d) : ℝ :=
  ((4 : ℝ)⁻¹) ^ d

lemma uniformConfig_isProbVec (d : ℕ) : IsProbVec (uniformConfig d) := by
  constructor
  · intro _; unfold uniformConfig; positivity
  · unfold uniformConfig
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow]

/-- Parameters for the `(5d - 1)`-parameter interacting path family `ℱ_d` (Section 8). -/
structure PathFamilyParams (d : ℕ) where
  hd : 2 ≤ d
  h : Fin d → ℝ
  k : Fin d → ℝ
  l : Fin d → ℝ
  m : Fin d → ℝ
  η : Fin (d - 1) → ℝ
  hbox : ∀ i : Fin d, InBox (h i) (k i) (l i) (m i)
  hη_lo : ∀ e : Fin (d - 1), 1 / 2000 ≤ η e
  hη_hi : ∀ e : Fin (d - 1), η e ≤ 1 / 1000

/-- Local box generator `Q_i` at site `i`. -/
noncomputable def PathFamilyParams.localQ {d : ℕ} (P : PathFamilyParams d) (i : Fin d) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Qbox (P.h i) (P.k i) (P.l i) (P.m i)

/-- Target interacting path generator `Q̂` on `Ω_d` (Section 8). -/
noncomputable def hatQ {d : ℕ} (P : PathFamilyParams d) : Matrix (Config d) (Config d) ℝ :=
  pathGenerator P.localQ P.η

/-- Reversible comparator path generator `B̂` on `Ω_d` (Section 8). -/
noncomputable def hatB {d : ℕ} (P : PathFamilyParams d) : Matrix (Config d) (Config d) ℝ :=
  pathGenerator (fun _ => B4) P.η

lemma B4_diag_neg_le (a : Fin 4) : -B4 a a ≤ 104 / 21 := by
  fin_cases a <;> simp [B4, B4Raw] <;> norm_num

/-- Single-jump bracket exceeds `99/100` for every site of `Q̂` (paper line 729). -/
theorem hatQ_single_bracket_gt {d : ℕ} (P : PathFamilyParams d) (i : Fin d) (x : Config d) :
    (99 / 100 : ℝ) <
      1 +
        (if hi0 : 0 < i.1 then
          P.η ⟨i.1 - 1, by have := i.2; omega⟩ *
            P.localQ ⟨i.1 - 1, by have := i.2; omega⟩ (x ⟨i.1 - 1, by have := i.2; omega⟩)
              (x ⟨i.1 - 1, by have := i.2; omega⟩)
        else 0) +
        (if hi1 : i.1 + 1 < d then
          P.η ⟨i.1, by omega⟩ *
            P.localQ ⟨i.1 + 1, hi1⟩ (x ⟨i.1 + 1, hi1⟩) (x ⟨i.1 + 1, hi1⟩)
        else 0) := by
  have hL :
      -(4 / 1000 : ℝ) <
        if hi0 : 0 < i.1 then
          P.η ⟨i.1 - 1, by have := i.2; omega⟩ *
            P.localQ ⟨i.1 - 1, by have := i.2; omega⟩ (x ⟨i.1 - 1, by have := i.2; omega⟩)
              (x ⟨i.1 - 1, by have := i.2; omega⟩)
        else 0 := by
    by_cases hi0 : 0 < i.1
    · rw [dif_pos hi0]
      have hdiag := Qbox_diag_neg_lt_four (P.hbox ⟨i.1 - 1, by have := i.2; omega⟩)
          (x ⟨i.1 - 1, by have := i.2; omega⟩)
      have hη_pos : 0 < P.η ⟨i.1 - 1, by have := i.2; omega⟩ :=
        lt_of_lt_of_le (by norm_num) (P.hη_lo _)
      have hη_hi := P.hη_hi ⟨i.1 - 1, by have := i.2; omega⟩
      unfold PathFamilyParams.localQ
      nlinarith
    · rw [dif_neg hi0]; norm_num
  have hR :
      -(4 / 1000 : ℝ) <
        if hi1 : i.1 + 1 < d then
          P.η ⟨i.1, by omega⟩ *
            P.localQ ⟨i.1 + 1, hi1⟩ (x ⟨i.1 + 1, hi1⟩) (x ⟨i.1 + 1, hi1⟩)
        else 0 := by
    by_cases hi1 : i.1 + 1 < d
    · rw [dif_pos hi1]
      have hdiag := Qbox_diag_neg_lt_four (P.hbox ⟨i.1 + 1, hi1⟩) (x ⟨i.1 + 1, hi1⟩)
      have hη_pos : 0 < P.η ⟨i.1, by omega⟩ :=
        lt_of_lt_of_le (by norm_num) (P.hη_lo _)
      have hη_hi := P.hη_hi ⟨i.1, by omega⟩
      unfold PathFamilyParams.localQ
      nlinarith
    · rw [dif_neg hi1]; norm_num
  linarith

/-- Single-jump bracket exceeds `99/100` for every site of `B̂` (paper line 730). -/
theorem hatB_single_bracket_gt {d : ℕ} (P : PathFamilyParams d) (i : Fin d) (x : Config d) :
    (99 / 100 : ℝ) <
      1 +
        (if hi0 : 0 < i.1 then
          P.η ⟨i.1 - 1, by have := i.2; omega⟩ *
            B4 (x ⟨i.1 - 1, by have := i.2; omega⟩) (x ⟨i.1 - 1, by have := i.2; omega⟩)
        else 0) +
        (if hi1 : i.1 + 1 < d then
          P.η ⟨i.1, by omega⟩ * B4 (x ⟨i.1 + 1, hi1⟩) (x ⟨i.1 + 1, hi1⟩)
        else 0) := by
  have hL :
      -(104 / 21000 : ℝ) ≤
        if hi0 : 0 < i.1 then
          P.η ⟨i.1 - 1, by have := i.2; omega⟩ *
            B4 (x ⟨i.1 - 1, by have := i.2; omega⟩) (x ⟨i.1 - 1, by have := i.2; omega⟩)
        else 0 := by
    by_cases hi0 : 0 < i.1
    · rw [dif_pos hi0]
      have hdiag := B4_diag_neg_le (x ⟨i.1 - 1, by have := i.2; omega⟩)
      have hη_pos : 0 < P.η ⟨i.1 - 1, by have := i.2; omega⟩ :=
        lt_of_lt_of_le (by norm_num) (P.hη_lo _)
      have hη_hi := P.hη_hi ⟨i.1 - 1, by have := i.2; omega⟩
      nlinarith
    · rw [dif_neg hi0]; norm_num
  have hR :
      -(104 / 21000 : ℝ) ≤
        if hi1 : i.1 + 1 < d then
          P.η ⟨i.1, by omega⟩ * B4 (x ⟨i.1 + 1, hi1⟩) (x ⟨i.1 + 1, hi1⟩)
        else 0 := by
    by_cases hi1 : i.1 + 1 < d
    · rw [dif_pos hi1]
      have hdiag := B4_diag_neg_le (x ⟨i.1 + 1, hi1⟩)
      have hη_pos : 0 < P.η ⟨i.1, by omega⟩ :=
        lt_of_lt_of_le (by norm_num) (P.hη_lo _)
      have hη_hi := P.hη_hi ⟨i.1, by omega⟩
      nlinarith
    · rw [dif_neg hi1]; norm_num
  linarith

/-- For all `d ≥ 2`, `Q̂` is a genuine row generator with uniform stationary law `4^{-d}`. -/
theorem hatQ_isRowGenerator_and_stationary {d : ℕ} (P : PathFamilyParams d) :
    IsRowGenerator (hatQ P) ∧ IsStationary (uniformConfig d) (hatQ P) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases h1 : ∃ i : Fin d, ∀ r : Fin d, r ≠ i → x r = y r
    · obtain ⟨i, hsame⟩ := h1
      have hdiff : x i ≠ y i := by
        intro heq; apply hxy; funext r
        by_cases hri : r = i
        · subst hri; exact heq
        · exact hsame r hri
      rw [hatQ, pathGenerator_single_jump_rate P.localQ P.η hdiff hsame]
      have hq : 0 ≤ P.localQ i (x i) (y i) :=
        le_trans (le_of_lt entryBound_pos) (Qbox_offdiag_ge (P.hbox i) (x i) (y i) hdiff)
      exact mul_nonneg hq (le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 99 / 100) (hatQ_single_bracket_gt P i x)))
    · by_cases h2 : ∃ e : Fin (d - 1), ∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r
      · obtain ⟨e, hsame⟩ := h2
        have hL : x (edgeLeft e) ≠ y (edgeLeft e) := by
          intro heq
          apply h1
          refine ⟨edgeRight e, fun r hrR => ?_⟩
          by_cases hrL : r = edgeLeft e
          · subst hrL; exact heq
          · exact hsame r hrL hrR
        have hR : x (edgeRight e) ≠ y (edgeRight e) := by
          intro heq
          apply h1
          refine ⟨edgeLeft e, fun r hrL => ?_⟩
          by_cases hrR : r = edgeRight e
          · subst hrR; exact heq
          · exact hsame r hrL hrR
        rw [hatQ, pathGenerator_double_jump_rate P.localQ P.η hL hR hsame]
        have hη : 0 ≤ P.η e := le_trans (by norm_num) (P.hη_lo e)
        have hqL : 0 ≤ P.localQ (edgeLeft e) (x (edgeLeft e)) (y (edgeLeft e)) :=
          le_trans (le_of_lt entryBound_pos) (Qbox_offdiag_ge (P.hbox _) _ _ hL)
        have hqR : 0 ≤ P.localQ (edgeRight e) (x (edgeRight e)) (y (edgeRight e)) :=
          le_trans (le_of_lt entryBound_pos) (Qbox_offdiag_ge (P.hbox _) _ _ hR)
        exact mul_nonneg (mul_nonneg hη hqL) hqR
      · have hno1 : ∀ i : Fin d, ¬(∀ r : Fin d, r ≠ i → x r = y r) := fun i hall => h1 ⟨i, hall⟩
        have hno2 : ∀ e : Fin (d - 1), ¬(∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r) :=
          fun e hall => h2 ⟨e, hall⟩
        rw [hatQ, pathGenerator_far_jump_zero P.localQ P.η hno1 hno2]
  · intro x
    exact pathGenerator_row_sum_zero P.η (fun i a => Qbox_row_sum_zero _ _ _ _ a) x
  · intro y
    unfold uniformConfig
    rw [← Finset.mul_sum]
    have hcol : (∑ x : Config d, hatQ P x y) = 0 := by
      have ht : (∑ x : Config d, (hatQ P)ᵀ y x) = 0 := by
        unfold hatQ
        rw [pathGenerator_transpose]
        exact pathGenerator_row_sum_zero P.η (fun i a => Qbox_col_sum_zero _ _ _ _ a) y
      simpa only [Matrix.transpose_apply] using ht
    rw [hcol, mul_zero]

/-- For all `d ≥ 2`, `B̂` is a reversible generator with uniform stationary law `4^{-d}`. -/
theorem hatB_isReversible {d : ℕ} (P : PathFamilyParams d) :
    IsReversibleGenerator (uniformConfig d) (hatB P) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases h1 : ∃ i : Fin d, ∀ r : Fin d, r ≠ i → x r = y r
    · obtain ⟨i, hsame⟩ := h1
      have hdiff : x i ≠ y i := by
        intro heq; apply hxy; funext r
        by_cases hri : r = i
        · subst hri; exact heq
        · exact hsame r hri
      rw [hatB, pathGenerator_single_jump_rate (fun _ => B4) P.η hdiff hsame]
      have hb : 0 ≤ B4 (x i) (y i) := B4_isReversible.1.1 (x i) (y i) hdiff
      exact mul_nonneg hb (le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 99 / 100) (hatB_single_bracket_gt P i x)))
    · by_cases h2 : ∃ e : Fin (d - 1), ∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r
      · obtain ⟨e, hsame⟩ := h2
        have hL : x (edgeLeft e) ≠ y (edgeLeft e) := by
          intro heq
          apply h1
          refine ⟨edgeRight e, fun r hrR => ?_⟩
          by_cases hrL : r = edgeLeft e
          · subst hrL; exact heq
          · exact hsame r hrL hrR
        have hR : x (edgeRight e) ≠ y (edgeRight e) := by
          intro heq
          apply h1
          refine ⟨edgeLeft e, fun r hrL => ?_⟩
          by_cases hrR : r = edgeRight e
          · subst hrR; exact heq
          · exact hsame r hrL hrR
        rw [hatB, pathGenerator_double_jump_rate (fun _ => B4) P.η hL hR hsame]
        have hη : 0 ≤ P.η e := le_trans (by norm_num) (P.hη_lo e)
        have hbL : 0 ≤ B4 (x (edgeLeft e)) (y (edgeLeft e)) := B4_isReversible.1.1 _ _ hL
        have hbR : 0 ≤ B4 (x (edgeRight e)) (y (edgeRight e)) := B4_isReversible.1.1 _ _ hR
        exact mul_nonneg (mul_nonneg hη hbL) hbR
      · have hno1 : ∀ i : Fin d, ¬(∀ r : Fin d, r ≠ i → x r = y r) := fun i hall => h1 ⟨i, hall⟩
        have hno2 : ∀ e : Fin (d - 1), ¬(∀ r : Fin d, r ≠ edgeLeft e → r ≠ edgeRight e → x r = y r) :=
          fun e hall => h2 ⟨e, hall⟩
        rw [hatB, pathGenerator_far_jump_zero (fun _ => B4) P.η hno1 hno2]
  · intro x
    exact pathGenerator_row_sum_zero P.η (fun _ a => B4_isReversible.1.2 a) x
  · intro x y
    unfold uniformConfig
    congr 1
    have hsymm : (hatB P)ᵀ = hatB P := by
      unfold hatB
      rw [pathGenerator_transpose]
      simp only [B4_symm]
    have h := congrArg (fun M : Matrix (Config d) (Config d) ℝ => M y x) hsymm
    simpa only [Matrix.transpose_apply] using h

/-- Global nonnormality of `Q̂` for **all** `d ≥ 2` and all parameters in `ℱ_d` (Theorem 8.1). -/
theorem hatQ_not_normal {d : ℕ} (P : PathFamilyParams d) :
    hatQ P * (hatQ P)ᵀ ≠ (hatQ P)ᵀ * hatQ P := by
  intro hnorm
  let i0 : Fin d := ⟨0, by have := P.hd; omega⟩
  have hQ0_nn : P.localQ i0 * (P.localQ i0)ᵀ ≠ (P.localQ i0)ᵀ * P.localQ i0 :=
    Qbox_not_normal (P.hbox i0)
  have hex : ∃ a b : Fin 4, (P.localQ i0 * (P.localQ i0)ᵀ) a b ≠ ((P.localQ i0)ᵀ * P.localQ i0) a b := by
    by_contra hall
    apply hQ0_nn
    ext a b
    by_contra hab
    exact hall ⟨a, b, hab⟩
  obtain ⟨a, b, hab⟩ := hex
  let eb : Fin 4 → ℝ := fun j => if j = b then 1 else 0
  have hrowQ : ∀ i c, ∑ c' : Fin 4, P.localQ i c c' = 0 :=
    fun i c => Qbox_row_sum_zero (P.h i) (P.k i) (P.l i) (P.m i) c
  have hcolQ : ∀ i c, ∑ c' : Fin 4, (P.localQ i)ᵀ c c' = 0 :=
    fun i c => by
      simpa only [Matrix.transpose_apply, PathFamilyParams.localQ] using
        Qbox_col_sum_zero (P.h i) (P.k i) (P.l i) (P.m i) c
  have hL : (hatQ P * (hatQ P)ᵀ).mulVec (liftCoord i0 eb) =
      liftCoord i0 ((P.localQ i0 * (P.localQ i0)ᵀ).mulVec eb) := by
    rw [← Matrix.mulVec_mulVec, hatQ, pathGenerator_transpose,
        pathGenerator_coordLift P.η hcolQ i0 eb,
        pathGenerator_coordLift P.η hrowQ i0 _,
        Matrix.mulVec_mulVec]
  have hR : ((hatQ P)ᵀ * hatQ P).mulVec (liftCoord i0 eb) =
      liftCoord i0 (((P.localQ i0)ᵀ * P.localQ i0).mulVec eb) := by
    rw [← Matrix.mulVec_mulVec, hatQ, pathGenerator_coordLift P.η hrowQ i0 eb,
        pathGenerator_transpose, pathGenerator_coordLift P.η hcolQ i0 _,
        Matrix.mulVec_mulVec]
  have heq := congrArg (fun M : Matrix (Config d) (Config d) ℝ => M.mulVec (liftCoord i0 eb) (fun _ => a)) hnorm
  rw [hL, hR] at heq
  simp only [liftCoord, Matrix.mulVec, dotProduct, eb, mul_ite, mul_one, mul_zero,
             Finset.sum_ite_eq', Finset.mem_univ, ite_true] at heq
  exact hab heq

/-- Both `Q̂` and `B̂` share all `2^d` tensor eigenmodes `u_I` with identical decay rate `modeRate P.η I`. -/
theorem hatQ_hatB_shared_tensorModes {d : ℕ} (P : PathFamilyParams d) (I : Finset (Fin d)) :
    (hatQ P).mulVec (tensorMode I) = (fun x => -(modeRate P.η I) * tensorMode I x) ∧
    (hatB P).mulVec (tensorMode I) = (fun x => -(modeRate P.η I) * tensorMode I x) := by
  refine ⟨?_, ?_⟩
  · unfold hatQ
    exact pathGenerator_mulVec_tensorMode (L := P.localQ) P.η
      (fun i a => Qbox_row_sum_zero (P.h i) (P.k i) (P.l i) (P.m i) a)
      (fun i => Qbox_mulVec_u4 (P.h i) (P.k i) (P.l i) (P.m i)) I
  · unfold hatB
    exact pathGenerator_mulVec_tensorMode (L := fun _ => B4) P.η
      (fun _ a => B4_isReversible.1.2 a)
      (fun _ => B4_mulVec_u4) I

/-- Any nonempty subset `I` of a `d`-vertex path contains at most `|I| - 1` adjacent edges. -/
lemma path_active_edges_le_card_sub_one {d : ℕ} {I : Finset (Fin d)} (hI : I.Nonempty) :
    (Finset.univ.filter (fun e : Fin (d - 1) => edgeLeft e ∈ I ∧ edgeRight e ∈ I)).card ≤
      I.card - 1 := by
  let E := Finset.univ.filter (fun e : Fin (d - 1) => edgeLeft e ∈ I ∧ edgeRight e ∈ I)
  let m := I.max' hI
  have hm : m ∈ I := Finset.max'_mem I hI
  have hinj : Set.InjOn (edgeLeft (d := d)) (E : Set (Fin (d - 1))) := by
    intro e1 _ e2 _ heq
    exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq)
  have hsub : E.image edgeLeft ⊆ I.erase m := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨e, he, rfl⟩ := hv
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_erase]
    refine ⟨?_, he.1⟩
    intro heq
    have hle : edgeRight e ≤ m := Finset.le_max' I (edgeRight e) he.2
    have hlt : edgeLeft e < edgeRight e := Nat.lt_succ_self e.1
    rw [heq] at hlt
    exact not_lt_of_ge hle hlt
  calc
    E.card = (E.image edgeLeft).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (I.erase m).card := Finset.card_le_card hsub
    _ = I.card - 1 := Finset.card_erase_of_mem hm

/-- Exact separation of tensor mode rates around `γ` (paper lines 754--755):
`|I| = 1 ⇒ r(I) = 1 < γ`; `|I| = 2 ⇒ r(I) ≤ 2 < γ`; `|I| ≥ 3 ⇒ 2998/1000 ≤ r(I)` and `γ < r(I)`. -/
theorem tensorMode_rate_separation {d : ℕ} (P : PathFamilyParams d) (I : Finset (Fin d)) :
    (I.card = 1 → modeRate P.η I = 1 ∧ modeRate P.η I < gamma4) ∧
    (I.card = 2 → modeRate P.η I ≤ 2 ∧ modeRate P.η I < gamma4) ∧
    (3 ≤ I.card → (2998 / 1000 : ℝ) ≤ modeRate P.η I ∧ gamma4 < modeRate P.η I) := by
  have hη_nn : ∀ e : Fin (d - 1), 0 ≤ P.η e := fun e => le_trans (by norm_num) (P.hη_lo e)
  have hγ_lt : gamma4 < 2998 / 1000 := lt_trans gamma4_lt_beta4 (by unfold beta4; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have hI : I.Nonempty := Finset.card_pos.mp (by omega)
    have hE0 := path_active_edges_le_card_sub_one hI
    rw [hc] at hE0
    have hzero : (∑ e : Fin (d - 1), if edgeLeft e ∈ I ∧ edgeRight e ∈ I then P.η e else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : edgeLeft e ∈ I ∧ edgeRight e ∈ I
      · exfalso
        have hmem : e ∈ Finset.univ.filter (fun e : Fin (d - 1) => edgeLeft e ∈ I ∧ edgeRight e ∈ I) := by
          simp [he]
        have hpos : 0 < (Finset.univ.filter (fun e : Fin (d - 1) => edgeLeft e ∈ I ∧ edgeRight e ∈ I)).card :=
          Finset.card_pos.mpr ⟨e, hmem⟩
        omega
      · simp [he]
    have hr : modeRate P.η I = 1 := by unfold modeRate; rw [hc, hzero]; norm_num
    exact ⟨hr, by linarith [two_lt_gamma4]⟩
  · intro hc
    have hsum_nn : 0 ≤ ∑ e : Fin (d - 1), if edgeLeft e ∈ I ∧ edgeRight e ∈ I then P.η e else 0 :=
      Finset.sum_nonneg fun e _ => by
        by_cases he : edgeLeft e ∈ I ∧ edgeRight e ∈ I
        · simp [he, hη_nn e]
        · simp [he]
    have hle : modeRate P.η I ≤ 2 := by unfold modeRate; rw [hc]; norm_num; linarith
    exact ⟨hle, lt_of_le_of_lt hle two_lt_gamma4⟩
  · intro hc
    have hI : I.Nonempty := Finset.card_pos.mp (by omega)
    have hE := path_active_edges_le_card_sub_one hI
    have hsum_le :
        (∑ e : Fin (d - 1), if edgeLeft e ∈ I ∧ edgeRight e ∈ I then P.η e else 0) ≤
          ((I.card - 1 : ℕ) : ℝ) / 1000 := by
      let E := Finset.univ.filter (fun e : Fin (d - 1) => edgeLeft e ∈ I ∧ edgeRight e ∈ I)
      calc
        (∑ e : Fin (d - 1), if edgeLeft e ∈ I ∧ edgeRight e ∈ I then P.η e else 0)
            = ∑ e ∈ E, P.η e := by
                dsimp only [E]
                rw [Finset.sum_filter]
        _ ≤ ∑ _e ∈ E, (1 / 1000 : ℝ) := Finset.sum_le_sum fun e _ => P.hη_hi e
        _ = (E.card : ℝ) / 1000 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((I.card - 1 : ℕ) : ℝ) / 1000 := by
              have hcast : (E.card : ℝ) ≤ ((I.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hE
              linarith
    have hcard_real : (3 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hc
    have hsub_cast : ((I.card - 1 : ℕ) : ℝ) = (I.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub_cast] at hsum_le
    have hge : (2998 / 1000 : ℝ) ≤ modeRate P.η I := by unfold modeRate; linarith
    exact ⟨hge, lt_of_lt_of_le hγ_lt hge⟩

/-- Global fast-mode spectral-rate lower bound (paper lines 770--773) and dimension-independent
numerical damping lower bounds (paper lines 830, 838). -/
theorem section8_damping_bounds :
    (∀ (rFast : ℝ) (m : ℕ), 1 ≤ m →
      rFast + ((m - 1 : ℕ) : ℝ) - (81 / 1000 : ℝ) * ((m - 1 : ℕ) : ℝ) =
        rFast + (919 / 1000 : ℝ) * ((m - 1 : ℕ) : ℝ)) ∧
    1 < betaStar - ((1001 / 1000 : ℝ) * (7 / 10) + (1 / 1000 : ℝ) * (98 / 100)) ∧
    (∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ (m : ℝ) - (16 / 1000 : ℝ) * ((m : ℝ) - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro rFast m _; ring
  · unfold betaStar; norm_num
  · intro m hm
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith

/-- Coordinate-averaged scores `R_k(x, y) = (1 / d) ∑_i r_k(x_i, y_i)` (paper line 817):
universal null mean nonpositivity transfers from 4-label models to full `Config d` models. -/
theorem avgScore_null_mean_nonpos {d : ℕ} (hd : 0 < d)
    {r₁ r₂ : Fin 4 → Fin 4 → ℝ} {t₁ t₂ : ℝ}
    (hnull4 : ∀ N : ReversibleSpectralModel (Fin 4),
      (1 / 2 : ℝ) * (N.lagMean t₁ r₁ + N.lagMean t₂ r₂) ≤ 0)
    (M : ReversibleSpectralModel (Config d)) :
    let R₁ : Config d → Config d → ℝ := fun x y => (1 / (d : ℝ)) * ∑ i : Fin d, r₁ (x i) (y i)
    let R₂ : Config d → Config d → ℝ := fun x y => (1 / (d : ℝ)) * ∑ i : Fin d, r₂ (x i) (y i)
    (1 / 2 : ℝ) * (M.lagMean t₁ R₁ + M.lagMean t₂ R₂) ≤ 0 := by
  intro R₁ R₂
  have hproj : ∀ i : Fin d,
      (1 / 2 : ℝ) *
        ((∑ x : M.State, ∑ y : M.State, M.pairKernel t₁ x y * r₁ (M.ℓ x i) (M.ℓ y i)) +
         (∑ x : M.State, ∑ y : M.State, M.pairKernel t₂ x y * r₂ (M.ℓ x i) (M.ℓ y i))) ≤ 0 := by
    intro i
    let Mi : ReversibleSpectralModel (Fin 4) :=
      { State := M.State
        fintypeState := M.fintypeState
        Mode := M.Mode
        fintypeMode := M.fintypeMode
        μ := M.μ
        ℓ := fun x => M.ℓ x i
        rate := M.rate
        basis := M.basis
        hμ_nonneg := M.hμ_nonneg
        hμ_sum := M.hμ_sum
        hrate_nonneg := M.hrate_nonneg
        hcomplete := M.hcomplete
        hpair_nonneg := M.hpair_nonneg
        hpair_row := M.hpair_row }
    exact hnull4 Mi
  have havg :
      (1 / 2 : ℝ) * (M.lagMean t₁ R₁ + M.lagMean t₂ R₂) =
        (1 / (d : ℝ)) * ∑ i : Fin d,
          (1 / 2 : ℝ) *
            ((∑ x : M.State, ∑ y : M.State, M.pairKernel t₁ x y * r₁ (M.ℓ x i) (M.ℓ y i)) +
             (∑ x : M.State, ∑ y : M.State, M.pairKernel t₂ x y * r₂ (M.ℓ x i) (M.ℓ y i))) := by
    have hlag : ∀ (t : ℝ) (r : Fin 4 → Fin 4 → ℝ),
        M.lagMean t (fun x y => (1 / (d : ℝ)) * ∑ i : Fin d, r (x i) (y i)) =
          (1 / (d : ℝ)) * ∑ i : Fin d,
            ∑ x : M.State, ∑ y : M.State, M.pairKernel t x y * r (M.ℓ x i) (M.ℓ y i) := by
      intro t r
      unfold ReversibleSpectralModel.lagMean
      calc
        ∑ x : M.State, ∑ y : M.State,
            M.pairKernel t x y * ((1 / (d : ℝ)) * ∑ i : Fin d, r (M.ℓ x i) (M.ℓ y i))
            = ∑ x : M.State, ∑ y : M.State, ∑ i : Fin d,
                (1 / (d : ℝ)) * (M.pairKernel t x y * r (M.ℓ x i) (M.ℓ y i)) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ x : M.State, ∑ i : Fin d, ∑ y : M.State,
              (1 / (d : ℝ)) * (M.pairKernel t x y * r (M.ℓ x i) (M.ℓ y i)) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ i : Fin d, ∑ x : M.State, ∑ y : M.State,
              (1 / (d : ℝ)) * (M.pairKernel t x y * r (M.ℓ x i) (M.ℓ y i)) := Finset.sum_comm
        _ = (1 / (d : ℝ)) * ∑ i : Fin d,
              ∑ x : M.State, ∑ y : M.State, M.pairKernel t x y * r (M.ℓ x i) (M.ℓ y i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hlag t₁ r₁, hlag t₂ r₂, ← mul_add, ← Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [havg]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) (le_of_lt hd_pos))
    (Finset.sum_nonpos fun i _ => hproj i)

end PathFamilyTheorems

end NonnormalObservationCost
