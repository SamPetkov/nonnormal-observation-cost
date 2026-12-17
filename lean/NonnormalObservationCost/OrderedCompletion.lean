import NonnormalObservationCost.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The ordered-eigenfunction completion lemma (Lemma 3.1)

This module proves Lemma 3.1 (`lem:completion`) of Samuil Petkov's paper in full generality for
any finite state space `Fin n`, any positive probability vector `π`, any strictly increasing
mean-zero function `u`, and any rate `λ > 0`:

* `prefixSumStrict_neg`: every proper prefix sum `∑_{i < k} π_i u_i` (`0 < k < n`) is negative;
* `conductance_pos`: every nearest-neighbor conductance `c_k` is strictly positive;
* `completionGenerator_isReversible`: the birth--death completion `B` is a `π`-reversible
  generator;
* `completionGenerator_mulVec_u`: `B u = -λ u`;
* `certificateVec_pointwise`: the pointwise weighted Cauchy--Schwarz certificate
  `(v_i - v_j)² ≤ (u_i - u_j)(z_i - z_j)` for all `i, j`;
* `certificateVec_inner_u`: `λ ⟨z, u⟩_π = ⟨v, -B v⟩_π`;
* `ordered_completion_dirichlet_le` (Lemma 3.1): every `π`-reversible generator `R` with
  `R u = -λ u` obeys `⟨v, -R v⟩_π ≤ ⟨v, -B v⟩_π` for every real vector `v`;
* `ordered_completion_rayleigh_le`: Rayleigh-quotient domination corollary;
* Section 9 structural properties: orthogonality `⟨1, u⟩_π = 0`, invariance of
  `X = {1, u}^{⊥_π}`, and the additive symmetrization `R = (1/2)(Q + Q^♯)`.
-/

namespace NonnormalObservationCost

section Helpers

/-- Summing a tridiagonal entry function over `j : Fin n`. -/
lemma sum_fin_tridiag {n : ℕ} (i : Fin n) (a b d : Fin n → ℝ) :
    (∑ j : Fin n,
      if j.1 = i.1 + 1 then a j
      else if i.1 = j.1 + 1 then b j
      else if i = j then d j
      else 0) =
    (if hi : i.1 + 1 < n then a ⟨i.1 + 1, hi⟩ else 0) +
    (if hi0 : 0 < i.1 then b ⟨i.1 - 1, by have := i.2; omega⟩ else 0) +
    d i := by
  have hpoint :
      ∀ j : Fin n,
        (if j.1 = i.1 + 1 then a j
          else if i.1 = j.1 + 1 then b j
          else if i = j then d j
          else 0) =
        (if j.1 = i.1 + 1 then a j else 0) +
        (if i.1 = j.1 + 1 then b j else 0) +
        (if i = j then d j else 0) := by
    intro j
    by_cases h1 : j.1 = i.1 + 1
    · have h2 : ¬(i.1 = j.1 + 1) := by omega
      have h3 : ¬(i = j) := fun heq => by subst heq; omega
      simp only [if_pos h1, if_neg h2, if_neg h3, add_zero]
    · by_cases h2 : i.1 = j.1 + 1
      · have h3 : ¬(i = j) := fun heq => by subst heq; omega
        simp only [if_neg h1, if_pos h2, if_neg h3, zero_add, add_zero]
      · by_cases h3 : i = j
        · simp only [if_neg h1, if_neg h2, if_pos h3, zero_add]
        · simp only [if_neg h1, if_neg h2, if_neg h3, add_zero]
  simp_rw [hpoint, Finset.sum_add_distrib]
  have hS1 :
      (∑ j : Fin n, if j.1 = i.1 + 1 then a j else 0) =
        if hi : i.1 + 1 < n then a ⟨i.1 + 1, hi⟩ else 0 := by
    by_cases hi : i.1 + 1 < n
    · rw [dif_pos hi]
      have hiff : ∀ j : Fin n, (j.1 = i.1 + 1) ↔ j = ⟨i.1 + 1, hi⟩ := by
        intro j
        constructor
        · intro h; exact Fin.ext h
        · intro h; exact congrArg Fin.val h
      simp_rw [hiff]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.1 ≠ i.1 + 1 := by have := j.2; omega
      simp only [hne, ite_false]
  have hS2 :
      (∑ j : Fin n, if i.1 = j.1 + 1 then b j else 0) =
        if hi0 : 0 < i.1 then b ⟨i.1 - 1, by have := i.2; omega⟩ else 0 := by
    by_cases hi0 : 0 < i.1
    · rw [dif_pos hi0]
      have hiff : ∀ j : Fin n, (i.1 = j.1 + 1) ↔ j = ⟨i.1 - 1, by have := i.2; omega⟩ := by
        intro j
        constructor
        · intro h; exact Fin.ext (by dsimp; omega)
        · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      simp_rw [hiff]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [dif_neg hi0]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : ¬(i.1 = j.1 + 1) := by omega
      simp only [hne, ite_false]
  have hS3 : (∑ j : Fin n, if i = j then d j else 0) = d i := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hS1, hS2, hS3]

/-- Elementary two-step rational Cauchy--Schwarz inequality (no square roots required). -/
lemma two_step_cauchy_schwarz {A B x y z₁ z₂ : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hz₁ : 0 ≤ z₁)
    (h1 : x ^ 2 ≤ A * z₁) (h2 : y ^ 2 = B * z₂) :
    (x + y) ^ 2 ≤ (A + B) * (z₁ + z₂) := by
  by_cases hA0 : A = 0
  · subst hA0
    have hx0 : x = 0 := by nlinarith [sq_nonneg x]
    subst hx0
    nlinarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hAB : 0 < A * B := mul_pos hApos hB
    have hmul :
        A * B * ((A + B) * (z₁ + z₂) - (x + y) ^ 2) =
          A * B * (A * z₁ - x ^ 2) + B ^ 2 * (A * z₁ - x ^ 2) +
          A ^ 2 * (B * z₂ - y ^ 2) + A * B * (B * z₂ - y ^ 2) +
          (B * x - A * y) ^ 2 := by ring
    have hrhs : 0 ≤ A * B * ((A + B) * (z₁ + z₂) - (x + y) ^ 2) := by
      rw [hmul, h2]
      have hsq : 0 ≤ (B * x - A * y) ^ 2 := sq_nonneg _
      have ht1 : 0 ≤ A * B * (A * z₁ - x ^ 2) := mul_nonneg (le_of_lt hAB) (by linarith)
      have ht2 : 0 ≤ B ^ 2 * (A * z₁ - x ^ 2) := mul_nonneg (sq_nonneg B) (by linarith)
      linarith
    nlinarith

end Helpers

section CompletionDefs

/-- Strict prefix sum `S_k = ∑_{i < k} π_i u_i` (`S_0 = 0`, `S_n = ∑_i π_i u_i`). -/
def prefixSumStrict {n : ℕ} (π u : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.1 < k then π i * u i else 0

/-- Nearest-neighbor conductance `c_k = -λ (∑_{i ≤ k} π_i u_i) / (u_{k+1} - u_k)` for edge `(k, k+1)`. -/
noncomputable def conductance {n : ℕ} (π u : Fin n → ℝ) (lam : ℝ) (k : ℕ) : ℝ :=
  if hk : k + 1 < n then
    -lam * prefixSumStrict π u (k + 1) /
      (u ⟨k + 1, hk⟩ - u ⟨k, Nat.lt_of_succ_lt hk⟩)
  else 0

/-- Reversible birth--death completion generator `B = B(π, u, λ)` of Lemma 3.1. -/
noncomputable def completionGenerator {n : ℕ} (π u : Fin n → ℝ) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if j.1 = i.1 + 1 then
      conductance π u lam i.1 / π i
    else if i.1 = j.1 + 1 then
      conductance π u lam j.1 / π i
    else if i = j then
      -((if i.1 + 1 < n then conductance π u lam i.1 / π i else 0) +
        (if 0 < i.1 then conductance π u lam (i.1 - 1) / π i else 0))
    else 0

/-- Step increment `(v_{k+1} - v_k)² / (u_{k+1} - u_k)` of the certificate vector `z`. -/
noncomputable def certStep {n : ℕ} (u v : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k + 1 < n then
    (v ⟨k + 1, hk⟩ - v ⟨k, Nat.lt_of_succ_lt hk⟩) ^ 2 /
      (u ⟨k + 1, hk⟩ - u ⟨k, Nat.lt_of_succ_lt hk⟩)
  else 0

/-- Certificate vector `z` with `z_0 = 0` and `z_{k+1} - z_k = (v_{k+1} - v_k)² / (u_{k+1} - u_k)`. -/
noncomputable def certificateVec {n : ℕ} (u v : Fin n → ℝ) (m : Fin n) : ℝ :=
  ∑ k ∈ Finset.range m.1, certStep u v k

lemma prefixSumStrict_zero {n : ℕ} (π u : Fin n → ℝ) :
    prefixSumStrict π u 0 = 0 := by
  unfold prefixSumStrict
  simp

lemma prefixSumStrict_self {n : ℕ} (π u : Fin n → ℝ) :
    prefixSumStrict π u n = ∑ i : Fin n, π i * u i := by
  unfold prefixSumStrict
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.2, ite_true]

lemma prefixSumStrict_succ_sub {n : ℕ} (π u : Fin n → ℝ) (i : Fin n) :
    prefixSumStrict π u (i.1 + 1) - prefixSumStrict π u i.1 = π i * u i := by
  unfold prefixSumStrict
  rw [← Finset.sum_sub_distrib]
  have hpoint :
      ∀ j : Fin n,
        (if j.1 < i.1 + 1 then π j * u j else 0) - (if j.1 < i.1 then π j * u j else 0) =
          if j = i then π j * u j else 0 := by
    intro j
    by_cases hlt : j.1 < i.1
    · have hlt' : j.1 < i.1 + 1 := by omega
      have hne : j ≠ i := fun heq => by subst heq; omega
      simp only [hlt, hlt', hne, ite_true, ite_false, sub_self]
    · by_cases heq : j = i
      · subst heq
        have h1 : j.1 < j.1 + 1 := Nat.lt_succ_self j.1
        simp only [h1, hlt, ite_true, ite_false, sub_zero]
      · have hneval : j.1 ≠ i.1 := fun h => heq (Fin.ext h)
        have hnot : ¬(j.1 < i.1 + 1) := by omega
        simp only [hnot, hlt, heq, ite_false, sub_self]
  simp_rw [hpoint]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Every proper prefix sum `S_k = ∑_{i < k} π_i u_i` (`0 < k < n`) is strictly negative. -/
theorem prefixSumStrict_neg {n : ℕ} {π u : Fin n → ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    prefixSumStrict π u k < 0 := by
  set uk : ℝ := u ⟨k, hkn⟩
  set W1 : ℝ := ∑ i : Fin n, if i.1 < k then π i else 0
  set W2 : ℝ := ∑ i : Fin n, if ¬(i.1 < k) then π i else 0
  set S1 : ℝ := prefixSumStrict π u k
  set S2 : ℝ := ∑ i : Fin n, if ¬(i.1 < k) then π i * u i else 0
  have hW_sum : W1 + W2 = 1 := by
    calc
      W1 + W2 = ∑ i : Fin n, ((if i.1 < k then π i else 0) + (if ¬(i.1 < k) then π i else 0)) := by
        rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin n, π i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i.1 < k <;> simp [h]
      _ = 1 := hπ.2
  have hS_sum : S1 + S2 = 0 := by
    calc
      S1 + S2 = ∑ i : Fin n,
          ((if i.1 < k then π i * u i else 0) + (if ¬(i.1 < k) then π i * u i else 0)) := by
        unfold S1 prefixSumStrict
        rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin n, π i * u i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i.1 < k <;> simp [h]
      _ = 0 := hu_mean
  have hW1_pos : 0 < W1 := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    · by_cases h : i.1 < k
      · simp only [h, ite_true]; exact le_of_lt (hπ.1 i)
      · simp only [h, ite_false, le_refl]
    · simp only [hk0, ite_true]; exact hπ.1 ⟨0, by omega⟩
  have hW2_pos : 0 < W2 := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨k, hkn⟩, Finset.mem_univ _, ?_⟩
    · by_cases h : i.1 < k
      · simp [h]
      · simp [h, le_of_lt (hπ.1 i)]
    · rw [if_pos (lt_irrefl k)]
      exact hπ.1 ⟨k, hkn⟩
  have hS1_lt : S1 < W1 * uk := by
    have hmul : W1 * uk = ∑ i : Fin n, (if i.1 < k then π i * uk else 0) := by
      unfold W1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.1 < k <;> simp [h]
    rw [hmul]
    unfold S1 prefixSumStrict
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    · by_cases h : i.1 < k
      · simp only [h, ite_true]
        have hlt : i < ⟨k, hkn⟩ := h
        exact mul_le_mul_of_nonneg_left (le_of_lt (hu_mono hlt)) (le_of_lt (hπ.1 i))
      · simp only [h, ite_false, le_refl]
    · simp only [hk0, ite_true]
      have hlt : (⟨0, by omega⟩ : Fin n) < ⟨k, hkn⟩ := hk0
      exact mul_lt_mul_of_pos_left (hu_mono hlt) (hπ.1 ⟨0, by omega⟩)
  have hS2_ge : W2 * uk ≤ S2 := by
    have hmul : W2 * uk = ∑ i : Fin n, (if ¬(i.1 < k) then π i * uk else 0) := by
      unfold W2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.1 < k <;> simp [h]
    rw [hmul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : i.1 < k
    · simp [h]
    · simp only [h, not_false_eq_true, ite_true]
      have hle : (⟨k, hkn⟩ : Fin n) ≤ i := Nat.le_of_not_lt h
      exact mul_le_mul_of_nonneg_left (hu_mono.monotone hle) (le_of_lt (hπ.1 i))
  have hstep1 : W2 * S1 < W2 * (W1 * uk) := mul_lt_mul_of_pos_left hS1_lt hW2_pos
  have hstep2 : W1 * (W2 * uk) ≤ W1 * S2 := mul_le_mul_of_nonneg_left hS2_ge (le_of_lt hW1_pos)
  nlinarith

/-- Every nearest-neighbor conductance `c_k` (`k + 1 < n`) is strictly positive. -/
theorem conductance_pos {n : ℕ} {π u : Fin n → ℝ} {lam : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) (hlam : 0 < lam)
    {k : ℕ} (hk : k + 1 < n) :
    0 < conductance π u lam k := by
  unfold conductance
  rw [dif_pos hk]
  have hS : prefixSumStrict π u (k + 1) < 0 :=
    prefixSumStrict_neg hπ hu_mono hu_mean (Nat.succ_pos k) hk
  have hnum : 0 < -lam * prefixSumStrict π u (k + 1) := by nlinarith
  have hden : 0 < u ⟨k + 1, hk⟩ - u ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
    linarith [hu_mono hlt]
  exact div_pos hnum hden

/-- The birth--death completion `B(π, u, λ)` is a `π`-reversible generator. -/
theorem completionGenerator_isReversible {n : ℕ} {π u : Fin n → ℝ} {lam : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) (hlam : 0 < lam) :
    IsReversibleGenerator π (completionGenerator π u lam) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    unfold completionGenerator
    simp only [Matrix.of_apply]
    by_cases h1 : j.1 = i.1 + 1
    · simp only [if_pos h1]
      have hk : i.1 + 1 < n := by have := j.2; omega
      exact le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam hk) (hπ.1 i))
    · by_cases h2 : i.1 = j.1 + 1
      · simp only [if_neg h1, if_pos h2]
        have hk : j.1 + 1 < n := by have := i.2; omega
        exact le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam hk) (hπ.1 i))
      · simp only [if_neg h1, if_neg h2, if_neg hij, le_refl]
  · intro i
    unfold completionGenerator
    simp only [Matrix.of_apply]
    rw [sum_fin_tridiag i
      (fun _ => conductance π u lam i.1 / π i)
      (fun j => conductance π u lam j.1 / π i)
      (fun _ => -((if i.1 + 1 < n then conductance π u lam i.1 / π i else 0) +
                  (if 0 < i.1 then conductance π u lam (i.1 - 1) / π i else 0)))]
    by_cases h1 : i.1 + 1 < n <;> by_cases h2 : 0 < i.1 <;> simp [h1, h2]
  · intro i j
    unfold completionGenerator
    simp only [Matrix.of_apply]
    by_cases h1 : j.1 = i.1 + 1
    · have h2 : ¬(i.1 = j.1 + 1) := by omega
      simp only [if_pos h1, if_neg h2]
      have hpi : π i ≠ 0 := ne_of_gt (hπ.1 i)
      have hpj : π j ≠ 0 := ne_of_gt (hπ.1 j)
      rw [mul_comm (π i), div_mul_cancel₀ _ hpi, mul_comm (π j), div_mul_cancel₀ _ hpj]
    · by_cases h2 : i.1 = j.1 + 1
      · simp only [if_neg h1, if_pos h2]
        have hpi : π i ≠ 0 := ne_of_gt (hπ.1 i)
        have hpj : π j ≠ 0 := ne_of_gt (hπ.1 j)
        rw [mul_comm (π i), div_mul_cancel₀ _ hpi, mul_comm (π j), div_mul_cancel₀ _ hpj]
      · by_cases hij : i = j
        · subst hij; rfl
        · have hji : j ≠ i := Ne.symm hij
          simp only [if_neg h1, if_neg h2, if_neg hij, if_neg hji, mul_zero]

/-- Explicit action of `completionGenerator` on any vector `v : Fin n → ℝ`. -/
lemma completionGenerator_mulVec_apply {n : ℕ} (π u : Fin n → ℝ) (lam : ℝ)
    (v : Fin n → ℝ) (i : Fin n) :
    (completionGenerator π u lam).mulVec v i =
      (if hi : i.1 + 1 < n then
        (conductance π u lam i.1 / π i) * (v ⟨i.1 + 1, hi⟩ - v i)
      else 0) +
      (if hi0 : 0 < i.1 then
        (conductance π u lam (i.1 - 1) / π i) * (v ⟨i.1 - 1, by have := i.2; omega⟩ - v i)
      else 0) := by
  unfold completionGenerator
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hpoint :
      ∀ j : Fin n,
        (if j.1 = i.1 + 1 then conductance π u lam i.1 / π i
          else if i.1 = j.1 + 1 then conductance π u lam j.1 / π i
          else if i = j then
            -((if i.1 + 1 < n then conductance π u lam i.1 / π i else 0) +
              (if 0 < i.1 then conductance π u lam (i.1 - 1) / π i else 0))
          else 0) * v j =
        (if j.1 = i.1 + 1 then (conductance π u lam i.1 / π i) * v j
          else if i.1 = j.1 + 1 then (conductance π u lam j.1 / π i) * v j
          else if i = j then
            -((if i.1 + 1 < n then conductance π u lam i.1 / π i else 0) +
              (if 0 < i.1 then conductance π u lam (i.1 - 1) / π i else 0)) * v j
          else 0) := by
    intro j
    by_cases h1 : j.1 = i.1 + 1
    · simp only [if_pos h1]
    · by_cases h2 : i.1 = j.1 + 1
      · simp only [if_neg h1, if_pos h2]
      · by_cases h3 : i = j
        · simp only [if_neg h1, if_neg h2, if_pos h3]
        · simp only [if_neg h1, if_neg h2, if_neg h3, zero_mul]
  simp_rw [hpoint]
  rw [sum_fin_tridiag i
    (fun j => (conductance π u lam i.1 / π i) * v j)
    (fun j => (conductance π u lam j.1 / π i) * v j)
    (fun j => -((if i.1 + 1 < n then conductance π u lam i.1 / π i else 0) +
                (if 0 < i.1 then conductance π u lam (i.1 - 1) / π i else 0)) * v j)]
  by_cases h1 : i.1 + 1 < n <;> by_cases h2 : 0 < i.1 <;> simp [h1, h2] <;> ring

/-- The birth--death completion satisfies `B u = -λ u`. -/
theorem completionGenerator_mulVec_u {n : ℕ} {π u : Fin n → ℝ} {lam : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) :
    (completionGenerator π u lam).mulVec u = fun i => -lam * u i := by
  funext i
  rw [completionGenerator_mulVec_apply]
  have hpi : π i ≠ 0 := ne_of_gt (hπ.1 i)
  have hright :
      (if hi : i.1 + 1 < n then
        (conductance π u lam i.1 / π i) * (u ⟨i.1 + 1, hi⟩ - u i)
      else 0) = -lam * prefixSumStrict π u (i.1 + 1) / π i := by
    by_cases hi : i.1 + 1 < n
    · rw [dif_pos hi]
      unfold conductance
      rw [dif_pos hi]
      have hne : u ⟨i.1 + 1, hi⟩ - u i ≠ 0 := by
        have hlt : i < ⟨i.1 + 1, hi⟩ := Nat.lt_succ_self i.1
        exact ne_of_gt (sub_pos.mpr (hu_mono hlt))
      have heq : (⟨i.1, Nat.lt_of_succ_lt hi⟩ : Fin n) = i := Fin.ext rfl
      rw [heq]
      have hc : (-lam * prefixSumStrict π u (i.1 + 1) / (u ⟨i.1 + 1, hi⟩ - u i)) *
          (u ⟨i.1 + 1, hi⟩ - u i) = -lam * prefixSumStrict π u (i.1 + 1) :=
        div_mul_cancel₀ _ hne
      calc
        (-lam * prefixSumStrict π u (i.1 + 1) / (u ⟨i.1 + 1, hi⟩ - u i) / π i) *
            (u ⟨i.1 + 1, hi⟩ - u i)
            = ((-lam * prefixSumStrict π u (i.1 + 1) / (u ⟨i.1 + 1, hi⟩ - u i)) *
                (u ⟨i.1 + 1, hi⟩ - u i)) / π i := by ring
        _ = -lam * prefixSumStrict π u (i.1 + 1) / π i := by rw [hc]
    · rw [dif_neg hi]
      have hlast : i.1 + 1 = n := by have := i.2; omega
      rw [hlast, prefixSumStrict_self, hu_mean]
      ring
  have hleft :
      (if hi0 : 0 < i.1 then
        (conductance π u lam (i.1 - 1) / π i) * (u ⟨i.1 - 1, by have := i.2; omega⟩ - u i)
      else 0) = lam * prefixSumStrict π u i.1 / π i := by
    by_cases hi0 : 0 < i.1
    · rw [dif_pos hi0]
      have hk : (i.1 - 1) + 1 < n := by have := i.2; omega
      unfold conductance
      rw [dif_pos hk]
      have hi_eq : (⟨(i.1 - 1) + 1, hk⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hp_eq : (i.1 - 1) + 1 = i.1 := by omega
      have hne : u i - u ⟨i.1 - 1, by have := i.2; omega⟩ ≠ 0 := by
        have hlt : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin n) < i := by
          change i.1 - 1 < i.1; omega
        exact ne_of_gt (sub_pos.mpr (hu_mono hlt))
      rw [hi_eq, hp_eq]
      have hc : (-lam * prefixSumStrict π u i.1 / (u i - u ⟨i.1 - 1, by have := i.2; omega⟩)) *
          (u i - u ⟨i.1 - 1, by have := i.2; omega⟩) = -lam * prefixSumStrict π u i.1 :=
        div_mul_cancel₀ _ hne
      calc
        (-lam * prefixSumStrict π u i.1 / (u i - u ⟨i.1 - 1, by have := i.2; omega⟩) / π i) *
            (u ⟨i.1 - 1, by have := i.2; omega⟩ - u i)
            = -((-lam * prefixSumStrict π u i.1 / (u i - u ⟨i.1 - 1, by have := i.2; omega⟩)) *
                (u i - u ⟨i.1 - 1, by have := i.2; omega⟩)) / π i := by ring
        _ = -(-lam * prefixSumStrict π u i.1) / π i := by rw [hc]
        _ = lam * prefixSumStrict π u i.1 / π i := by ring
    · rw [dif_neg hi0]
      have hzero : i.1 = 0 := by omega
      rw [hzero, prefixSumStrict_zero]
      ring
  rw [hright, hleft]
  have hsub := prefixSumStrict_succ_sub π u i
  calc
    -lam * prefixSumStrict π u (i.1 + 1) / π i + lam * prefixSumStrict π u i.1 / π i
        = -lam * (prefixSumStrict π u (i.1 + 1) - prefixSumStrict π u i.1) / π i := by ring
    _ = -lam * (π i * u i) / π i := by rw [hsub]
    _ = (-lam * u i) * π i / π i := by ring
    _ = -lam * u i := mul_div_cancel_right₀ _ hpi

end CompletionDefs

section CertificateAndDomination

lemma certificateVec_step {n : ℕ} (u v : Fin n → ℝ) {k : ℕ} (hk : k + 1 < n) :
    certificateVec u v ⟨k + 1, hk⟩ - certificateVec u v ⟨k, Nat.lt_of_succ_lt hk⟩ =
      (v ⟨k + 1, hk⟩ - v ⟨k, Nat.lt_of_succ_lt hk⟩) ^ 2 /
        (u ⟨k + 1, hk⟩ - u ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  unfold certificateVec
  rw [Finset.sum_range_succ]
  simp only [add_sub_cancel_left, certStep, dif_pos hk]

lemma certificateVec_pointwise_offset {n : ℕ} {u : Fin n → ℝ} (hu_mono : StrictMono u)
    (v : Fin n → ℝ) (i : Fin n) :
    ∀ (d : ℕ) (hd : i.1 + d < n),
      (v ⟨i.1 + d, hd⟩ - v i) ^ 2 ≤
        (u ⟨i.1 + d, hd⟩ - u i) *
          (certificateVec u v ⟨i.1 + d, hd⟩ - certificateVec u v i)
  | 0, hd => by
      have heq : (⟨i.1 + 0, hd⟩ : Fin n) = i := Fin.ext rfl
      rw [heq]
      simp
  | d + 1, hd => by
      have hd' : i.1 + d < n := by omega
      have ih := certificateVec_pointwise_offset hu_mono v i d hd'
      let m : Fin n := ⟨i.1 + d, hd'⟩
      let m1 : Fin n := ⟨i.1 + d + 1, hd⟩
      have hA : 0 ≤ u m - u i := by
        have hle : i ≤ m := Nat.le_add_right i.1 d
        linarith [hu_mono.monotone hle]
      have hB : 0 < u m1 - u m := by
        have hlt : m < m1 := Nat.lt_succ_self (i.1 + d)
        linarith [hu_mono hlt]
      have hstep : certificateVec u v m1 - certificateVec u v m =
          (v m1 - v m) ^ 2 / (u m1 - u m) :=
        certificateVec_step u v hd
      have h2 : (v m1 - v m) ^ 2 = (u m1 - u m) * (certificateVec u v m1 - certificateVec u v m) := by
        rw [hstep, mul_comm, div_mul_cancel₀ _ (ne_of_gt hB)]
      have hz₁ : 0 ≤ certificateVec u v m - certificateVec u v i := by
        cases d with
        | zero =>
          have hm : m = i := Fin.ext rfl
          rw [hm, sub_self]
        | succ d' =>
          have hlt : i < m := by change i.1 < i.1 + (d' + 1); omega
          have hApos : 0 < u m - u i := sub_pos.mpr (hu_mono hlt)
          nlinarith [sq_nonneg (v m - v i)]
      have hcomb := two_step_cauchy_schwarz hA hB hz₁ ih h2
      have hx : (v m - v i) + (v m1 - v m) = v m1 - v i := by ring
      have hu' : (u m - u i) + (u m1 - u m) = u m1 - u i := by ring
      have hz : (certificateVec u v m - certificateVec u v i) +
          (certificateVec u v m1 - certificateVec u v m) =
          certificateVec u v m1 - certificateVec u v i := by ring
      rw [hx, hu', hz] at hcomb
      exact hcomb

/-- Pointwise weighted Cauchy--Schwarz certificate `(v_i - v_j)² ≤ (u_i - u_j)(z_i - z_j)`
for all `i, j : Fin n` (Lemma 3.1 / Eq. (3) in the paper). -/
theorem certificateVec_pointwise {n : ℕ} {u : Fin n → ℝ} (hu_mono : StrictMono u)
    (v : Fin n → ℝ) (i j : Fin n) :
    (v i - v j) ^ 2 ≤ (u i - u j) * (certificateVec u v i - certificateVec u v j) := by
  by_cases hij : i ≤ j
  · have hd : i.1 + (j.1 - i.1) < n := by
      have : i.1 ≤ j.1 := hij
      have := j.2
      omega
    have h := certificateVec_pointwise_offset hu_mono v i (j.1 - i.1) hd
    have hj_eq : (⟨i.1 + (j.1 - i.1), hd⟩ : Fin n) = j := by
      have : i.1 ≤ j.1 := hij
      exact Fin.ext (by dsimp; omega)
    rw [hj_eq] at h
    have h1 : (v i - v j) ^ 2 = (v j - v i) ^ 2 := by ring
    have h2 : (u i - u j) * (certificateVec u v i - certificateVec u v j) =
        (u j - u i) * (certificateVec u v j - certificateVec u v i) := by ring
    rw [h1, h2]
    exact h
  · have hji : j ≤ i := le_of_not_ge hij
    have hd : j.1 + (i.1 - j.1) < n := by
      have : j.1 ≤ i.1 := hji
      have := i.2
      omega
    have h := certificateVec_pointwise_offset hu_mono v j (i.1 - j.1) hd
    have hi_eq : (⟨j.1 + (i.1 - j.1), hd⟩ : Fin n) = i := by
      have : j.1 ≤ i.1 := hji
      exact Fin.ext (by dsimp; omega)
    rw [hi_eq] at h
    exact h

/-- Exact equality `λ ⟨z, u⟩_π = ⟨v, -B v⟩_π` for the certificate vector `z = certificateVec u v`. -/
theorem certificateVec_inner_u {n : ℕ} {π u : Fin n → ℝ} {lam : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) (hlam : 0 < lam)
    (v : Fin n → ℝ) :
    lam * piInner π (certificateVec u v) u =
      dirichletForm π (completionGenerator π u lam) v v := by
  set B := completionGenerator π u lam
  set z := certificateVec u v
  have hBrev : IsReversibleGenerator π B :=
    completionGenerator_isReversible hπ hu_mono hu_mean hlam
  have hBu : B.mulVec u = fun i => -lam * u i :=
    completionGenerator_mulVec_u hπ hu_mono hu_mean
  have hleft : lam * piInner π z u = dirichletForm π B z u := by
    unfold dirichletForm
    rw [hBu]
    have hrew : (fun i => -(-lam * u i)) = fun i => lam * u i := by
      funext i; ring
    rw [hrew, piInner_smul_right]
  rw [hleft, dirichletForm_eq_half_sum hBrev z u, dirichletForm_eq_half_sum hBrev v v]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : j.1 = i.1 + 1
  · have hk : i.1 + 1 < n := by have := j.2; omega
    have hj_eq : j = ⟨i.1 + 1, hk⟩ := Fin.ext h1
    have hstep : z j - z i = (v j - v i) ^ 2 / (u j - u i) := by
      rw [hj_eq]; exact certificateVec_step u v hk
    have hne : u j - u i ≠ 0 := by
      have hlt : i < j := by change i.1 < j.1; omega
      exact ne_of_gt (sub_pos.mpr (hu_mono hlt))
    have heq : (z i - z j) * (u i - u j) = (v i - v j) * (v i - v j) := by
      calc
        (z i - z j) * (u i - u j) = (z j - z i) * (u j - u i) := by ring
        _ = ((v j - v i) ^ 2 / (u j - u i)) * (u j - u i) := by rw [hstep]
        _ = (v j - v i) ^ 2 := div_mul_cancel₀ _ hne
        _ = (v i - v j) * (v i - v j) := by ring
    calc
      π i * B i j * (z i - z j) * (u i - u j)
          = π i * B i j * ((z i - z j) * (u i - u j)) := by ring
      _ = π i * B i j * ((v i - v j) * (v i - v j)) := by rw [heq]
      _ = π i * B i j * (v i - v j) * (v i - v j) := by ring
  · by_cases h2 : i.1 = j.1 + 1
    · have hk : j.1 + 1 < n := by have := i.2; omega
      have hi_eq : i = ⟨j.1 + 1, hk⟩ := Fin.ext h2
      have hstep : z i - z j = (v i - v j) ^ 2 / (u i - u j) := by
        rw [hi_eq]; exact certificateVec_step u v hk
      have hne : u i - u j ≠ 0 := by
        have hlt : j < i := by change j.1 < i.1; omega
        exact ne_of_gt (sub_pos.mpr (hu_mono hlt))
      have heq : (z i - z j) * (u i - u j) = (v i - v j) * (v i - v j) := by
        rw [hstep, div_mul_cancel₀ _ hne]
        ring
      calc
        π i * B i j * (z i - z j) * (u i - u j)
            = π i * B i j * ((z i - z j) * (u i - u j)) := by ring
        _ = π i * B i j * ((v i - v j) * (v i - v j)) := by rw [heq]
        _ = π i * B i j * (v i - v j) * (v i - v j) := by ring
    · by_cases hij : i = j
      · subst hij; simp
      · have hB0 : B i j = 0 := by
          unfold B completionGenerator
          simp only [Matrix.of_apply, h1, h2, hij, ite_false]
        rw [hB0]; ring

/-- **Lemma 3.1 (Ordered-eigenfunction completion lemma).**
Every `π`-reversible generator `R` on `Fin n` satisfying `R u = -λ u` obeys
`⟨v, -R v⟩_π ≤ ⟨v, -B v⟩_π` for every real vector `v : Fin n → ℝ`, where
`B = completionGenerator π u lam`. -/
theorem ordered_completion_dirichlet_le {n : ℕ} {π u : Fin n → ℝ} {lam : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) (hlam : 0 < lam)
    {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsReversibleGenerator π R)
    (hRu : R.mulVec u = fun i => -lam * u i)
    (v : Fin n → ℝ) :
    dirichletForm π R v v ≤ dirichletForm π (completionGenerator π u lam) v v := by
  set z := certificateVec u v
  have hstep1 :
      dirichletForm π R v v ≤ dirichletForm π R z u := by
    rw [dirichletForm_eq_half_sum hR v v, dirichletForm_eq_half_sum hR z u]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hcoeff : 0 ≤ π i * R i j := mul_nonneg (le_of_lt (hπ.1 i)) (hR.1.1 i j hij)
      have hpt := certificateVec_pointwise hu_mono v i j
      have hL : π i * R i j * (v i - v j) * (v i - v j) =
          (π i * R i j) * (v i - v j) ^ 2 := by ring
      have hR' : π i * R i j * (z i - z j) * (u i - u j) =
          (π i * R i j) * ((u i - u j) * (z i - z j)) := by ring
      rw [hL, hR']
      exact mul_le_mul_of_nonneg_left hpt hcoeff
  have hstep2 : dirichletForm π R z u = lam * piInner π z u := by
    unfold dirichletForm
    rw [hRu]
    have hrew : (fun i => -(-lam * u i)) = fun i => lam * u i := by
      funext i; ring
    rw [hrew, piInner_smul_right]
  rw [hstep2, certificateVec_inner_u hπ hu_mono hu_mean hlam v] at hstep1
  exact hstep1

/-- Rayleigh-quotient corollary of Lemma 3.1: for every nonzero `v`,
`⟨v, -R v⟩_π / ‖v‖_π² ≤ ⟨v, -B v⟩_π / ‖v‖_π²`. -/
theorem ordered_completion_rayleigh_le {n : ℕ} {π u : Fin n → ℝ} {lam : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) (hlam : 0 < lam)
    {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsReversibleGenerator π R)
    (hRu : R.mulVec u = fun i => -lam * u i)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    dirichletForm π R v v / piNormSq π v ≤
      dirichletForm π (completionGenerator π u lam) v v / piNormSq π v := by
  have hpos : 0 < piNormSq π v := piNormSq_pos_of_ne_zero hπ.1 hv
  exact div_le_div_of_nonneg_right
    (ordered_completion_dirichlet_le hπ hu_mono hu_mean hlam hR hRu v) (le_of_lt hpos)

end CertificateAndDomination

section TwoSidedStructure

/-- In Section 9, `Q u = -λ u` (`λ ≠ 0`) with stationary `π` forces `⟨1, u⟩_π = 0`. -/
theorem twoSided_u_orth_one {ι : Type*} [Fintype ι] {π u : ι → ℝ} {Q : Matrix ι ι ℝ} {lam : ℝ}
    (hstat : IsStationary π Q) (hlam : lam ≠ 0) (hQu : Q.mulVec u = fun i => -lam * u i) :
    piInner π (fun _ => 1) u = 0 := by
  have h1 : piInner π (fun _ => 1) (Q.mulVec u) = -lam * piInner π (fun _ => 1) u := by
    rw [hQu, piInner_smul_right]
  have h2 : piInner π (fun _ => 1) (Q.mulVec u) = 0 := by
    unfold piInner
    simp only [Matrix.mulVec, dotProduct, mul_one]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc
      ∑ i : ι, π i * (Q i j * u j)
          = (∑ i : ι, π i * Q i j) * u j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 * u j := by rw [hstat j]
      _ = 0 := zero_mul _
  rw [h2] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (neg_ne_zero.mpr hlam)

/-- In Section 9, if `π` is stationary for `Q` and `Q^♯ u = -λ u`, then `Q` preserves
`X = {1, u}^{⊥_π}`. -/
theorem twoSided_preserves_X {ι : Type*} [Fintype ι] {π u f : ι → ℝ} {Q : Matrix ι ι ℝ} {lam : ℝ}
    (hπ : IsProbVec π) (hstat : IsStationary π Q)
    (hQadj : (piAdjoint π Q).mulVec u = fun i => -lam * u i)
    (hf_u : piInner π u f = 0) :
    piInner π (fun _ => 1) (Q.mulVec f) = 0 ∧ piInner π u (Q.mulVec f) = 0 := by
  constructor
  · unfold piInner
    simp only [Matrix.mulVec, dotProduct, mul_one]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc
      ∑ i : ι, π i * (Q i j * f j)
          = (∑ i : ι, π i * Q i j) * f j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 * f j := by rw [hstat j]
      _ = 0 := zero_mul _
  · have hpi_ne : ∀ i, π i ≠ 0 := fun i => ne_of_gt (hπ.1 i)
    rw [piInner_comm, ← piAdjoint_inner hpi_ne Q f u, hQadj, piInner_smul_right,
        piInner_comm, hf_u, mul_zero]

/-- The additive reversible part `R = (1/2)(Q + Q^♯)` of a stationary row generator `Q`
is a `π`-reversible generator, preserves any two-sided eigenpair, and has the same
quadratic Dirichlet form as `Q` on all real vectors (used in Theorem 9.1(iv)). -/
theorem normal_symmetrization_isReversible {ι : Type*} [Fintype ι]
    {π : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hπ : IsProbVec π) (hQ : IsRowGenerator Q) (hstat : IsStationary π Q) :
    IsReversibleGenerator π ((1 / 2 : ℝ) • (Q + piAdjoint π Q)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, piAdjoint, Matrix.of_apply]
    have h1 : 0 ≤ Q i j := hQ.1 i j hij
    have h2 : 0 ≤ (π j / π i) * Q j i :=
      mul_nonneg (le_of_lt (div_pos (hπ.1 j) (hπ.1 i))) (hQ.1 j i (Ne.symm hij))
    linarith
  · intro i
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, piAdjoint, Matrix.of_apply]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hQ.2 i, zero_add]
    have hsum : (∑ j : ι, π j / π i * Q j i) = 0 := by
      calc
        ∑ j : ι, π j / π i * Q j i
            = (∑ j : ι, π j * Q j i) / π i := by
                rw [div_eq_mul_inv, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 / π i := by rw [hstat i]
        _ = 0 := zero_div _
    rw [hsum, mul_zero]
  · intro i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, piAdjoint, Matrix.of_apply]
    have hpi : π i ≠ 0 := ne_of_gt (hπ.1 i)
    have hpj : π j ≠ 0 := ne_of_gt (hπ.1 j)
    have hc1 : π i * (π j / π i) = π j := by rw [mul_comm, div_mul_cancel₀ _ hpi]
    have hc2 : π j * (π i / π j) = π i := by rw [mul_comm, div_mul_cancel₀ _ hpj]
    calc
      π i * (1 / 2 * (Q i j + π j / π i * Q j i))
          = 1 / 2 * (π i * Q i j + (π i * (π j / π i)) * Q j i) := by ring
      _ = 1 / 2 * (π i * Q i j + π j * Q j i) := by rw [hc1]
      _ = 1 / 2 * (π j * Q j i + (π j * (π i / π j)) * Q i j) := by rw [hc2]; ring
      _ = π j * (1 / 2 * (Q j i + π i / π j * Q i j)) := by ring

lemma normal_symmetrization_dirichlet_eq {ι : Type*} [Fintype ι]
    {π : ι → ℝ} {Q : Matrix ι ι ℝ} (hπ : IsProbVec π) (v : ι → ℝ) :
    dirichletForm π ((1 / 2 : ℝ) • (Q + piAdjoint π Q)) v v = dirichletForm π Q v v := by
  have hpi_ne : ∀ i, π i ≠ 0 := fun i => ne_of_gt (hπ.1 i)
  have hadj : piInner π v ((piAdjoint π Q).mulVec v) = piInner π v (Q.mulVec v) := by
    rw [piAdjoint_inner hpi_ne Q v v, piInner_comm]
  unfold dirichletForm
  have hmv :
      ((1 / 2 : ℝ) • (Q + piAdjoint π Q)).mulVec v =
        fun i => (1 / 2 : ℝ) * (Q.mulVec v i + (piAdjoint π Q).mulVec v i) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmv]
  have hneg :
      (fun i => -((1 / 2 : ℝ) * (Q.mulVec v i + (piAdjoint π Q).mulVec v i))) =
        fun i => (-1 / 2 : ℝ) * (Q.mulVec v i + (piAdjoint π Q).mulVec v i) := by
    funext i; ring
  rw [hneg, piInner_smul_right, piInner_add_right, hadj, piInner_neg_right]
  ring

theorem normal_symmetrization_dirichlet_le {n : ℕ} {π u : Fin n → ℝ} {lam : ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hQ : IsRowGenerator Q) (hstat : IsStationary π Q)
    (hu_mono : StrictMono u) (hlam : 0 < lam)
    (hQu : Q.mulVec u = fun i => -lam * u i)
    (hQadj : (piAdjoint π Q).mulVec u = fun i => -lam * u i)
    (v : Fin n → ℝ) :
    dirichletForm π Q v v ≤ dirichletForm π (completionGenerator π u lam) v v := by
  have hu_mean : ∑ i : Fin n, π i * u i = 0 := by
    have h0 := twoSided_u_orth_one hstat (ne_of_gt hlam) hQu
    unfold piInner at h0
    simpa only [mul_one] using h0
  set R := (1 / 2 : ℝ) • (Q + piAdjoint π Q)
  have hR : IsReversibleGenerator π R := normal_symmetrization_isReversible hπ hQ hstat
  have hRu : R.mulVec u = fun i => -lam * u i := by
    funext i
    have hmv :
        R.mulVec u i = (1 / 2 : ℝ) * (Q.mulVec u i + (piAdjoint π Q).mulVec u i) := by
      simp only [R, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmv, hQu, hQadj]
    ring
  rw [← normal_symmetrization_dirichlet_eq hπ v]
  exact ordered_completion_dirichlet_le hπ hu_mono hu_mean hlam hR hRu v

end TwoSidedStructure

end NonnormalObservationCost
