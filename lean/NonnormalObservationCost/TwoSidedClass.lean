import NonnormalObservationCost.OrderedCompletion
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Generators with a two-sided slow eigenvector (Section 9: Lemma 9.2 and Theorem 9.1(iv))

This module formalizes Section 9 of Samuil Petkov's paper:

* `completionGenerator_eigenspace_subsingleton`: every eigenvalue of `-B` is simple (paper
  line 999);
* `completionStep_preserves_monotone` and `completionStep_pow_preserves_monotone`: for
  sufficiently small `h > 0`, `P = I + h B` and all its powers `P^m` preserve nondecreasing
  functions (paper line 1001);
* `piInner_strictMono_monotone_pos`: `⟨u, g⟩_π > 0` for strictly increasing mean-zero `u`
  and nonzero nondecreasing mean-zero `g` (paper line 1009);
* `gap_is_monotone_of_spectral_decomp` (**Lemma 9.2, `lem:gapismonotone`**): given the finite
  `π`-orthogonal spectral decomposition of `-B`, `λ` is the smallest nonzero eigenvalue `μ₁`
  and every eigenvalue on `X = {1, u}^{⊥_π}` strictly exceeds `λ` (in particular `γ* > λ`);
* `theorem_class_part_iv` (**Theorem 9.1(iv)**): for reversible `Q`, `⟨v, -Q v⟩_π ≤ ⟨v, -B v⟩_π`
  and no test satisfies both error constraints at `0 < α < 1/2`; for normal (or arbitrary
  two-sided) `Q`, the additive reversible part `R = (1/2)(Q + Q^♯)` is `π`-reversible with
  `R u = -λ u` and `⟨v, -Q v⟩_π = ⟨v, -R v⟩_π ≤ ⟨v, -B v⟩_π`.
-/

namespace NonnormalObservationCost

section SimplicityAndMonotonicity

/-- Simplicity of eigenvalues of `B = completionGenerator π u lam`: any eigenvector vanishing at
state `0` vanishes identically (Lemma 9.2, line 999). -/
theorem completionGenerator_eigenspace_subsingleton {n : ℕ} {π u : Fin n → ℝ} {lam μ : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) (hlam : 0 < lam)
    {v : Fin n → ℝ}
    (heig : (completionGenerator π u lam).mulVec v = fun i => -μ * v i)
    (hv0 : ∀ h0 : 0 < n, v ⟨0, h0⟩ = 0) :
    v = 0 := by
  have hzero : ∀ (k : ℕ) (hk : k < n), v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      cases k with
      | zero => exact hv0 hk
      | succ m =>
        have hm : m < n := Nat.lt_of_succ_lt hk
        have hvm : v ⟨m, hm⟩ = 0 := ih m (Nat.lt_succ_self m) hm
        have heq := congrFun heig ⟨m, hm⟩
        rw [completionGenerator_mulVec_apply, dif_pos hk] at heq
        have hleft :
            (if hi0 : 0 < m then
              conductance π u lam (m - 1) / π ⟨m, hm⟩ *
                (v ⟨m - 1, by omega⟩ - v ⟨m, hm⟩)
            else 0) = 0 := by
          by_cases hi0 : 0 < m
          · rw [dif_pos hi0, ih (m - 1) (by omega) (by omega), hvm]
            ring
          · rw [dif_neg hi0]
        rw [hleft, hvm, add_zero, sub_zero, mul_zero] at heq
        have hcpos : 0 < conductance π u lam m / π ⟨m, hm⟩ :=
          div_pos (conductance_pos hπ hu_mono hu_mean hlam hk) (hπ.1 ⟨m, hm⟩)
        exact (mul_eq_zero.mp heq).resolve_left (ne_of_gt hcpos)
  funext i
  exact hzero i.1 i.2

/-- Monotonicity criterion on `Fin n`: checking adjacent steps `f k ≤ f (k + 1)` suffices. -/
lemma monotone_fin_of_step {n : ℕ} {f : Fin n → ℝ}
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n), f ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ f ⟨k + 1, hk⟩) :
    Monotone f := by
  have hoffset : ∀ (i : Fin n) (d : ℕ) (hd : i.1 + d < n), f i ≤ f ⟨i.1 + d, hd⟩ := by
    intro i d
    induction d with
    | zero =>
      intro hd
      have heq : (⟨i.1 + 0, hd⟩ : Fin n) = i := Fin.ext rfl
      rw [heq]
    | succ d ih =>
      intro hd
      have hd' : i.1 + d < n := by omega
      exact le_trans (ih hd') (hstep (i.1 + d) hd)
  intro i j hij
  have hd : i.1 + (j.1 - i.1) < n := by
    have : i.1 ≤ j.1 := hij
    have := j.2
    omega
  have h := hoffset i (j.1 - i.1) hd
  have hj : (⟨i.1 + (j.1 - i.1), hd⟩ : Fin n) = j := by
    have : i.1 ≤ j.1 := hij
    exact Fin.ext (by dsimp; omega)
  rwa [hj] at h

/-- For small `h ≥ 0`, the discrete step matrix `P = I + h B` preserves nondecreasing functions
(Lemma 9.2, line 1001). -/
theorem completionStep_preserves_monotone {n : ℕ} {π u : Fin n → ℝ} {lam h : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) (hlam : 0 < lam)
    (hh0 : 0 ≤ h)
    (hh1 : ∀ (k : ℕ) (hk : k + 1 < n),
      h * (conductance π u lam k / π ⟨k, Nat.lt_of_succ_lt hk⟩ +
        conductance π u lam k / π ⟨k + 1, hk⟩) ≤ 1)
    {f : Fin n → ℝ} (hf : Monotone f) :
    Monotone (((1 : Matrix (Fin n) (Fin n) ℝ) + h • completionGenerator π u lam).mulVec f) := by
  refine monotone_fin_of_step fun k hk => ?_
  let i : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let i1 : Fin n := ⟨k + 1, hk⟩
  have hmv : ∀ x : Fin n,
      (((1 : Matrix (Fin n) (Fin n) ℝ) + h • completionGenerator π u lam).mulVec f) x =
        f x + h * (completionGenerator π u lam).mulVec f x := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rfl
  rw [hmv i, hmv i1, completionGenerator_mulVec_apply, completionGenerator_mulVec_apply]
  have hi_right : i.1 + 1 < n := hk
  have hi1_left : 0 < i1.1 := Nat.succ_pos k
  rw [dif_pos hi_right, dif_pos hi1_left]
  have hleft_nonpos :
      (if hi0 : 0 < i.1 then
        conductance π u lam (i.1 - 1) / π i * (f ⟨i.1 - 1, by have := i.2; omega⟩ - f i)
      else 0) ≤ 0 := by
    by_cases hi0 : 0 < i.1
    · rw [dif_pos hi0]
      have hpos : 0 ≤ conductance π u lam (i.1 - 1) / π i :=
        le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam (by have := i.2; omega)) (hπ.1 i))
      have hle : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin n) ≤ i := Nat.sub_le i.1 1
      have hsub : f ⟨i.1 - 1, by have := i.2; omega⟩ - f i ≤ 0 := sub_nonpos.mpr (hf hle)
      exact mul_nonpos_of_nonneg_of_nonpos hpos hsub
    · rw [dif_neg hi0]
  have hright_nonneg :
      0 ≤ (if hi2 : i1.1 + 1 < n then
        conductance π u lam i1.1 / π i1 * (f ⟨i1.1 + 1, hi2⟩ - f i1)
      else 0) := by
    by_cases hi2 : i1.1 + 1 < n
    · rw [dif_pos hi2]
      have hpos : 0 ≤ conductance π u lam i1.1 / π i1 :=
        le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam hi2) (hπ.1 i1))
      have hle : i1 ≤ ⟨i1.1 + 1, hi2⟩ := Nat.le_succ i1.1
      have hsub : 0 ≤ f ⟨i1.1 + 1, hi2⟩ - f i1 := sub_nonneg.mpr (hf hle)
      exact mul_nonneg hpos hsub
    · rw [dif_neg hi2]
  have hf_step : 0 ≤ f i1 - f i := sub_nonneg.mpr (hf (Nat.le_succ k))
  have hcoeff : 0 ≤ 1 - h * (conductance π u lam k / π i + conductance π u lam k / π i1) :=
    sub_nonneg.mpr (hh1 k hk)
  have hprod_nn : 0 ≤ (1 - h * (conductance π u lam k / π i + conductance π u lam k / π i1)) * (f i1 - f i) :=
    mul_nonneg hcoeff hf_step
  have hi_eq : (⟨i1.1 - 1, by have := i1.2; omega⟩ : Fin n) = i := Fin.ext rfl
  have hi1_eq : (⟨i.1 + 1, hi_right⟩ : Fin n) = i1 := Fin.ext rfl
  have hk_eq : i1.1 - 1 = k := rfl
  rw [hi_eq, hi1_eq, hk_eq]
  have h1 : 0 ≤ h * (if hi2 : i1.1 + 1 < n then
      conductance π u lam i1.1 / π i1 * (f ⟨i1.1 + 1, hi2⟩ - f i1) else 0) :=
    mul_nonneg hh0 hright_nonneg
  have h2 : h * (if hi0 : 0 < i.1 then
      conductance π u lam (i.1 - 1) / π i * (f ⟨i.1 - 1, by have := i.2; omega⟩ - f i) else 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hh0 hleft_nonpos
  have hi_val : i.1 = k := rfl
  have hident :
      (f i1 + h * ((if hi2 : i1.1 + 1 < n then
          conductance π u lam i1.1 / π i1 * (f ⟨i1.1 + 1, hi2⟩ - f i1) else 0) +
        conductance π u lam k / π i1 * (f i - f i1))) -
      (f i + h * (conductance π u lam i.1 / π i * (f i1 - f i) +
        if hi0 : 0 < i.1 then
          conductance π u lam (i.1 - 1) / π i * (f ⟨i.1 - 1, by have := i.2; omega⟩ - f i) else 0)) =
      (1 - h * (conductance π u lam k / π i + conductance π u lam k / π i1)) * (f i1 - f i) +
        h * (if hi2 : i1.1 + 1 < n then
          conductance π u lam i1.1 / π i1 * (f ⟨i1.1 + 1, hi2⟩ - f i1) else 0) -
        h * (if hi0 : 0 < i.1 then
          conductance π u lam (i.1 - 1) / π i * (f ⟨i.1 - 1, by have := i.2; omega⟩ - f i) else 0) := by
    rw [show conductance π u lam i.1 = conductance π u lam k from rfl]
    ring
  linarith

lemma completionStep_pow_preserves_monotone {n : ℕ} {π u : Fin n → ℝ} {lam h : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) (hlam : 0 < lam)
    (hh0 : 0 ≤ h)
    (hh1 : ∀ (k : ℕ) (hk : k + 1 < n),
      h * (conductance π u lam k / π ⟨k, Nat.lt_of_succ_lt hk⟩ +
        conductance π u lam k / π ⟨k + 1, hk⟩) ≤ 1)
    {f : Fin n → ℝ} (hf : Monotone f) (t : ℕ) :
    Monotone ((((1 : Matrix (Fin n) (Fin n) ℝ) + h • completionGenerator π u lam) ^ t).mulVec f) := by
  induction t with
  | zero => simpa only [pow_zero, Matrix.one_mulVec] using hf
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact completionStep_preserves_monotone hπ hu_mono hu_mean hlam hh0 hh1 ih

/-- Strict positivity `⟨u, g⟩_π > 0` for strictly increasing mean-zero `u` and nonzero
nondecreasing mean-zero `g` (Lemma 9.2, line 1009). -/
theorem piInner_strictMono_monotone_pos {n : ℕ} {π u g : Fin n → ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u) (hu_mean : ∑ i : Fin n, π i * u i = 0)
    (hg_mono : Monotone g) (hg_mean : ∑ i : Fin n, π i * g i = 0) (hg_ne : g ≠ 0) :
    0 < piInner π u g := by
  have hident :
      2 * piInner π u g = ∑ i : Fin n, ∑ k : Fin n, π i * π k * (u i - u k) * (g i - g k) := by
    have hsplit :
        ∀ i k : Fin n,
          π i * π k * (u i - u k) * (g i - g k) =
            ((π i * u i * g i) * π k - (π i * u i) * (π k * g k)) +
              (π i * (π k * u k * g k) - (π i * g i) * (π k * u k)) := fun i k => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, ∑ k : Fin n, (π i * u i * g i) * π k) = piInner π u g := by
      unfold piInner
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, hπ.2, mul_one]
    have h2 : (∑ i : Fin n, ∑ k : Fin n, (π i * u i) * (π k * g k)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hg_mean, mul_zero]
    have h3 : (∑ i : Fin n, ∑ k : Fin n, π i * (π k * u k * g k)) = piInner π u g := by
      rw [Finset.sum_comm]
      unfold piInner
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, hπ.2, one_mul]
    have h4 : (∑ i : Fin n, ∑ k : Fin n, (π i * g i) * (π k * u k)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hu_mean, mul_zero]
    rw [h1, h2, h3, h4]
    ring
  have hterm_nn : ∀ i k : Fin n, 0 ≤ π i * π k * (u i - u k) * (g i - g k) := by
    intro i k
    have hpi : 0 ≤ π i * π k := mul_nonneg (le_of_lt (hπ.1 i)) (le_of_lt (hπ.1 k))
    have hprod : 0 ≤ (u i - u k) * (g i - g k) := by
      by_cases hik : i ≤ k
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hu_mono.monotone hik)) (sub_nonpos.mpr (hg_mono hik))
      · have hki : k ≤ i := le_of_not_ge hik
        exact mul_nonneg (sub_nonneg.mpr (hu_mono.monotone hki)) (sub_nonneg.mpr (hg_mono hki))
    have hrew : π i * π k * (u i - u k) * (g i - g k) = (π i * π k) * ((u i - u k) * (g i - g k)) := by
      ring
    rw [hrew]
    exact mul_nonneg hpi hprod
  -- g is nonconstant since g ≠ 0 and ∑ π_i g_i = 0
  have hnonconst : ∃ i₀ k₀ : Fin n, g i₀ ≠ g k₀ := by
    by_contra hall
    have hne : ∃ i₀ : Fin n, g i₀ ≠ 0 := Classical.not_forall.mp fun h0 => hg_ne (funext h0)
    obtain ⟨i₀, hi₀⟩ := hne
    have hconst : ∀ i : Fin n, g i = g i₀ := by
      intro i
      by_contra hdiff
      exact hall ⟨i, i₀, hdiff⟩
    have hsum : ∑ i : Fin n, π i * g i = g i₀ := by
      calc
        ∑ i : Fin n, π i * g i = ∑ i : Fin n, π i * g i₀ :=
          Finset.sum_congr rfl fun i _ => by rw [hconst i]
        _ = (∑ i : Fin n, π i) * g i₀ := (Finset.sum_mul _ _ _).symm
        _ = g i₀ := by rw [hπ.2, one_mul]
    exact hi₀ (by linarith)
  obtain ⟨i₀, k₀, hik_ne⟩ := hnonconst
  have hpos_pair : 0 < π i₀ * π k₀ * (u i₀ - u k₀) * (g i₀ - g k₀) := by
    have hpi : 0 < π i₀ * π k₀ := mul_pos (hπ.1 i₀) (hπ.1 k₀)
    have hprod : 0 < (u i₀ - u k₀) * (g i₀ - g k₀) := by
      rcases lt_trichotomy i₀ k₀ with hlt | heq | hgt
      · have hu' : u i₀ - u k₀ < 0 := sub_neg.mpr (hu_mono hlt)
        have hg' : g i₀ - g k₀ < 0 :=
          sub_neg.mpr (lt_of_le_of_ne (hg_mono (le_of_lt hlt)) hik_ne)
        exact mul_pos_of_neg_of_neg hu' hg'
      · exact absurd (congrArg g heq) hik_ne
      · have hu' : 0 < u i₀ - u k₀ := sub_pos.mpr (hu_mono hgt)
        have hg' : 0 < g i₀ - g k₀ :=
          sub_pos.mpr (lt_of_le_of_ne (hg_mono (le_of_lt hgt)) (Ne.symm hik_ne))
        exact mul_pos hu' hg'
    have hrew : π i₀ * π k₀ * (u i₀ - u k₀) * (g i₀ - g k₀) =
        (π i₀ * π k₀) * ((u i₀ - u k₀) * (g i₀ - g k₀)) := by ring
    rw [hrew]
    exact mul_pos hpi hprod
  have hsum_pos : 0 < ∑ i : Fin n, ∑ k : Fin n, π i * π k * (u i - u k) * (g i - g k) := by
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun k _ => hterm_nn i k)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact Finset.sum_pos' (fun k _ => hterm_nn i₀ k) ⟨k₀, Finset.mem_univ k₀, hpos_pair⟩
  linarith

end SimplicityAndMonotonicity

section LemmaGapIsMonotone

/-- Elementary Bernoulli-Archimedean power decay: if `0 ≤ r < 1` and `ε > 0`, then `∃ m, r^m < ε`. -/
lemma exists_pow_lt_of_lt_one_real {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ m : ℕ, r ^ m < ε := by
  by_cases h0 : r = 0
  · subst h0; refine ⟨1, ?_⟩; simpa using hε
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    set d := (1 - r) / r
    have hd : 0 < d := div_pos (sub_pos.mpr hr1) hrpos
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) * d ≤ (1 + d) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        have hnn : 0 ≤ (m : ℝ) * d ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg d)
        nlinarith
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (d * ε))
    refine ⟨m, ?_⟩
    have h1d : 1 + d = r⁻¹ := by
      dsimp only [d]
      apply mul_right_cancel₀ (ne_of_gt hrpos)
      rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hrpos), inv_mul_cancel₀ (ne_of_gt hrpos)]
      ring
    have hden_pos : 0 < 1 + (m : ℝ) * d := by positivity
    have hpow_ge : 1 + (m : ℝ) * d ≤ (r ^ m)⁻¹ := by
      rw [← inv_pow, ← h1d]
      exact hbern m
    have hrm_pos : 0 < r ^ m := pow_pos hrpos m
    have hinv : r ^ m ≤ 1 / (1 + (m : ℝ) * d) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hrm_pos)
      rw [mul_inv_cancel₀ (ne_of_gt hrm_pos)] at hmul
      rw [le_div_iff₀ hden_pos]
      exact hmul
    have hlt : 1 / (1 + (m : ℝ) * d) < ε := by
      rw [div_lt_iff₀ hden_pos]
      have hmul := mul_lt_mul_of_pos_left hm (mul_pos hd hε)
      have hc : d * ε * (1 / (d * ε)) = 1 := by
        rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (mul_pos hd hε))]
      have hcomm : d * ε * (m : ℝ) = ε * ((m : ℝ) * d) := by ring
      have hlt1 : 1 < ε * ((m : ℝ) * d) := by linarith
      have hlt2 : ε * (1 + (m : ℝ) * d) = ε + ε * ((m : ℝ) * d) := by ring
      linarith
    exact lt_of_le_of_lt hinv hlt

/-- **Lemma 9.2 (`lem:gapismonotone`, modulo finite real symmetric spectral decomposition).**
Given the sorted `π`-orthogonal eigenbasis `(μ, e)` of `-B` (`0 = μ₀ < μ₁ < ⋯ < μ_{n-1}`, `e₀ = 1`),
the prescribed rate `λ` equals the smallest nonzero eigenvalue `μ₁`, and every eigenvalue on
`X = {1, u}^{⊥_π}` strictly exceeds `λ`. -/
theorem gap_is_monotone_of_spectral_decomp {n : ℕ} (hn : 2 ≤ n)
    {π u : Fin n → ℝ} {lam : ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u)
    (hu_mean : ∑ i : Fin n, π i * u i = 0) (hlam : 0 < lam)
    (μ : Fin n → ℝ) (e : Fin n → Fin n → ℝ)
    (hμ0 : μ ⟨0, by omega⟩ = 0)
    (hμ_mono : StrictMono μ)
    (he0 : e ⟨0, by omega⟩ = fun _ => 1)
    (he_eig : ∀ j : Fin n, (completionGenerator π u lam).mulVec (e j) = fun i => -(μ j) * e j i)
    (he_norm : ∀ j : Fin n, 0 < piNormSq π (e j))
    (he_orth : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → piInner π (e j₁) (e j₂) = 0)
    (he_span : ∀ f : Fin n → ℝ, ∃ c : Fin n → ℝ, f = fun i => ∑ j : Fin n, c j * e j i) :
    lam = μ ⟨1, by omega⟩ ∧ ∀ j : Fin n, 2 ≤ j.1 → lam < μ j := by
  let B := completionGenerator π u lam
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have hBrev : IsReversibleGenerator π B :=
    completionGenerator_isReversible hπ hu_mono hu_mean hlam
  have hBu : B.mulVec u = fun i => -lam * u i :=
    completionGenerator_mulVec_u hπ hu_mono hu_mean
  -- Step 1: find a monotone upper-tail indicator f_m with ⟨f_m, e₁⟩_π ≠ 0
  let ind : Fin n → Fin n → ℝ := fun m i => if m ≤ i then 1 else 0
  have hind_mono : ∀ m : Fin n, Monotone (ind m) := by
    intro m a b hab
    dsimp only [ind]
    by_cases ha : m ≤ a
    · rw [if_pos ha, if_pos (le_trans ha hab)]
    · by_cases hb : m ≤ b
      · rw [if_neg ha, if_pos hb]; norm_num
      · rw [if_neg ha, if_neg hb]
  have hex_m : ∃ m : Fin n, piInner π (ind m) (e j1) ≠ 0 := by
    by_contra hall
    have he1_zero : e j1 = 0 := by
      funext k
      have hkm : piInner π (ind k) (e j1) = 0 := by
        by_contra hne; exact hall ⟨k, hne⟩
      have hdiff :
          π k * e j1 k =
            piInner π (ind k) (e j1) -
              if hk : k.1 + 1 < n then piInner π (ind ⟨k.1 + 1, hk⟩) (e j1) else 0 := by
        by_cases hk : k.1 + 1 < n
        · rw [dif_pos hk]
          unfold piInner ind
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ i : Fin n,
              π i * (if k ≤ i then (1 : ℝ) else 0) * e j1 i -
                π i * (if (⟨k.1 + 1, hk⟩ : Fin n) ≤ i then (1 : ℝ) else 0) * e j1 i =
              if i = k then π i * e j1 i else 0 := by
            intro i
            by_cases hik : i = k
            · subst hik
              have h1 : i ≤ i := le_refl i
              have h2 : ¬((⟨i.1 + 1, hk⟩ : Fin n) ≤ i) := by
                change ¬(i.1 + 1 ≤ i.1); omega
              simp [h2]
            · by_cases hki : k ≤ i
              · have hki' : (⟨k.1 + 1, hk⟩ : Fin n) ≤ i := by
                  have hneval : i.1 ≠ k.1 := fun hv => hik (Fin.ext hv)
                  have hle : k.1 ≤ i.1 := hki
                  change k.1 + 1 ≤ i.1; omega
                simp [hik, hki, hki']
              · have hki' : ¬((⟨k.1 + 1, hk⟩ : Fin n) ≤ i) := by
                  have hlt : i.1 < k.1 := Nat.lt_of_not_le hki
                  change ¬(k.1 + 1 ≤ i.1); omega
                simp [hik, hki, hki']
          simp_rw [hpt]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · rw [dif_neg hk, sub_zero]
          unfold piInner ind
          have hpt : ∀ i : Fin n,
              π i * (if k ≤ i then (1 : ℝ) else 0) * e j1 i =
                if i = k then π i * e j1 i else 0 := by
            intro i
            by_cases hik : i = k
            · subst hik; simp
            · have hnot : ¬(k ≤ i) := by
                have hneval : i.1 ≠ k.1 := fun hv => hik (Fin.ext hv)
                have hi2 : i.1 < n := i.2
                have hk2 : k.1 < n := k.2
                change ¬(k.1 ≤ i.1); omega
              simp [hik, hnot]
          simp_rw [hpt]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hnext0 : (if hk : k.1 + 1 < n then piInner π (ind ⟨k.1 + 1, hk⟩) (e j1) else 0) = 0 := by
        by_cases hk : k.1 + 1 < n
        · rw [dif_pos hk]; by_contra hne; exact hall ⟨⟨k.1 + 1, hk⟩, hne⟩
        · rw [dif_neg hk]
      rw [hkm, hnext0, sub_zero] at hdiff
      exact (mul_eq_zero.mp hdiff).resolve_left (ne_of_gt (hπ.1 k))
    have hpos := he_norm j1
    rw [he1_zero] at hpos
    unfold piNormSq piInner at hpos
    simp at hpos
  obtain ⟨m₀, hm₀⟩ := hex_m
  -- Step 2: expand ind m₀ in the orthogonal eigenbasis
  obtain ⟨c, hc_eq⟩ := he_span (ind m₀)
  have hc1_ne : c j1 ≠ 0 := by
    have hinner : piInner π (ind m₀) (e j1) = c j1 * piNormSq π (e j1) := by
      rw [hc_eq]
      unfold piNormSq piInner
      calc
        ∑ i : Fin n, π i * (∑ j : Fin n, c j * e j i) * e j1 i
            = ∑ j : Fin n, c j * piInner π (e j) (e j1) := by
                unfold piInner
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j : Fin n, if j = j1 then c j * piInner π (e j) (e j1) else 0 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hjj : j = j1
                · simp [hjj]
                · simp [hjj, he_orth j j1 hjj]
        _ = c j1 * piInner π (e j1) (e j1) := by
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    intro hc0
    rw [hc0, zero_mul] at hinner
    exact hm₀ hinner
  -- Step 3: choose small h > 0 so P = I + h B preserves Monotone and has strictly positive
  -- eigenvalues 1 = λ_0 > λ_1 > λ_2 > ... > 0
  have hμ_nn : ∀ j : Fin n, 0 ≤ μ j := fun j => by
    have hle : j0 ≤ j := Nat.zero_le j.1
    rw [← hμ0]; exact hμ_mono.monotone hle
  let M : ℝ := 1 + μ jlast +
      ∑ k : Fin n, if hk : k.1 + 1 < n then
        conductance π u lam k.1 / π k + conductance π u lam k.1 / π ⟨k.1 + 1, hk⟩
      else 0
  have hM_ge1 : 1 ≤ M := by
    have hsum_nn : 0 ≤ ∑ k : Fin n, if hk : k.1 + 1 < n then
        conductance π u lam k.1 / π k + conductance π u lam k.1 / π ⟨k.1 + 1, hk⟩ else 0 := by
      refine Finset.sum_nonneg fun k _ => ?_
      by_cases hk : k.1 + 1 < n
      · rw [dif_pos hk]
        exact add_nonneg
          (le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam hk) (hπ.1 k)))
          (le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam hk) (hπ.1 ⟨k.1 + 1, hk⟩)))
      · rw [dif_neg hk]
    have hμlast : 0 ≤ μ jlast := hμ_nn jlast
    dsimp only [M]
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM_ge1
  let h : ℝ := 1 / (2 * M)
  have hh_pos : 0 < h := div_pos (by norm_num) (mul_pos (by norm_num) hM_pos)
  have hh1 : ∀ (k : ℕ) (hk : k + 1 < n),
      h * (conductance π u lam k / π ⟨k, Nat.lt_of_succ_lt hk⟩ +
        conductance π u lam k / π ⟨k + 1, hk⟩) ≤ 1 := by
    intro k hk
    let kf : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hterm_le :
        conductance π u lam k / π kf + conductance π u lam k / π ⟨k + 1, hk⟩ ≤ M := by
      have hsingle :
          conductance π u lam k / π kf + conductance π u lam k / π ⟨k + 1, hk⟩ ≤
            ∑ r : Fin n, if hr : r.1 + 1 < n then
              conductance π u lam r.1 / π r + conductance π u lam r.1 / π ⟨r.1 + 1, hr⟩ else 0 := by
        have := Finset.single_le_sum (f := fun r : Fin n => if hr : r.1 + 1 < n then
            conductance π u lam r.1 / π r + conductance π u lam r.1 / π ⟨r.1 + 1, hr⟩ else 0)
            (fun r _ => by
              by_cases hr : r.1 + 1 < n
              · rw [dif_pos hr]
                exact add_nonneg
                  (le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam hr) (hπ.1 r)))
                  (le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam hr) (hπ.1 ⟨r.1 + 1, hr⟩)))
              · rw [dif_neg hr])
            (Finset.mem_univ kf)
        simpa only [kf, dif_pos hk] using this
      have hμlast : 0 ≤ μ jlast := hμ_nn jlast
      dsimp only [M]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hterm_le (le_of_lt hh_pos)
    have h2M : h * M = 1 / 2 := by
      dsimp only [h]
      have h2M_ne : (2 : ℝ) * M ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hM_pos)
      apply mul_right_cancel₀ h2M_ne
      calc
        1 / (2 * M) * M * (2 * M) = (1 / (2 * M) * (2 * M)) * M := by ring
        _ = 1 * M := by rw [div_mul_cancel₀ _ h2M_ne]
        _ = 1 / 2 * (2 * M) := by ring
    linarith
  have hμ_lt_one : ∀ j : Fin n, h * μ j < 1 := by
    intro j
    have hj_le : j ≤ jlast := by change j.1 ≤ n - 1; have := j.2; omega
    have hμj : μ j ≤ μ jlast := hμ_mono.monotone hj_le
    have hμ_le_M : μ j ≤ M := by
      have hsum_nn : 0 ≤ ∑ k : Fin n, if hk : k.1 + 1 < n then
          conductance π u lam k.1 / π k + conductance π u lam k.1 / π ⟨k.1 + 1, hk⟩ else 0 := by
        refine Finset.sum_nonneg fun k _ => ?_
        by_cases hk : k.1 + 1 < n
        · rw [dif_pos hk]
          exact add_nonneg
            (le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam hk) (hπ.1 k)))
            (le_of_lt (div_pos (conductance_pos hπ hu_mono hu_mean hlam hk) (hπ.1 ⟨k.1 + 1, hk⟩)))
        · rw [dif_neg hk]
      dsimp only [M]; linarith
    have hmul := mul_le_mul_of_nonneg_left hμ_le_M (le_of_lt hh_pos)
    have h2M : h * M = 1 / 2 := by
      dsimp only [h]
      have h2M_ne : (2 : ℝ) * M ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hM_pos)
      apply mul_right_cancel₀ h2M_ne
      calc
        1 / (2 * M) * M * (2 * M) = (1 / (2 * M) * (2 * M)) * M := by ring
        _ = 1 * M := by rw [div_mul_cancel₀ _ h2M_ne]
        _ = 1 / 2 * (2 * M) := by ring
    linarith
  -- Step 4: action of P^t on ind m₀ and monotonicity of g = c j1 • e j1
  let P : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + h • B
  have hP_eig : ∀ (t : ℕ) (j : Fin n),
      (P ^ t).mulVec (e j) = fun i => (1 - h * μ j) ^ t * e j i := by
    intro t j
    induction t with
    | zero => funext i; simp [Matrix.one_mulVec]
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      have hsm : (fun i => (1 - h * μ j) ^ t * e j i) = ((1 - h * μ j) ^ t) • e j := rfl
      rw [hsm, Matrix.mulVec_smul]
      funext i
      simp only [P, B, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
                 Pi.smul_apply, Pi.add_apply, smul_eq_mul, he_eig j, pow_succ]
      ring
  have hPf : ∀ (t : ℕ) (i : Fin n),
      ((P ^ t).mulVec (ind m₀)) i = ∑ j : Fin n, c j * (1 - h * μ j) ^ t * e j i := by
    intro t i
    have h1 : (P ^ t).mulVec (ind m₀) = ∑ j : Fin n, c j • ((P ^ t).mulVec (e j)) := by
      rw [hc_eq]
      funext x
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hP_eig t]
    refine Finset.sum_congr rfl fun j _ => by ring
  let g : Fin n → ℝ := fun i => c j1 * e j1 i
  have hg_mono : Monotone g := by
    intro a b hab
    by_contra hlt
    have hgap : 0 < g a - g b := sub_pos.mpr (lt_of_not_ge hlt)
    have hlam1_pos : 0 < 1 - h * μ j1 := sub_pos.mpr (hμ_lt_one j1)
    -- Bound the tail sum for j ≥ 2 by choosing large t
    let tail : Finset (Fin n) := Finset.univ.filter fun j => 2 ≤ j.1
    have htail_bound :
        ∀ t : ℕ,
          g a - g b ≤
            ∑ j ∈ tail, |c j * (e j b - e j a)| * ((1 - h * μ j) / (1 - h * μ j1)) ^ t := by
      intro t
      have hmono_t := completionStep_pow_preserves_monotone hπ hu_mono hu_mean hlam
          (le_of_lt hh_pos) hh1 (hind_mono m₀) t hab
      change ((P ^ t).mulVec (ind m₀)) a ≤ ((P ^ t).mulVec (ind m₀)) b at hmono_t
      rw [hPf t a, hPf t b] at hmono_t
      have hsub :
          (∑ j : Fin n, c j * (1 - h * μ j) ^ t * (e j a - e j b)) ≤ 0 := by
        have heq :
            (∑ j : Fin n, c j * (1 - h * μ j) ^ t * (e j a - e j b)) =
              (∑ j : Fin n, c j * (1 - h * μ j) ^ t * e j a) -
                (∑ j : Fin n, c j * (1 - h * μ j) ^ t * e j b) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hsplit :
          (∑ j : Fin n, c j * (1 - h * μ j) ^ t * (e j a - e j b)) =
            (1 - h * μ j1) ^ t * (g a - g b) +
              ∑ j ∈ tail, c j * (1 - h * μ j) ^ t * (e j a - e j b) := by
        have h0term : c j0 * (1 - h * μ j0) ^ t * (e j0 a - e j0 b) = 0 := by
          rw [he0]; ring
        have hunion :
            (∑ j : Fin n, c j * (1 - h * μ j) ^ t * (e j a - e j b)) =
              (∑ j : Fin n, if j = j0 then c j * (1 - h * μ j) ^ t * (e j a - e j b) else 0) +
              (∑ j : Fin n, if j = j1 then c j * (1 - h * μ j) ^ t * (e j a - e j b) else 0) +
              (∑ j : Fin n, if 2 ≤ j.1 then c j * (1 - h * μ j) ^ t * (e j a - e j b) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h0 : j = j0
          · subst h0
            have h1 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
            have h2 : ¬(2 ≤ j0.1) := by simp [j0]
            simp [h1, h2]
          · by_cases h1 : j = j1
            · subst h1
              have h2 : ¬(2 ≤ j1.1) := by simp [j1]
              simp [h0, h2]
            · have h2 : 2 ≤ j.1 := by
                have hv0 : j.1 ≠ 0 := fun hv => h0 (Fin.ext hv)
                have hv1 : j.1 ≠ 1 := fun hv => h1 (Fin.ext hv)
                omega
              simp [h0, h1, h2]
        rw [hunion]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, h0term, zero_add]
        have htail_eq :
            (∑ j : Fin n, if 2 ≤ j.1 then c j * (1 - h * μ j) ^ t * (e j a - e j b) else 0) =
              ∑ j ∈ tail, c j * (1 - h * μ j) ^ t * (e j a - e j b) := by
          dsimp only [tail]; rw [Finset.sum_filter]
        rw [htail_eq]
        dsimp only [g]
        ring
      rw [hsplit] at hsub
      have hdiv_pos : 0 < (1 - h * μ j1) ^ t := pow_pos hlam1_pos t
      have hle_neg :
          (1 - h * μ j1) ^ t * (g a - g b) ≤
            ∑ j ∈ tail, |c j * (e j b - e j a)| * (1 - h * μ j) ^ t := by
        have h1 : (1 - h * μ j1) ^ t * (g a - g b) ≤
            ∑ j ∈ tail, c j * (1 - h * μ j) ^ t * (e j b - e j a) := by
          have hneg :
              -(∑ j ∈ tail, c j * (1 - h * μ j) ^ t * (e j a - e j b)) =
                ∑ j ∈ tail, c j * (1 - h * μ j) ^ t * (e j b - e j a) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        refine le_trans h1 (Finset.sum_le_sum fun j _ => ?_)
        have hnn : 0 ≤ (1 - h * μ j) ^ t := pow_nonneg (le_of_lt (sub_pos.mpr (hμ_lt_one j))) t
        have hrew : c j * (1 - h * μ j) ^ t * (e j b - e j a) =
            (c j * (e j b - e j a)) * (1 - h * μ j) ^ t := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hnn
      have hscaled :
          g a - g b ≤
            (∑ j ∈ tail, |c j * (e j b - e j a)| * (1 - h * μ j) ^ t) / (1 - h * μ j1) ^ t := by
        rw [le_div_iff₀ hdiv_pos, mul_comm]
        exact hle_neg
      refine le_trans hscaled ?_
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [div_pow, div_eq_mul_inv]
      have heq : |c j * (e j b - e j a)| * (1 - h * μ j) ^ t * ((1 - h * μ j1) ^ t)⁻¹ =
          |c j * (e j b - e j a)| * ((1 - h * μ j) ^ t * ((1 - h * μ j1) ^ t)⁻¹) := by ring
      rw [heq]
    -- Show the tail sum can be made < g a - g b
    by_cases htail_empty : tail = ∅
    · have h0 := htail_bound 0
      rw [htail_empty, Finset.sum_empty] at h0
      linarith
    · have htail_ne : tail.Nonempty := Finset.nonempty_iff_ne_empty.mpr htail_empty
      let j2 : Fin n := ⟨2, by
        obtain ⟨j, hj⟩ := htail_ne
        simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have := j.2; omega⟩
      set r := (1 - h * μ j2) / (1 - h * μ j1)
      have hr0 : 0 ≤ r := div_nonneg (le_of_lt (sub_pos.mpr (hμ_lt_one j2))) (le_of_lt hlam1_pos)
      have hr1 : r < 1 := by
        dsimp only [r]
        rw [div_lt_one hlam1_pos]
        have hlt12 : j1 < j2 := by change 1 < 2; omega
        have hμ12 : μ j1 < μ j2 := hμ_mono hlt12
        nlinarith
      set C := ∑ j ∈ tail, |c j * (e j b - e j a)|
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => abs_nonneg _
      have hC_pos : 0 < C + 1 := by linarith
      obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one_real hr0 hr1 (div_pos hgap hC_pos)
      have hbd := htail_bound t
      have hstep :
          (∑ j ∈ tail, |c j * (e j b - e j a)| * ((1 - h * μ j) / (1 - h * μ j1)) ^ t) ≤
            C * r ^ t := by
        dsimp only [C]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj2_le : j2 ≤ j := hj
        have hμ_le : μ j2 ≤ μ j := hμ_mono.monotone hj2_le
        have hrat_le : (1 - h * μ j) / (1 - h * μ j1) ≤ r := by
          dsimp only [r]
          exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hlam1_pos)
        have hrat_nn : 0 ≤ (1 - h * μ j) / (1 - h * μ j1) :=
          div_nonneg (le_of_lt (sub_pos.mpr (hμ_lt_one j))) (le_of_lt hlam1_pos)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrat_nn hrat_le t) (abs_nonneg _)
      have hlt_gap : C * r ^ t < g a - g b := by
        have h1 : C * r ^ t ≤ (C + 1) * r ^ t :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 t)
        have h2 : (C + 1) * r ^ t < (C + 1) * ((g a - g b) / (C + 1)) :=
          mul_lt_mul_of_pos_left ht hC_pos
        have hc : (C + 1) * ((g a - g b) / (C + 1)) = g a - g b := by
          rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hC_pos)]
        linarith
      linarith
  -- Step 5: g is nonzero, mean-zero, and monotone, so ⟨u, g⟩_π > 0, hence ⟨u, e₁⟩_π ≠ 0
  have hg_mean : ∑ i : Fin n, π i * g i = 0 := by
    have h01 : piInner π (e j0) (e j1) = 0 :=
      he_orth j0 j1 (by intro h; have := congrArg Fin.val h; simp [j0, j1] at this)
    have hrew : (∑ i : Fin n, π i * g i) = c j1 * piInner π (e j0) (e j1) := by
      unfold piInner
      rw [he0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [g]; ring
    rw [hrew, h01, mul_zero]
  have hg_ne : g ≠ 0 := by
    intro hg0
    have he1_zero : e j1 = 0 := by
      funext i
      have hi := congrFun hg0 i
      dsimp only [g, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hc1_ne
    have hpos := he_norm j1
    rw [he1_zero] at hpos
    unfold piNormSq piInner at hpos
    simp at hpos
  have hug_pos : 0 < piInner π u g :=
    piInner_strictMono_monotone_pos hπ hu_mono hu_mean hg_mono hg_mean hg_ne
  have hue1_ne : piInner π u (e j1) ≠ 0 := by
    have hrew : piInner π u g = c j1 * piInner π u (e j1) := by
      have hg_def : g = fun i => c j1 * e j1 i := rfl
      rw [hg_def, piInner_smul_right]
    intro h0
    rw [h0, mul_zero] at hrew
    linarith
  -- Step 6: symmetry of B forces λ = μ₁, and StrictMono μ gives λ < μ_j for j ≥ 2
  have hlam_eq : lam = μ j1 := by
    have h1 : dirichletForm π B (e j1) u = lam * piInner π u (e j1) := by
      unfold dirichletForm
      rw [hBu]
      have hneg : (fun i => -(-lam * u i)) = fun i => lam * u i := by funext i; ring
      rw [hneg, piInner_smul_right, piInner_comm]
    have h2 : dirichletForm π B u (e j1) = μ j1 * piInner π u (e j1) := by
      unfold dirichletForm
      dsimp only [B]
      rw [he_eig j1]
      have hneg : (fun i => -(-(μ j1) * e j1 i)) = fun i => μ j1 * e j1 i := by funext i; ring
      rw [hneg, piInner_smul_right]
    have hsym := dirichletForm_symm hBrev (e j1) u
    have hmul : (lam - μ j1) * piInner π u (e j1) = 0 := by
      calc
        (lam - μ j1) * piInner π u (e j1)
            = lam * piInner π u (e j1) - μ j1 * piInner π u (e j1) := by ring
        _ = 0 := by linarith
    have hsub : lam - μ j1 = 0 := (mul_eq_zero.mp hmul).resolve_right hue1_ne
    linarith
  refine ⟨hlam_eq, ?_⟩
  intro j hj
  rw [hlam_eq]
  have hlt : j1 < j := by change 1 < j.1; omega
  exact hμ_mono hlt

end LemmaGapIsMonotone

section TheoremClassPartIV

/-- **Theorem 9.1(iv):**
1. If `Q` is `π`-reversible with `Q u = -λ u`, then `⟨v, -Q v⟩_π ≤ ⟨v, -B v⟩_π` for all `v`
   (so `β(Q) ≤ γ*`), and no test at level `0 < α < 1/2` can have rejection probability `p`
   satisfying both `p ≤ α` and `1 - α ≤ p` (so `N*(Q, τ, α) = +∞`).
2. For any stationary generator `Q` with two-sided eigenpair `Q u = Q^♯ u = -λ u`, its
   additive reversible part `R = (1/2)(Q + Q^♯)` is `π`-reversible with `R u = -λ u` and
   `⟨v, -Q v⟩_π = ⟨v, -R v⟩_π ≤ ⟨v, -B v⟩_π` for every real `v`. -/
theorem theorem_class_part_iv {n : ℕ} {π u : Fin n → ℝ} {lam : ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hu_mono : StrictMono u) (hlam : 0 < lam) :
    (IsReversibleGenerator π Q → (Q.mulVec u = fun i => -lam * u i) →
      ∀ v : Fin n → ℝ, dirichletForm π Q v v ≤ dirichletForm π (completionGenerator π u lam) v v) ∧
    (∀ α p : ℝ, 0 < α → α < 1 / 2 → ¬(p ≤ α ∧ 1 - α ≤ p)) ∧
    (IsRowGenerator Q → IsStationary π Q →
      (Q.mulVec u = fun i => -lam * u i) →
      ((piAdjoint π Q).mulVec u = fun i => -lam * u i) →
      IsReversibleGenerator π ((1 / 2 : ℝ) • (Q + piAdjoint π Q)) ∧
      ∀ v : Fin n → ℝ,
        dirichletForm π Q v v = dirichletForm π ((1 / 2 : ℝ) • (Q + piAdjoint π Q)) v v ∧
        dirichletForm π Q v v ≤ dirichletForm π (completionGenerator π u lam) v v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hQrev hQu v
    have hstat : IsStationary π Q := isStationary_of_isReversible hQrev
    have hu_mean : ∑ i : Fin n, π i * u i = 0 := by
      have h0 := twoSided_u_orth_one hstat (ne_of_gt hlam) hQu
      unfold piInner at h0
      simpa only [mul_one] using h0
    exact ordered_completion_dirichlet_le hπ hu_mono hu_mean hlam hQrev hQu v
  · intro α p _ hα1 ⟨h1, h2⟩
    linarith
  · intro hQ hstat hQu hQadj
    refine ⟨normal_symmetrization_isReversible hπ hQ hstat, fun v => ?_⟩
    exact ⟨(normal_symmetrization_dirichlet_eq hπ v).symm,
      normal_symmetrization_dirichlet_le hπ hQ hstat hu_mono hlam hQu hQadj v⟩

end TheoremClassPartIV

end NonnormalObservationCost
