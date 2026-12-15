/- Reading edition
Defines asymptotic subfamilies of polynomially bounded size with append and sigma
constructions, and a reduction relation between matrix families that is reflexive,
transitive with additive loss, and closed under sums, products and concatenation.
-/

module

public import P.Auxiliary.U.UltrafilterScaleAndExponentialBounds
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ConeMatrices
open ArithmeticModel SubmoduleModel.Sub Matrix

structure SubFamily (A : ArithmeticModel) (σ : UltrafilterScale) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.Generated (S J)
  hCardBound4 : UniformlyBounded σ fun J => Fintype.card (ι J)
attribute [instance] SubFamily.fin

variable {A : ArithmeticModel} {σ : UltrafilterScale} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace SubFamily
abbrev MatrixFamily (X : SubFamily A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem growth_card_sum (X Y : SubFamily A σ) : UniformlyBounded σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.hCardBound4.add Y.hCardBound4
theorem growth_card_sigma (X : κ → SubFamily A σ) : UniformlyBounded σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using UniformlyBounded.sum2 Finset.univ fun i => (X i).hCardBound4
@[reducible] def top (A : ArithmeticModel) (σ : UltrafilterScale) (ρ : Type) [Fintype ρ] : SubFamily A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => generated_top, cube_bounded_const σ _⟩
@[reducible] def append2 (X Y : SubFamily A σ) : SubFamily A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => blockSum2 (X.S J) (Y.S J),
    fun J => generated_direct_sum (X.word J) (Y.word J), growth_card_sum X Y⟩
@[reducible] def sigma2 (X : κ → SubFamily A σ) : SubFamily A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).comap2 (selectionMatrix ℚ (Sigma.mk i)),
    fun J => generated_iInf fun i => generated_comap _ ((X i).word J), growth_card_sigma X⟩

theorem mem_sigma_iff2 {X : κ → SubFamily A σ} {J : ℕ} {x} :
    x ∈ ((sigma2 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  let S i : A.M.Sub (Σ i, (X i).ι J) := ((X i).S J).comap2 (selectionMatrix ℚ (Sigma.mk i))
  suffices x ∈ (⨅ i, S i).1 ↔ ∀ i, x ∈ (S i).1 by simpa [S, SubmoduleModel.Sub.mem_comap2, arithmeticAction_selection_apply]
  exact ⟨fun h i => SubmoduleModel.Sub.le_iff_pointwise.1 (iInf_le S i) h, fun h => SubmoduleModel.Sub.le_iff_pointwise.1
    (le_iInf fun i => iInf_le (fun i => (S i).1) i :
      (show A.M.Sub _ from ⟨_, A.M.toSubmoduleModel.iInf_mem fun i => (S i).2⟩) ≤ _)
      ((Submodule.mem_iInf _).2 h)⟩
end SubFamily

def sigmaMatrices {X : κ → SubFamily A σ} (t : ∀ i, (X i).MatrixFamily ρ) : (SubFamily.sigma2 X).MatrixFamily ρ :=
  fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem action_sigma_matrix {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ)
    (x : (Σ i, ι i) → A.M.W) :
    act2 A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x =
      ∑ i, act2 A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext k; simp [arithmeticAction_apply, Fintype.sum_sigma]
omit [Fintype ρ] in
theorem action_sigmaMatrices {X : κ → SubFamily A σ} (t : ∀ i, (X i).MatrixFamily ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    act2 A.M.W (sigmaMatrices t J) x = ∑ i, act2 A.M.W (t i J) fun a => x ⟨i, a⟩ :=
  action_sigma_matrix (fun i => t i J) x
open Classical in
def scalarMatrix (σ : UltrafilterScale) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := rationalExp (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem scalarMatrix_apply (φ : ℝ) (J : ℕ) (k j : ρ) :
    scalarMatrix σ ρ φ J k j = if k = j then rationalExp (σ.u J) (-φ) else 0 := by
  simp [scalarMatrix, one_apply]
theorem action_scalarMatrix (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) :
    act2 A.M.W (scalarMatrix σ ρ φ J) x = rationalExp (σ.u J) (-φ) • x := by
  classical
  rw [scalarMatrix, arithmeticAction_smul_apply, arithmeticAction_one_apply]
def reducesTo (a : ℝ) (X' : SubFamily A σ) (t' : X'.MatrixFamily ρ) (X : SubFamily A σ) (t : X.MatrixFamily ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, MatrixExpBound σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    act2 A.M.W (g J) x ∈ (X.S J).1 ∧ act2 A.M.W (t' J) x = act2 A.M.W (t J) (act2 A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : SubFamily A σ} {t : X.MatrixFamily ρ} {t' : X'.MatrixFamily ρ} {t'' : X''.MatrixFamily ρ}
  {s : Y.MatrixFamily ρ}

theorem reducesTo.of_reindex (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ act2 A.M.W (t' J) x = act2 A.M.W (t J) (x ∘ f J)) :
    reducesTo 0 X' t' X t :=
  ⟨fun J => selectionMatrix ℚ (f J), matrix_exp_bound_selection f, .of_forall fun J x hx => by
    simpa only [arithmeticAction_selection_apply] using h J x hx⟩
theorem reducesTo.of_eq2 {t t' : X.MatrixFamily ρ} (h : ∀ J, t' J = t J) : reducesTo 0 X t' X t :=
  reducesTo.of_reindex (fun _ => id) fun J x hx => ⟨hx, by rw [h]; rfl⟩
theorem reducesTo.refl2 (X : SubFamily A σ) (t : X.MatrixFamily ρ) : reducesTo 0 X t X t := reducesTo.of_eq2 fun _ => rfl
theorem reducesTo.mono (h : reducesTo a X' t' X t) (le : a ≤ b) : reducesTo b X' t' X t :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg.mono le, e⟩
theorem reducesTo.trans' (h' : reducesTo a X'' t'' X' t') (h : reducesTo b X' t' X t) : reducesTo (a + b) X'' t'' X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, (MatrixExpBound.mul X'.hCardBound4 hg hg').mono (add_comm b a).le, ?_⟩
  filter_upwards [e', e] with J h₁ h₂ x hx
  simp only [arithmeticAction_mul_apply]
  exact ⟨(h₂ _ (h₁ x hx).1).1, (h₁ x hx).2.trans (h₂ _ (h₁ x hx).1).2⟩
theorem reducesTo.trans (h' : reducesTo a X'' t'' X' t') (h : reducesTo 0 X' t' X t) : reducesTo a X'' t'' X t := by
  simpa using h'.trans' h
theorem reducesTo.topPath : reducesTo a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrix_exp_bound_zero, .of_forall fun J x _ => by
    simp only [arithmeticAction_zero_apply, map_zero, and_true]; exact zero_mem _⟩
theorem reducesTo.add {t₁ t₂ : X'.MatrixFamily ρ} (h₁ : reducesTo a X' t₁ X t) (h₂ : reducesTo a X' t₂ X t) :
    reducesTo a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨_, hg₁.add hg₂, ?_⟩
  filter_upwards [e₁, e₂] with J h₁ h₂ x hx
  simp only [arithmeticAction_add_apply, map_add, (h₁ x hx).2, (h₂ x hx).2, and_true]
  exact add_mem (h₁ x hx).1 (h₂ x hx).1
theorem reducesTo.sum2 {I : Type} (s : Finset I) {t' : I → X'.MatrixFamily ρ} (h : ∀ i, reducesTo a X' (t' i) X t) :
    reducesTo a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact reducesTo.topPath
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
theorem reducesTo.of_scalar {t t' : X.MatrixFamily ρ} {c : ℕ → ℚ} (hc : ScalarExpBound σ a c) (h : ∀ J, t' J = c J • t J) :
    reducesTo a X t' X t := by
  refine ⟨_, (MatrixExpBound.smul hc (matrix_exp_bound_selection fun J => @id (X.ι J))).mono (add_zero a).le,
    .of_forall fun J x hx => ?_⟩
  simp only [arithmeticAction_smul_apply, arithmeticAction_selection_apply, h J, map_smul, Function.comp_id, and_true]
  exact Submodule.smul_mem _ _ hx
theorem reducesTo.mul [Fintype ρ] (h : reducesTo a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    reducesTo a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [arithmeticAction_mul_apply, (h x hx).2]⟩⟩
theorem reducesTo.smul (h : reducesTo a X' t' X t) (c : ℕ → ℚ) :
    reducesTo a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [arithmeticAction_smul_apply, (h x hx).2]⟩⟩
theorem reducesTo.append2 (h' : reducesTo a X' t' X t) (h'' : reducesTo a X'' t'' X t) :
    reducesTo a (X'.append2 X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g'', hGMemb, e''⟩ := h''
  refine ⟨_, hg'.from_cols hGMemb, ?_⟩
  filter_upwards [e', e''] with J h₁ h₂ x hx
  obtain ⟨m₁, q₁⟩ := h₁ _ (SubmoduleModel.Sub.mem_prod2.1 hx).1
  obtain ⟨m₂, q₂⟩ := h₂ _ (SubmoduleModel.Sub.mem_prod2.1 hx).2
  simp only [arithmeticAction_fromCols, q₁, q₂, map_add, and_true]
  exact add_mem m₁ m₂
theorem reducesTo.sigma2 {X' : κ → SubFamily A σ} {t' : ∀ i, (X' i).MatrixFamily ρ} (h : ∀ i, reducesTo a (X' i) (t' i) X t) :
    reducesTo a (SubFamily.sigma2 X') (sigmaMatrices t') X t := by
  choose g hg e using h
  refine ⟨_, MatrixExpBound.sigma2 hg, ?_⟩
  filter_upwards [eventually_all.2 e] with J hIndexJ x hx
  have hx := SubFamily.mem_sigma_iff2.1 hx
  rw [action_sigma_matrix (fun i => g i J), action_sigmaMatrices, map_sum]
  exact ⟨Submodule.sum_mem _ fun i _ => (hIndexJ i _ (hx i)).1,
    Finset.sum_congr rfl fun i _ => (hIndexJ i _ (hx i)).2⟩
theorem reducesTo.restrict_left (X Y : SubFamily A σ) (t : X.MatrixFamily ρ) (s : Y.MatrixFamily ρ) :
    reducesTo 0 X t (X.append2 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (matrix_exp_bound_selection fun J => @Sum.inl (X.ι J) (Y.ι J)).transpose2, .of_forall fun J x hx =>
    ⟨SubmoduleModel.Sub.mem_prod2.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [arithmeticAction_fromCols, arithmeticAction_apply, selectionMatrix, hx, ← Pi.zero_def]
theorem reducesTo.inr2 (X Y : SubFamily A σ) (t : X.MatrixFamily ρ) (s : Y.MatrixFamily ρ) :
    reducesTo 0 Y s (X.append2 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (matrix_exp_bound_selection fun J => @Sum.inr (X.ι J) (Y.ι J)).transpose2, .of_forall fun J x hx =>
    ⟨SubmoduleModel.Sub.mem_prod2.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [arithmeticAction_fromCols, arithmeticAction_apply, selectionMatrix, hx, ← Pi.zero_def]
theorem reducesTo.genericFiberProjection (X : κ → SubFamily A σ) (t : ∀ i, (X i).MatrixFamily ρ) (i : κ) :
    reducesTo 0 (X i) (t i) (SubFamily.sigma2 X) (sigmaMatrices t) := by
  classical
  refine ⟨_, (matrix_exp_bound_selection fun J => @Sigma.mk κ (fun j => (X j).ι J) i).transpose2,
    .of_forall fun J x hx => ⟨SubFamily.mem_sigma_iff2.2 fun j => ?_, ?_⟩⟩
  · by_cases hj : j = i
    · subst hj; simpa [arithmeticAction_apply, selectionMatrix] using hx
    · simp [arithmeticAction_apply, selectionMatrix, hj, ← Pi.zero_def]
  · rw [action_sigmaMatrices, Finset.sum_eq_single i (fun j _ hj => by simp [arithmeticAction_apply, selectionMatrix, hj, ← Pi.zero_def])
      (by simp)]
    simp [arithmeticAction_apply, selectionMatrix]
end Calculus

end ConeMatrices
end AuxiliaryTheory
