/- Reading edition
Defines sequences of subobjects with controlled cardinality growth, their sums and sigma
combinations, and an asymptotic reduction relation between matrix families, proving
closure under sums, scaling, products, composition and inclusions.
-/

module

public import P.Auxiliary.U.UltrafilterExponentialGrowthBounds
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace AsymptoticFamilies
open ArithmeticModel SubmoduleModel.Sub Matrix

structure SubFamily (A : ArithmeticModel) (σ : UltrafilterScale) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.Generated (S J)
  rank_bound_fin : UniformlyBounded σ fun J => Fintype.card (ι J)
attribute [instance] SubFamily.fin

variable {A : ArithmeticModel} {σ : UltrafilterScale} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace SubFamily
abbrev MatrixFamily (X : SubFamily A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem growth_card_sum (X Y : SubFamily A σ) : UniformlyBounded σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.rank_bound_fin.add Y.rank_bound_fin
theorem growth_card_sigma (X : κ → SubFamily A σ) : UniformlyBounded σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using UniformlyBounded.sum2 Finset.univ fun i => (X i).rank_bound_fin

@[reducible] def top (A : ArithmeticModel) (σ : UltrafilterScale) (ρ : Type) [Fintype ρ] : SubFamily A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => generated_top, cube_bounded_const σ _⟩
@[reducible] def append2 (X Y : SubFamily A σ) : SubFamily A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => blockSum2 (X.S J) (Y.S J), fun J => generated_direct_sum (X.word J) (Y.word J), growth_card_sum X Y⟩
@[reducible] def sigma2 (X : κ → SubFamily A σ) : SubFamily A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).comap2 (selectionMatrix ℚ (Sigma.mk i)),
    fun J => generated_iInf fun i => generated_comap _ ((X i).word J), growth_card_sigma X⟩

theorem mem_sigma_iff2 {X : κ → SubFamily A σ} {J : ℕ} {x} :
    x ∈ ((sigma2 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (mem_finset_inf (M := A.M.toSubmoduleModel)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact mem_comap_reindex
end SubFamily

def sigmaMatrices {X : κ → SubFamily A σ} (t : ∀ i, (X i).MatrixFamily ρ) : (SubFamily.sigma2 X).MatrixFamily ρ := fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem action_sigma_matrix {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    act2 A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, act2 A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [arithmeticAction_apply, Finset.sum_apply, Fintype.sum_sigma, of_apply]

omit [Fintype ρ] in
theorem action_sigmaMatrices {X : κ → SubFamily A σ} (t : ∀ i, (X i).MatrixFamily ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    act2 A.M.W (sigmaMatrices t J) x = ∑ i, act2 A.M.W (t i J) fun a => x ⟨i, a⟩ := action_sigma_matrix (fun i => t i J) x

open Classical in
def scalarMatrix (σ : UltrafilterScale) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := rationalExp (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem scalarMatrix_apply (φ : ℝ) (J : ℕ) (k j : ρ) : scalarMatrix σ ρ φ J k j = if k = j then rationalExp (σ.u J) (-φ) else 0 := by
  simp [scalarMatrix, one_apply]

theorem action_scalarMatrix (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : act2 A.M.W (scalarMatrix σ ρ φ J) x = rationalExp (σ.u J) (-φ) • x := by
  classical
  rw [scalarMatrix, arithmeticAction_smul_apply, arithmeticAction_one_apply]

def reducesTo (a : ℝ) (X' : SubFamily A σ) (t' : X'.MatrixFamily ρ) (X : SubFamily A σ) (t : X.MatrixFamily ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, MatrixExpBound σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    act2 A.M.W (g J) x ∈ (X.S J).1 ∧ act2 A.M.W (t' J) x = act2 A.M.W (t J) (act2 A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : SubFamily A σ} {t : X.MatrixFamily ρ} {t' : X'.MatrixFamily ρ} {t'' : X''.MatrixFamily ρ} {s : Y.MatrixFamily ρ}

theorem reducesTo.of_reindex (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ act2 A.M.W (t' J) x = act2 A.M.W (t J) (x ∘ f J)) : reducesTo 0 X' t' X t :=
  ⟨_, matrix_exp_bound_selection f, .of_forall fun J x hx => by simpa only [arithmeticAction_selection_apply] using h J x hx⟩

theorem reducesTo.of_eq2 {t t' : X.MatrixFamily ρ} (h : ∀ J, t' J = t J) : reducesTo 0 X t' X t :=
  .of_reindex (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩

theorem reducesTo.refl2 (X : SubFamily A σ) (t : X.MatrixFamily ρ) : reducesTo 0 X t X t := .of_eq2 fun _ => rfl

theorem reducesTo.mono (h : reducesTo a X' t' X t) (le : a ≤ b) : reducesTo b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩

theorem reducesTo.trans' (h' : reducesTo a X'' t'' X' t') (h : reducesTo b X' t' X t) : reducesTo (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.rank_bound_fin n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [arithmeticAction_mul_apply, e']
  exact h _ m'

theorem reducesTo.trans (h' : reducesTo a X'' t'' X' t') (h : reducesTo 0 X' t' X t) : reducesTo a X'' t'' X t :=
  add_zero a ▸ h'.trans' h

theorem reducesTo.topPath : reducesTo a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrix_exp_bound_zero, .of_forall fun J x _ => by simp⟩

theorem reducesTo.add {t₁ t₂ : X'.MatrixFamily ρ} (h₁ : reducesTo a X' t₁ X t) (h₂ : reducesTo a X' t₂ X t) :
    reducesTo a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [arithmeticAction_add_apply, arithmeticAction_add_apply, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩

theorem reducesTo.sum2 {I : Type} (s : Finset I) {t' : I → X'.MatrixFamily ρ} (h : ∀ i, reducesTo a X' (t' i) X t) :
    reducesTo a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using reducesTo.topPath
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem reducesTo.of_scalar {t t' : X.MatrixFamily ρ} {c : ℕ → ℚ} (hc : ScalarExpBound σ a c) (h : ∀ J, t' J = c J • t J) :
    reducesTo a X t' X t := by
  refine ⟨_, add_zero a ▸ (matrix_exp_bound_selection fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, arithmeticAction_smul_apply, arithmeticAction_smul_apply, arithmeticAction_selection_apply, _root_.map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩

theorem reducesTo.mul [Fintype ρ] (h : reducesTo a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    reducesTo a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hIndexJ x hx => ⟨(hIndexJ x hx).1, by rw [arithmeticAction_mul_apply, arithmeticAction_mul_apply, (hIndexJ x hx).2]⟩⟩

theorem reducesTo.smul (h : reducesTo a X' t' X t) (c : ℕ → ℚ) : reducesTo a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hIndexJ x hx => ⟨(hIndexJ x hx).1, by rw [arithmeticAction_smul_apply, arithmeticAction_smul_apply, (hIndexJ x hx).2]⟩⟩

theorem reducesTo.append2 (h' : reducesTo a X' t' X t) (h'' : reducesTo a X'' t'' X t) :
    reducesTo a (X'.append2 X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.from_cols n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := mem_prod2.1 hx
  rw [arithmeticAction_fromCols, arithmeticAction_fromCols, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩

theorem reducesTo.sigma2 {X' : κ → SubFamily A σ} {t' : ∀ i, (X' i).MatrixFamily ρ} (h : ∀ i, reducesTo a (X' i) (t' i) X t) :
    reducesTo a (SubFamily.sigma2 X') (sigmaMatrices t') X t := by
  choose g n h using h
  refine ⟨_, MatrixExpBound.sigma2 n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [action_sigmaMatrices, action_sigma_matrix fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (SubFamily.mem_sigma_iff2.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (SubFamily.mem_sigma_iff2.1 hx i)).2⟩

theorem reducesTo.inl2 (X Y : SubFamily A σ) (t : X.MatrixFamily ρ) (s : Y.MatrixFamily ρ) :
    reducesTo 0 X t (X.append2 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (matrix_exp_bound_selection fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).transpose2, .of_forall fun J x hx => ?_⟩
  have e : act2 A.M.W (selectionMatrix ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [arithmeticAction_apply, selectionMatrix]
  rw [e, arithmeticAction_fromCols]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩

theorem reducesTo.inr2 (X Y : SubFamily A σ) (t : X.MatrixFamily ρ) (s : Y.MatrixFamily ρ) :
    reducesTo 0 Y s (X.append2 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (matrix_exp_bound_selection fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).transpose2, .of_forall fun J x hx => ?_⟩
  have e : act2 A.M.W (selectionMatrix ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [arithmeticAction_apply, selectionMatrix]
  rw [e, arithmeticAction_fromCols]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩

theorem reducesTo.genericFiberProjection (X : κ → SubFamily A σ) (t : ∀ i, (X i).MatrixFamily ρ) (i : κ) : reducesTo 0 (X i) (t i) (SubFamily.sigma2 X) (sigmaMatrices t) := by
  classical
  refine ⟨_, (matrix_exp_bound_selection fun J => Sigma.mk (β := fun i => (X i).ι J) i).transpose2, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => act2 A.M.W (selectionMatrix ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [arithmeticAction_apply, selectionMatrix]
    · simp [arithmeticAction_apply, selectionMatrix, h]
  rw [action_sigmaMatrices, SubFamily.mem_sigma_iff2]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus

end AsymptoticFamilies
end AuxiliaryTheory
