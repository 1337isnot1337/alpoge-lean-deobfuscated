/- Reading edition
Shows algebraic coordinates lie in a finite extension and, combining rational image and
height bounds, builds coordinate matchings giving every zero-dimensional special set a
finite field degree witness.
-/

import P.PureShimura.B.BoundedDuplicationPartnerBounds
import P.PureShimura.A.AlgebraicRatioEmbeddingStatement
import P.PureShimura.I.IndependentSectionsAtSpecialPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Set PureShimura2.HasLocalProductExpansion
open Siegel2 (NonzeroScalarProportional)

theorem exists_finite_extension_containing_algebraic {ι : Type} [Finite ι] (K : Subfield ℂ) {x : ι → ℂ} (a : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ ∀ i, x i ∈ E :=
  ⟨IntermediateField.adjoin K (range x), IntermediateField.finiteDimensional_adjoin
    (forall_mem_range.2 fun i => ((a i).tower_top K).isIntegral), fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
theorem exists_code_for_zero_dim_special (v : Environment) (formChar : HasFrameModularForms) (hHeightBound46 : RationalImageAndCanonicalHeightBound) (D : Datum2) {Γ} {M : ℕ} (ar : IsArithmeticSubgroup D.L D.y₀ Γ) (M0 : 0 < M) (le : D.level2 M ≤ Γ) :
    ∃ c : SeparatingForms D.L D.y₀ Γ, ∀ S, IsSpecialSet D.L D.y₀ Γ S → dim D.L D.y₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.IsDefinedOverDegree ∅ d J := by
  have h := grading_rep v ar
  obtain ⟨r, k, u, c, b, a⟩ := hHeightBound46 D Γ M M0 le h.g1
  obtain ⟨B, -, d2, d3⟩ := formChar D
  choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.hFinMod i).1.1 (c.hFinMod i).2 (b i)
  have q : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → NonzeroScalarProportional (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
    ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
  have z : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
    e ▸ smul_ne_zero s0 (c.ne y t.1)
  refine ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (z y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (orthogonal_trans (q x F t)
    (orthogonal_trans (proportional_of_cross_products_eq (z x F t) (z y G t') m) (orthogonal_symm (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩,
    fun T i d y j => ?_⟩
  unfold dim chains2 Subvariety2 at d
  rw [h.e] at d
  have w := Siegel4.FiniteIndexZilberPink.subset_of_closed3 ((h.snd v).1 T i).1 j
  obtain ⟨E, e1, e2⟩ := exists_finite_extension_containing_algebraic (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)) fun p : Fin r × Fin r =>
    a y (((v.hSpecialDensity D).2.1 y w).2 (Nat.le_zero.1 ((h.height_le_dim_of_special v i j).trans_eq d))) p.1 p.2
  refine ⟨_, w, E, e1, le_rfl, fun F t i j => ?_⟩
  obtain ⟨s, s0, e⟩ := q y F t
  change f i F / f j F ∈ E
  rw [show f i F = s * u y i from congrFun e i, show f j F = s * u y j from congrFun e j, mul_div_mul_left _ _ s0]
  exact e2 (i, j)
theorem zero_dim_special_coding (v : Environment) (formChar : HasFrameModularForms) (hHeightBound46 : RationalImageAndCanonicalHeightBound) : QuotientClosure := fun n L J _ M m ar M0 le =>
  exists_code_for_zero_dim_special v formChar hHeightBound46 ⟨n, L, J, m⟩ ar M0 fun γ g => let t := ((v.lv _ M).1 γ).1 g; le γ t.1 t.2

end PureShimura2.FiniteCoords
