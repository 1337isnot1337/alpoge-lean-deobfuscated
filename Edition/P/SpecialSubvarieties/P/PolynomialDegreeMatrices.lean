/- Reading edition
Develops closure of polynomially bounded functions and matrices under sums, products and
transposes, showing a quadratic form composed with an affine map has degree two and
defines polynomial zero loci.
-/

import P.SpecialSubvarieties.R.RecordCountingImplicationSchemes
import P.MixedShimura.R.RankConditionPolynomialEquations
import P.PureShimura.C.ComplexStructureProjectors
import P.PureShimura.D.DomainCayleySurjectivity

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.C.Setup7
open Matrix MvPolynomial PureShimura2 PureShimura2.LinearGroup.isChartPlace MixedShimura3 MixedShimura3.N MixedShimura3.MixedDatum
open Siegel2 (CoordinateFamily SymplecticIndex)

section
variable {σ m : Type} {a b : ℕ}
def IsPolynomialExpressible (k : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ k ∧ ∀ w, eval w P = f w
def adjointProjector (k : ℕ) (M : (σ → ℂ) → Matrix m m ℂ) : Prop := ∀ i j, IsPolynomialExpressible k (M · i j)
variable {f f' : (σ → ℂ) → ℂ} {M N : (σ → ℂ) → Matrix m m ℂ}
theorem IsPolynomialExpressible.c (c : ℂ) : IsPolynomialExpressible a fun _ : σ → ℂ => c := ⟨C c, (totalDegree_C c).trans_le a.zero_le, fun _ => eval_C _⟩
theorem IsPolynomialExpressible.x (j : σ) : IsPolynomialExpressible 1 fun w => w j := ⟨MvPolynomial.X j, (totalDegree_X j).le, fun _ => eval_X _⟩
theorem IsPolynomialExpressible.up (h : IsPolynomialExpressible a f) (l : a ≤ b) : IsPolynomialExpressible b f := h.imp fun _ u => ⟨u.1.trans l, u.2⟩
theorem IsPolynomialExpressible.add (h : IsPolynomialExpressible a f) (k : IsPolynomialExpressible a f') : IsPolynomialExpressible a fun w => f w + f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), fun w => by rw [map_add, e, e']⟩
theorem IsPolynomialExpressible.mul (h : IsPolynomialExpressible a f) (k : IsPolynomialExpressible b f') : IsPolynomialExpressible (a + b) fun w => f w * f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p q), fun w => by rw [map_mul, e, e']⟩
theorem IsPolynomialExpressible.sum2 {ι : Type} [Fintype ι] {g : ι → (σ → ℂ) → ℂ} (h : ∀ i, IsPolynomialExpressible a (g i)) : IsPolynomialExpressible a fun w => ∑ i, g i w := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun w => by simp only [map_sum, e]⟩
theorem IsPolynomialExpressible.ratio_scalar_descends [Fintype σ] (φ : (σ → ℂ) →ₗ[ℂ] ℂ) : IsPolynomialExpressible 1 φ := by
  classical
  exact (IsPolynomialExpressible.sum2 fun j => (IsPolynomialExpressible.x j).mul (IsPolynomialExpressible.c (a := 0) (φ fun k => if j = k then 1 else 0))).imp fun _ u =>
    ⟨u.1, fun w => (u.2 w).trans (φ.pi_apply_eq_sum_univ w).symm⟩
theorem adjointProjector.c (A : Matrix m m ℂ) : adjointProjector 0 fun _ : σ → ℂ => A := fun _ _ => IsPolynomialExpressible.c _
theorem adjointProjector.t (h : adjointProjector a M) : adjointProjector a fun w => (M w)ᵀ := fun i j => h j i
theorem adjointProjector.mul [Fintype m] (h : adjointProjector a M) (k : adjointProjector b N) : adjointProjector (a + b) fun w => M w * N w := fun i j => IsPolynomialExpressible.sum2 fun l => (h i l).mul (k l j)
variable {D : Datum2}
theorem quadratic_form_affine_degree_two [Fintype σ] (Z : (σ → ℂ) →ₗ[ℂ] Vec2 D.n ℂ) (z : Vec2 D.n ℂ) : adjointProjector 2 fun w => D.e2 (Z w - z) := by
  have h : adjointProjector 1 fun w => PureShimura2.ad D.L ℂ (Z w - z) := fun i j => ((IsPolynomialExpressible.ratio_scalar_descends (entryLinearMap ℂ ℂ i j ∘ₗ negStep.adLinear D.L ℂ ∘ₗ Z)).add
    (IsPolynomialExpressible.c (PureShimura2.ad D.L ℂ (-z) i j))).imp fun _ u => ⟨u.1, fun w => (u.2 w).trans (by beta_reduce; rw [sub_eq_add_neg, negStep.ad_add]; rfl)⟩
  simp only [Datum2.e2, sq]
  exact fun i j => ((IsPolynomialExpressible.c _).add ((h i j).up one_le_two)).add ((IsPolynomialExpressible.c (a := 0) 2⁻¹).mul (h.mul h i j))
theorem exists_polynomial_equations {M : (σ → ℂ) → SquareMatrix D.n ℂ} (z : Vec2 D.n ℝ) (h : adjointProjector a M) : ∃ (ι : Type) (Q : ι → MvPolynomial σ ℂ), (∀ l, (Q l).totalDegree ≤ a) ∧
    ∀ w, (∀ l, eval w (Q l) = 0) ↔ D.PreservesPeriodFlag (M w) z := by
  choose P p e using ((adjointProjector.c (D.pm z)).mul h).mul (adjointProjector.c (1 - D.pm z))
  choose P' p' e' using ((adjointProjector.c (1 - D.bracket2 z)).mul h).mul (adjointProjector.c (D.bracket2 z))
  refine ⟨Fin D.n × Fin D.n ⊕ Fin D.n × Fin D.n, Sum.elim (fun q => P q.1 q.2) fun q => P' q.1 q.2,
    Sum.rec (fun q => (p _ _).trans (by omega)) fun q => (p' _ _).trans (by omega), fun w => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, e, e']
  exact and_congr Matrix.ext_iff Matrix.ext_iff
end

theorem rel : BoundedSeminormKernelGenerators := fun g r B μ => by
  have hBranchL := PureShimura2.L.domain_automorphism_properties3
  obtain ⟨ι, R, d, hR⟩ := MixedShimura2.SymmetricOrbitExtensions.exists_rank_equations_with_tangent (g + r) μ.1 μ.2 (SymplecticIndex (g + r) × SymplecticIndex (g + r))
  obtain ⟨n, ν⟩ := nu2 B.sum_single_mul_eq
  obtain ⟨τ₀, t₀, -⟩ := B.sum_single_mul_eq.2.2.2.2.1.2.2 (PureShimura2.N.HeightCounting.hyPos (D := B.IsDirectSumDecomposition))
  have hyPos := PureShimura2.N.HeightCounting.hyPos (D := B.D)
  let T : (LayeredIndex B r ⊕ MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ) →ₗ[ℂ] CoordinateFamily (g + r) :=
    ⟨⟨fun w => of fun i j => w (.inr (.inl (i, j))), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Z := concatLinear ℂ B.e ∘ₗ (n ∘ₗ truncationLinear ∘ₗ T).prod (LinearMap.funLeft ℂ ℂ fun i => Sum.inr (Sum.inr i))
  have p := quadratic_form_affine_degree_two Z (hJT B.e (n τ₀) 0)
  have p' : adjointProjector 1 fun w : LayeredIndex B r ⊕ MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ => lowerBlock fun e => w (.inl e) := fun i j => IsPolynomialExpressible.x (Sum.inl (Sum.inr (i, j)))
  obtain ⟨ι', Q, q, hQ⟩ := exists_polynomial_equations (hJT B.e (B.π τ₀) B.D.y₀) (((((adjointProjector.c (killingMatrix2 B.E.L ℂ)⁻¹).mul p.t).mul (adjointProjector.c (killingMatrix2 B.E.L ℂ))).mul p').mul p)
  refine ⟨ι ⊕ ι', Sum.elim (fun l => rename (Sum.map Sum.inl Sum.inl) (R l)) Q, Sum.rec (fun l => (totalDegree_rename_le _ _).trans
    ((d l).trans (by omega))) fun l => (q l).trans (by omega), fun v x m => Sum.forall.trans (and_congr
      (Iff.trans (forall_congr' fun l => ?_) (hR (fun e => v (.inl e)) x.1).1) ((hQ _).trans ?_))⟩
  · rw [Sum.elim_inl, eval_rename]
    exact Eq.congr_left (congrArg (eval · (R l)) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  have c := ((PureShimura2.L.bounded_frobenius_prime_holds B.D).1 _ hyPos).2 _ m.2
  have e : B.E.e2 (Z (Sum.elim v (lexKey x)) - hJT B.e (n τ₀) 0) =
      scaledBoxBudget ℂ B.e (B.IsDirectSumDecomposition.e2 (n (MixedShimura2.tau2 x.1 - τ₀)), B.D.e2 (B.D.co B.D.y₀ x.2)) := by
    rw [← e2_concat B.levelPowerOperator_prod, map_sub, ← sub_zero (B.D.co _ _), ← concat_sub]
    rfl
  have a := blockProduct_isAutomorphism B.levelPowerOperator_prod ((hBranchL _).1 _ (ν.nil (MixedShimura2.tau2 x.1 - τ₀))) ((hBranchL _).1 _ (((hBranchL _).2.2 _ hyPos).2.1 _ c.1))
  have t := (((hBranchL _).2.2 _ ((concat_mem_domain_iff B.levelPowerOperator_prod _ _).2 ⟨ν.mem _ t₀, hyPos⟩)).2.2.2 _ _ a (blockProduct_movesTo B.levelPowerOperator_prod (ν.tr _ t₀ _ m.1.2) c.2.1)).2.2 (lowerBlock v)
  rw [inv_eq_right_inv (PureShimura2.N.HolomorphicSliceChart.mul_adjoint_eq_one a), ← e] at t
  exact t.symm

end ShimuraComponentBounds.C.Setup7
