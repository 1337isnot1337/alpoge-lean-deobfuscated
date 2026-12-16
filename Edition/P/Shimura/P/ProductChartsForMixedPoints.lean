/- Reading edition
Shows that block products of automorphisms and translation relations behave componentwise,
builds linear coordinate projections, and combines period charts with domain charts into
height data for mixed points.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.Shimura.S.SiegelPolynomialWeightBounds
import P.Shimura.D.DefinabilityAndParametrizedCharts
import P.PureShimura.P.ProductDatumBlockConstructions

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.N
open Matrix Complex Filter Topology PureShimura2 PureShimura2.N PureShimura2.N.ComplexStructureProjections PureShimura2.LinearGroup.isChartPlace MixedDatum
open Siegel2 (CoordinateFamily NonzeroScalarProportional siegelProof)
open Siegel2.Count2 (expMap)
open PureShimura2.N.HeightCounting (polynomialFunctions2 point2)

section
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : LinearGroup.IsProductDatum e) {a : SquareMatrix D.n ℂ} {b : SquareMatrix D'.n ℂ}
theorem blockProduct_entries_mem {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {a : X → SquareMatrix D.n ℂ} {b : X → SquareMatrix D'.n ℂ} (u : BoundedEntries 𝓡 a) (v : BoundedEntries 𝓡 b) :
    BoundedEntries 𝓡 fun x => scaledBoxBudget ℂ e (a x, b x) := fun i j => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp only [block_diag_apply_equiv]
  exacts [u i j, zero_mem _, zero_mem _, v i j]
theorem forall_sumCombine_iff {α : Type} {x : Vec2 D.n α} {x' : Vec2 D'.n α} {P : α → Prop} (u : ∀ i, P (x i)) (v : ∀ i, P (x' i)) (i : Fin E.n) :
    P (hJT e x x' i) := by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> rw [concat_apply_equiv]
  exacts [u i, v i]
include h
theorem blockProduct_isAutomorphism (u : isAutomorphismMatrix D a) (v : isAutomorphismMatrix D' b) : isAutomorphismMatrix E (scaledBoxBudget ℂ e (a, b)) := ⟨by rw [det_block_diag]; exact u.1.mul v.1, fun z => by
  obtain ⟨x, x', rfl⟩ := exists_concat_eq e z
  rw [block_diag_mulVec_concat, ad_concat h, ad_concat h, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, u.2, v.2]⟩
theorem blockProduct_movesTo {x y x' y'} (u : movesTo D a x y) (v : movesTo D' b x' y') : movesTo E (scaledBoxBudget ℂ e (a, b)) (hJT e x x') (hJT e y y') :=
  ⟨(concat_mem_domain_iff h _ _).2 ⟨u.1, v.1⟩, by rw [combo_concat h, realOp_concat, realOp_concat, block_diag_mulVec_concat, concat_sub, block_diag_mulVec_concat, u.2, v.2]⟩
end

variable {g r K : ℕ} {B : MixedDatum g} {α α' κ κ' : Type}
def truncationLinear : CoordinateFamily (g + r) →ₗ[ℂ] CoordinateFamily g := ⟨⟨MixedShimura2.tau2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def entryLinear {G : ℕ} : CoordinateFamily G →ₗ[ℂ] MixedShimura2.EuclideanPlane G → ℂ := ⟨⟨MixedShimura2.pairEntry, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def sumLinear {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem paired_point_mem_domain {x : B.P r} (h : x ∈ B.X r) : B.flipFirstBlock x ∈ B.E.X := (B.levelPowerOperator_prod.2.1 _ _).2 ⟨B.sum_single_mul_eq.2.2.2.2.1.1 h.1.2, h.2⟩

structure CoverData (Θ : B.P r → α → ℂ) (X : (Fin K → ℂ) → B.P r) (Λ : (Fin K → ℂ) →ₗ[ℂ] CoordinateFamily (g + r)) (z₀ : Vec2 B.E.n ℝ)
    (G : (Fin K → ℂ) → SquareMatrix B.E.n ℂ) (Z : (Fin K → ℂ) →ₗ[ℂ] Vec2 B.E.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (goodPred : (Fin K → ℂ) → Prop)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : z₀ ∈ B.E.X
  fst : ∀ ζ, (X ζ).1 = Λ ζ
  int : (∀ ζ, IsIntegerValued ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ preservesIntegerVectors Z ∧ preservesIntegerVectors A
  pm : ∀ (σ : Type) ζ, HasPolynomialCoordinates (polynomialFunctions2 σ) ζ → BoundedEntries (polynomialFunctions2 σ) (fun x => G (ζ x)) ∧ ProductDatumExists (polynomialFunctions2 σ) fun x => goodPred (ζ x)
  aut : ∀ ζ, isAutomorphismMatrix B.E (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = B.E.e2 (Z s) * G ζ ∧ (goodPred ζ → goodPred (ζ + s))
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • permutationTags (B.flipFirstBlock (X ζ))‖ ≤ c ∧ goodPred ζ
  arithmetic_action_preserves_curve : ∀ ζ : ℂ → Fin K → ℂ, AnalyticAt ℂ ζ 0 → ζ 0 ∈ 𝔉 → AnalyticAt ℂ (fun s => lexKey (X (ζ s))) 0 ∧ ∀ᶠ s in 𝓝 0,
    X (ζ s) ∈ B.X r ∧ movesTo B.E (G (ζ s)) z₀ (B.flipFirstBlock (X (ζ s))) ∧ NonzeroScalarProportional (F (expMap (ζ s))) (Θ (X (ζ s))) ∧
      (goodPred (ζ s) → X (ζ s) = X (ζ 0) → ζ s = ζ 0)
  hAnalytic2 : ∀ q ∈ closure (expMap '' 𝔉), HasPolynomialCoordinates (analyticAtSubalgebra q) F
def IsCovered2 (Θ : B.P r → α → ℂ) (𝔊 : Set (B.P r)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ X Λ z₀ G Z A goodPred 𝔉 c F,
  CoverData (K := K) (κ := κ) Θ X Λ z₀ G Z A goodPred 𝔉 c F ∧ 𝔊 ⊆ X '' 𝔉

theorem analytic_comp_reindex {K' : ℕ} (e : Fin K' → Fin K) {𝔉 : Set (Fin K → ℂ)} {pulledSet : Set (Fin K' → ℂ)} {F : (Fin K' → ℂ) → α → ℂ}
    (h : ∀ q ∈ closure (expMap '' pulledSet), HasPolynomialCoordinates (analyticAtSubalgebra q) F) (s : ∀ ζ ∈ 𝔉, ζ ∘ e ∈ pulledSet) : ∀ q ∈ closure (expMap '' 𝔉),
      HasPolynomialCoordinates (analyticAtSubalgebra q) fun q => F (q ∘ e) := fun q hq i => by
  have a : ∀ q, AnalyticAt ℂ (fun q : Fin K → ℂ => q ∘ e) q := fun q => vector_mem_analyticAt_iff.1 fun j => vector_mem_analyticAt_iff.2 analyticAt_id (e j)
  exact AnalyticAt.comp (g := fun q => F q i) (h _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (a q).continuousAt) hq
    (Set.forall_mem_image.2 fun ζ m => ⟨_, s ζ m, rfl⟩)) i) (a q)

theorem covered (idealUnit : N.domainAutomorphismProperties) (relfinrank_bounds_of_orbit_card : N.AdaptedValuationEstimates) {θ : CoordinateFamily (g + r) → α → ℂ} {θ' : Vec2 B.D.n ℝ → α' → ℂ} {𝔊 targetSet2} (h : HasThetaParametrization θ 𝔊) (h' : IsProductDecomp θ' targetSet2)
    {c₁ : ℝ} (hc : 0 < c₁) : IsCovered2 (stateAt θ θ') {x : B.P r | x.1 ∈ 𝔊 ∧ x.2 ∈ targetSet2 ∧ MixedShimura2.IsReducedMixedPoint c₁ x.1} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₀, G, Z, A', pulledSet, c', F', h', s'⟩ := h'
  obtain ⟨n, ν⟩ := nu2 B.sum_single_mul_eq
  obtain ⟨C, hC⟩ := ν.rowSchedule c₁ hc
  obtain ⟨τ₀, t₀, -⟩ := B.sum_single_mul_eq.2.2.2.2.1.2.2 (HeightCounting.hyPos (D := B.IsDirectSumDecomposition))
  obtain ⟨b, hBNonneg, hSmallCLeB, hCPrimeLeB, hCapitalCLeB, hNormCZeroLeB⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b ∧ C ≤ b ∧ ‖c₀‖ ≤ b :=
    ⟨max (max 0 c) (max (max c' C) ‖c₀‖), by simp, by simp, by simp, by simp, by simp⟩
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, fun ζ => (Λ (f ζ), point2 (G (f' ζ)) x₀), Λ ∘ₗ f, hJT B.e (B.π τ₀) x₀,
    fun ζ => scaledBoxBudget ℂ B.e (B.IsDirectSumDecomposition.e2 (n (truncationLinear (Λ (f ζ)) - τ₀)), G (f' ζ)), concatLinear ℂ B.e ∘ₗ (n ∘ₗ truncationLinear ∘ₗ Λ ∘ₗ f).prod (Z ∘ₗ f'),
    sumLinear (A ∘ₗ f) (A' ∘ₗ f'), fun ζ => A (f ζ) = c₀, {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ pulledSet ∧ MixedShimura2.IsReducedMixedPoint c₁ (Λ (f ζ))}, b,
    fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2, ⟨(concat_mem_domain_iff B.levelPowerOperator_prod _ _).2 ⟨ν.mem _ t₀, h'.mem⟩, fun _ => rfl,
      ⟨fun ζ z => h.int.1 _ fun _ => z _, fun ζ z => forall_sumCombine_iff (P := (· ∈ (⊥ : Subring ℂ))) (ν.int _ ((h.hyPolar _).submatrix _)
        fun _ _ => h.int.1 _ (fun _ => z _) _ _) (h'.int.1 _ fun _ => z _), fun ζ z => Sum.rec (h.int.2 _ fun _ => z _)
          (h'.int.2 _ fun _ => z _)⟩, fun σ ζ p => ⟨blockProduct_entries_mem (HasPolynomialCoordinates.e2 ?_) (h'.pm _ _ _ fun _ => p _), κ, inferInstance,
      fun x k => A (f (ζ x)) k - c₀ k, fun k => sub_mem (linearMap_comp_mem p (A ∘ₗ f) k) (HasPolynomialCoordinates.const c₀ k), fun x => by
        simp only [sub_eq_zero, funext_iff]⟩, fun ζ => blockProduct_isAutomorphism B.levelPowerOperator_prod ((idealUnit _).1 _ (ν.nil _)) (h'.aut _), fun ζ t e => ?_,
      fun ζ m => ?_, fun ζ a m => ?_, fun q m i => mul_mem (analytic_comp_reindex _ h.hAnalytic2 (fun _ m => m.1) q m i.1)
        (analytic_comp_reindex _ h'.hAnalytic2 (fun _ m => m.2.1) q m i.2)⟩, fun x ⟨m, m', m''⟩ => ?_⟩
  · simp only [map_sub]
    exact fun k => sub_mem (linearMap_comp_mem p (n ∘ₗ truncationLinear ∘ₗ Λ ∘ₗ f) k) (HasPolynomialCoordinates.const (n τ₀) k)
  · have e1 : A (f t) = 0 := funext fun k => congrFun e (.inl k)
    refine ⟨?_, fun u => by simp only [map_add, e1, add_zero]; exact u⟩
    change _ = B.E.e2 (hJT B.e (n (truncationLinear (Λ (f t)))) (Z (f' t))) * _
    rw [e2_concat B.levelPowerOperator_prod, ← map_mul, Prod.mk_mul_mk, ← ν.add, ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add,
      map_add, map_add, add_comm (truncationLinear _), add_sub_assoc]
  · obtain ⟨u1, hBoxRemainder⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2.1
    refine ⟨Fin.addCases (fun j => ⟨(hBoxRemainder j).1, (hBoxRemainder j).2.trans hSmallCLeB⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans hCPrimeLeB⟩, Sum.rec
      (fun k => ((congrArg norm (congrFun u1 k)).trans_le (norm_le_pi_norm c₀ k)).trans hNormCZeroLeB) fun k => (v2 k).trans hCPrimeLeB, ?_, u1⟩
    change ‖hJT B.e (n (truncationLinear (Λ (f ζ)))) (Z (f' ζ)) + (2 * I) • permutationTags (hJT B.e _ _)‖ ≤ b
    rw [realOp_concat, smul_concat, concat_add]
    exact (pi_norm_le_iff_of_nonneg hBNonneg).2 (forall_sumCombine_iff (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans ((hC _ m.2.2.2.1).trans hCapitalCLeB))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans hCPrimeLeB))
  · have p := vector_mem_analyticAt_iff.2 a
    have p1 := linearMap_comp_mem p (entryLinear ∘ₗ Λ ∘ₗ f)
    obtain ⟨d1, d2⟩ := HeightCounting.arithmetic_action_preserves_curve idealUnit h'.mem relfinrank_bounds_of_orbit_card (h'.pm _ _ _ (linearMap_comp_mem p f')) (fun _ => h'.aut _) (h'.box _ m.2.1).2.2.2
    refine ⟨vector_mem_analyticAt_iff.1 (Sum.rec p1 (vector_mem_analyticAt_iff.2 d1)), ?_⟩
    filter_upwards [d2, (vector_mem_analyticAt_iff.1 (linearMap_comp_mem p f')).continuousAt.eventually (h'.loc _ m.2.1), eventually_all.2 fun i =>
      Metric.tendsto_nhds.1 (AnalyticAt.continuousAt (p1 i)) _ (show 0 < c₁ * c₁ / (g + 1) by positivity)] with t d3 map_four_eq_zero hDistLt3
    have hLambdaMem : MixedShimura2.tau2 (Λ (f (ζ t))) ∈ siegelProof g := ⟨(h.hyPolar _).submatrix _, Siegel2.Count2.posDef_im_of_close_perturbation (mul_pos hc hc) (exists_period_bound hc m.2.2.2.1)
      ((h.hyPolar _).submatrix _) fun i j => (dist_eq_norm _ _).symm.trans_lt (hDistLt3 (_, _))⟩
    obtain ⟨u, u0, u1⟩ := h.par (f (ζ t))
    obtain ⟨v, v0, v1⟩ := map_four_eq_zero.2 _ d3
    refine ⟨⟨⟨h.hyPolar _, hLambdaMem⟩, d3.1⟩, blockProduct_movesTo B.levelPowerOperator_prod (ν.tr _ t₀ _ hLambdaMem) d3, ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩, fun k e =>
      funext (Fin.addCases (congrFun (h.inj k (h.box _ m.1).1 (congrArg Prod.fst e))) (congrFun (map_four_eq_zero.1 ?_)))⟩
    · rw [stateAt, u1, v1]
      exact mul_mul_mul_comm _ _ _ _
    · rw [← show point2 _ _ = point2 _ _ from congrArg Prod.snd e]
      exact d3
  · obtain ⟨ζ, z, e⟩ := s m
    obtain ⟨ζ', z', e'⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z', by rwa [e1, e]⟩, by simp only [e1, e2]; exact Prod.ext e e'⟩
end MixedShimura3.N
