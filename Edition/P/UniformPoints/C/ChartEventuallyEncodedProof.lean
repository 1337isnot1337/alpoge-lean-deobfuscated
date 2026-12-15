/- Reading edition
Combines word polynomial bounds, monotonicity, irreducible ideal facts and descent of
bounded objects to prove that charts are eventually encoded, using compatibility of ring
maps with integer polynomial evaluation.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.I.IntegralRepresentativesOverFinsets
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.IntegralFinsetRepresentation
open MvPolynomial Set
open Filter hiding map
open SmoothHypersurfaces2.Vojta (Val HasBoundedRationalExpression HasBoundedAlgebraicRelation HasBoundedImplicitDerivative)
theorem aeval_comp_ring_hom_int3 {K L ι : Type} [Field K] [Field L] (φ : K →+* L) (y : ι → K) (P : MvPolynomial ι ℤ) : aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply y φ.toIntAlgHom P).symm

theorem chart_eventually_encoded_of_inputs (wd : SmoothHypersurfaces2.Vojta.WordPolynomialBounds) (grw : UniformPoints2.boundedPredicatesMonotone) (irreducible_ideal_facts_proof : UniformPoints2.irreducibleIdealFacts) (exists_finite_generators3 : UniformPoints2.boundedObjectsDescend) : UniformPoints2.chartEventuallyEncoded := by
  intro k K _ _ _ _ _ φ ι _ y s r η m f e top alg ⟨η', q, χ, A, B, i, D, top', hTopDeg, hTopMem, h1, h2, h3, h4, h5, hAlgData⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := hTopDeg.tb.isAlgebraic
  obtain ⟨T, t1, t2, hT⟩ := ((eventually_all.2 fun o => rational_expression_subfield_membership (top.ge (IntermediateField.mem_top (x := η' o)))).and ((eventually_all.2 fun o =>
    rational_expression_subfield_membership (top'.ge (IntermediateField.mem_top (x := η o)))).and (eventually_all.2 fun j => eventually_exists_implicit_derivative_relation hTopDeg.dual (Algebra.IsAlgebraic.isAlgebraic (η (.inr j)))))).exists
  have cf := (exists_finite_generators3 k K φ ι y).2 (Option (Fin r)) |>.2 e alg
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ.comp (algebraMap k K) := ⟨_, rfl⟩
  change ∀ᶠ n in atTop, encodedChartWitness n (Sum.elim (φ.comp (algebraMap k K) ∘ y) (pre (φ.comp (algebraMap k K) ∘ e) n)) (φ ∘ η) m (φ f)
  rw [← hψ] at cf ⊢
  have qq : ∀ {σ : Type} [Fintype σ] {x : σ → K} {t : K}, (∃ P Q : MvPolynomial σ ℤ, aeval x P ≠ 0 ∧ aeval x Q = aeval x P * t) → ∀ᶠ n in atTop, HasBoundedRationalExpression n (φ ∘ x) (φ t) :=
    fun ⟨P, Q, a, b⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n h => ⟨_, (map_ne_zero φ).2 a, ⟨P, h.1, aeval_comp_ring_hom_int3 φ _ P⟩, Q, h.2, by rw [aeval_comp_ring_hom_int3, b, map_mul]⟩
  have rr : ∀ j, ∀ᶠ n in atTop, ∃ v : T → K, HasBoundedImplicitDerivative n (φ ∘ appendConstants T (η' ∘ some)) (φ (η (.inr j))) (φ ∘ Sum.elim v (D · (η (.inr j)))) := fun j => by
    obtain ⟨R, v, a, b, c⟩ := hT j
    refine (wd _ R 0).2.1.mono fun n h => ⟨v, R, h, ?_⟩
    rw [show (fun o : Option _ => o.elim (φ (η (.inr j))) (φ ∘ appendConstants T (η' ∘ some))) = φ ∘ fun o : Option _ => o.elim (η (.inr j)) (appendConstants T (η' ∘ some)) from
      _root_.funext fun o => by cases o <;> rfl]
    simp only [aeval_comp_ring_hom_int3]
    exact ⟨by rw [a, map_zero], (map_ne_zero φ).2 b, fun o => by rw [Function.comp_apply, ← map_mul, ← map_add, c, map_zero]⟩
  have hEventuallyAll : ∀ c, ∀ᶠ n in atTop, HasBoundedAlgebraicRelation n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (ψ c) := fun c => (((grw k ι y c).2 e).2 (alg.isAlgebraic c)).mono fun n ⟨a, a0, v, z⟩ => by
    rw [show Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n) = ψ ∘ Sum.elim y (pre e n) from (Sum.comp_elim ψ _ _).symm]
    exact ⟨ψ ∘ a, fun o => a0 (_root_.funext fun l => (map_eq_zero ψ).1 (congrFun o l)), fun l => (v l).imp fun P p => ⟨p.1, (aeval_comp_ring_hom_int3 ψ _ P).trans (congrArg ψ p.2)⟩,
      by simpa only [map_sum, map_mul, map_pow, map_zero, Function.comp_apply] using congrArg ψ z⟩
  have ev : ∀ P, eval (φ ∘ η') (map ψ P) = φ (aeval η' P) := fun P => by rw [eval_map, aeval_def, eval₂_comp_left, hψ]
  have ir : Irreducible (map ψ χ) := by
    let _ := ψ.toAlgebra
    exact ((irreducible_ideal_facts_proof k ℂ _).1 ‹_› χ).2 hTopMem
  filter_upwards [eventually_ge_atTop T.card, hEventuallyAll 0, T.eventually_all.2 fun c _ => hEventuallyAll c, eventually_all.2 fun o => hEventuallyAll (q o), eventually_all.2 fun o => qq (t1 o),
    eventually_all.2 fun o => qq (t2 o), eventually_all.2 rr, cf χ, cf A, cf B] with n l a0 a1 a2 hEtaMem10 hEtaPrimeMem2 r1 c1 c2 hCond12
  obtain ⟨a, u, e1, e2⟩ := exists_zero_padded_enumeration T l
  have g := fun (σ : Type) [Fintype σ] (x : σ → K) t => (grw ℂ _ (φ ∘ appendConstants T x) t).1 _ (Sum.elim (ψ ∘ a) (φ ∘ x)) (u.sumMap (.refl σ)) n n le_rfl
    (_root_.funext (Sum.forall.2 ⟨fun t => (congrArg ψ (e1 t)).trans (by rw [hψ]; rfl), fun _ => rfl⟩))
  refine ⟨ψ ∘ a, φ ∘ η', ψ ∘ q, map ψ χ, map ψ A, map ψ B, i, fun i j => φ (D i (η (.inr j))), fun l => (e2 l).elim (fun o => by rw [Function.comp_apply, o]; exact a0) (a1 _),
    fun o => ⟨a2 o, (g _ η _).2.1 (hEtaMem10 o)⟩, fun o => (g _ η' _).2.1 (hEtaPrimeMem2 o), c1, c2, hCond12, ir, by rw [ev, h1, map_zero], by rw [← map_eval, h2, map_zero],
    by rw [pderiv_map, ← map_eval]; exact (map_ne_zero ψ).2 h3, by rw [← map_eval]; exact (map_ne_zero ψ).2 h4, (congrArg ψ h5).trans (map_zero ψ), fun j => ?_, ?_⟩
  · obtain ⟨v, h⟩ := r1 j
    obtain ⟨w, b, h⟩ := (g _ (η' ∘ some) _).2.2.2 _ h
    refine ⟨w ∘ .inl, ?_⟩
    rw [show Sum.elim (w ∘ .inl) (fun i => φ (D i (η (.inr j)))) = w from _root_.funext (Sum.forall.2 ⟨fun _ => rfl, fun i => (congrFun b (.inr i)).symm⟩)]
    exact h
  · rw [ev, ev, hAlgData, map_mul, map_mul, map_mul, map_pow, DerivationHeights.Frame2.J.map_log_jacobian_det, φ.map_det]
    rfl
end UniformPoints2.IntegralFinsetRepresentation
