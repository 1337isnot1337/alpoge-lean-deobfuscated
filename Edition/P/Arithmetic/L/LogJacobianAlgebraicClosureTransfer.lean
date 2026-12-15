/- Reading edition
Shows that compatible field embeddings preserve logarithmic Jacobian determinants and
ratios, then transfers valuation bounds to the algebraic closure.
-/

module
public import P.Arithmetic.L.LogJacobianRatioReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
open ArithmeticCore.V ArithmeticCore.V.Vojta

namespace ClosureRatioValuationBound

private theorem aeval_comp_ring_hom8 {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (P : MvPolynomial σ ℤ) : MvPolynomial.aeval (f ∘ v) P = f (MvPolynomial.aeval v P) := by
  have h := congrArg (fun ψ => ψ P) (MvPolynomial.comp_aeval (R := ℤ) v f.toIntAlgHom)
  change MvPolynomial.aeval (fun i => f (v i)) P = _
  simpa using h.symm

theorem alg_of_size_map_iff {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    (g : ℕ) (y : τ → K) (x : K) : AlgOfSize2 g (f ∘ y) (f x) ↔ AlgOfSize2 g y x := by
  have hWitness : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  unfold AlgOfSize2 Exceptional2
  simp only [hWitness, aeval_comp_ring_hom8, map_eq_zero_iff f hf]

theorem log_jacobian_det_map {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (u : Fin s → K) : logJacobianDet D' (f ∘ u) = f (logJacobianDet D u) := by
  unfold logJacobianDet
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

theorem log_jacobian_ratio_map {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (τ : Fin s → K) (b : Fin s) (u : K) : logJacobianRatio D' (f ∘ τ) b (f u) = f (logJacobianRatio D τ b u) := by
  unfold logJacobianRatio
  rw [map_div₀, ← log_jacobian_det_map f D D' hD, ← log_jacobian_det_map f D D' hD, Function.comp_update]

end ClosureRatioValuationBound

open ClosureRatioValuationBound in
theorem ratio_bound_lift_to_alg_closure : ClosureRatioBoundOfAlgClosed := by
  intro hlift G hbound E g s γ _ c D τ b hc hτ O hO strict hgen x hx hxs
  let ι := algebraMap E.K (AlgebraicClosure E.K)
  let φ : E.K →ₐ[ℚ] AlgebraicClosure E.K := (Algebra.ofId E.K (AlgebraicClosure E.K)).restrictScalars ℚ
  have hι : Function.Injective ι := ι.injective
  let E' : IndependentParameterField := ⟨AlgebraicClosure E.K, E.τ, ι ∘ E.y, E.indep.map' (f := φ) hι⟩
  have : IsAlgClosed E'.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure E.K))
  choose D' hD' using fun a => hlift E.K (D a)
  have hGenMap : gen (ι ∘ c) = (gen c).map φ := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hmem : ∀ z : gen c, ι z ∈ gen (ι ∘ c) := fun z => by
    rw [hGenMap]
    exact (IntermediateField.mem_map _).2 ⟨z, z.2, rfl⟩
  let ψ : gen c →+* gen (ι ∘ c) := (ι.comp (algebraMap (gen c) E.K)).codRestrict (gen (ι ∘ c)) hmem
  have hψ : Function.Injective ψ := fun z w h => Subtype.ext (hι (congrArg Subtype.val h))
  have halg : IsAlgebraic (gen (ι ∘ c)) (ι x) := hx.ringHom_of_comp_eq ψ ι hψ (by ext z; rfl)
  have hFrameCond : E'.StructuralData g (ι ∘ c) := ⟨hc.1, hc.2.1, fun l => (alg_of_size_map_iff ι hι g E.y (c l)).2 (hc.2.2 l)⟩
  have hJac : logJacobianDet D' (ι ∘ τ) ≠ 0 := by
    rw [log_jacobian_det_map ι D D' hD']
    exact (map_ne_zero ι).2 hτ
  have hUpper : ∀ f ∈ gen (ι ∘ c), AlgOfSize2 (G g) E'.y f →
      RatioValuationBound O strict (logJacobianRatio D' (ι ∘ τ) b f) f := by
    intro f hf hFrameEstimate
    rw [hGenMap] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := (IntermediateField.mem_map _).1 hf
    change AlgOfSize2 _ (ι ∘ E.y) (ι f₀) at hFrameEstimate
    change RatioValuationBound O strict (logJacobianRatio D' (ι ∘ τ) b (ι f₀)) (ι f₀)
    rw [log_jacobian_ratio_map ι D D' hD']
    exact hgen f₀ hf₀ ((alg_of_size_map_iff ι hι _ E.y f₀).1 hFrameEstimate)
  have key := hbound E' O g s γ (ι ∘ c) D' (ι ∘ τ) b hO hFrameCond hJac strict hUpper (ι x) halg
    ((alg_of_size_map_iff ι hι g E.y x).2 hxs)
  rwa [log_jacobian_ratio_map ι D D' hD'] at key

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
