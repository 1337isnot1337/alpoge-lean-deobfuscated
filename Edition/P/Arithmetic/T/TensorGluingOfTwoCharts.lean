/- Reading edition
Shows that after base change to an algebraically closed field, elements agreeing on both
chart rings come from scalars, and uses this to establish the lattice estimate property.
-/

import P.Arithmetic.C.ChartIntegralClosureAndCoefficientTests
import P.Arithmetic.T.TensorIntersectionsViaResidues

namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing Polynomial ChartIntegrality TensorProduct
namespace TensorGluing
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] {m k : ℕ} {Q : Fin m → Place2 K L} {d : Derivation K L L}
  {Δ : ChartFamily K L m}

omit [Algebra K L] [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
theorem phi_false_eq : Δ.φ false = Δ.f := rfl

omit [Algebra K L] [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
theorem phi_true_eq : Δ.φ true = Δ.f⁻¹ := rfl

theorem fiber_nontrivial_and_gluing_is_constant (h : HypConcreteEstimates) {R : Subring K} (hd : d ≠ 0) (hq : ∀ q : ℚ, (q : K) ∈ R)
    (g : Δ.Good R Q d k) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (le : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)) :
    Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, Algebra.TensorProduct.map (AlgHom.id R Ω) (genInclusion (le false)) (ε false) =
      Algebra.TensorProduct.map (AlgHom.id R Ω) (genInclusion (le true)) (ε true) → ∃ ω : Ω, ∀ b, ε b = ω ⊗ₜ 1 := by
  obtain ⟨W, hR, ψ, h1, h2⟩ := (h.structureValue K).1 R Ω (algebraMap R Ω)
  have hW : ∀ q : ℚ, (q : K) ∈ W := fun q => hR (hq q)
  obtain ⟨_, c⟩ := exists_residue_algebra_of_vanishes ψ fun a => (h2 a).2
  replace c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a :=
    fun a => (c _).trans (h1 a)
  obtain ⟨_, c'⟩ := exists_algebra_of_subring_le hR
  obtain ⟨s1, s2⟩ := (h.restrictedDiagonal K L).2 m Q d k Δ
  obtain ⟨s, hs, s1⟩ := s1 R g
  have eq := (h.canonical K L W hW m Q d k Δ hd (s1 _ (hs.trans hR))).1
  obtain ⟨-, ne, inv, -⟩ := h.closure K L W hW _ g.tr
  have hCoverEq : ∀ b, residualTranscendenceLocus W (Δ.φ b) = residualTranscendenceLocus W Δ.f := fun b => by
    cases b
    · rw [phi_false_eq]
    · rw [phi_true_eq, inv]
  have hV : ∀ b, ∀ V ∈ residualTranscendenceLocus W Δ.f, ∀ x ∈ Δ.ring W.toSubring b, x ∈ V.V := fun b V hV x hx =>
    mem_valuation_subring_of_mem_closure V.above ((hCoverEq b).ge hV).1 ((eq b).le hx)
  refine mid hR c (residualTranscendenceLocus W Δ.f) ne (fun b => Set.range fun i => Δ.e i / Δ.u b) _ le hV (fun V v x hx =>
    (gen_le_iff (C := V.V.toSubring)).2 ⟨fun a ha => (V.above a).2 (hR ha), by
      rintro _ ⟨⟨i, b⟩, rfl⟩; exact hV b V v _ (mem_gen_of_mem ⟨i, rfl⟩)⟩ hx) (fun b => ?_) fun x hx y hy e => ?_
  · obtain ⟨e, he⟩ := s2 R W.toSubring g hR c' (Set.range fun i => Δ.e i / Δ.u b) (by
      cases b
      exacts [.inl rfl, .inr (.inl rfl)])
    refine exists_tensor_residue_retraction hR c _ _ (hV b) (fun x hx r => ?_) c' e he
    obtain ⟨a, ha, y, hy, e⟩ := exists_divisor h.1 hW (chart_parameter_transcendental g b) ((eq b).le hx) fun V v => r V ((hCoverEq b).le v)
    exact ⟨a, ha, y, (eq b).ge hy, e⟩
  · have hx := (eq false).le hx
    have hy := (eq true).le hy
    rw [phi_false_eq] at hx
    rw [phi_true_eq] at hy
    exact exists_common_scalar_of_residues_eq h.1 hW g.tr hx hy e

end TensorGluing
open TensorGluing

theorem lattice_estimate_of_concrete_estimates (h : HypConcreteEstimates) : ConnectedGluedFibers := by
  intro K L _ _ _ _ _ _ m Q d k Δ R hd hq g Ω _ _ le
  obtain ⟨hFirst, H⟩ := fiber_nontrivial_and_gluing_is_constant h hd hq g (AlgebraicClosure Ω) le
  let ι := IsScalarTower.toAlgHom R Ω (AlgebraicClosure Ω)
  refine ⟨(Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R false))).toRingHom.domain_nontrivial,
    fun ε hε e => ?_⟩
  have nat : ∀ b x, Algebra.TensorProduct.map (AlgHom.id R _) (genInclusion (le b))
      (Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R b)) x) = Algebra.TensorProduct.map ι (AlgHom.id R _)
        (Algebra.TensorProduct.map (AlgHom.id R Ω) (genInclusion (le b)) x) := fun b x => by
    induction x with
    | tmul ω x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨ω, hω⟩ := H (fun b => Algebra.TensorProduct.map ι (AlgHom.id R _) (ε b)) (by rw [nat, nat, e])
  have : IsIdempotentElem ω := (algebraMap _ (AlgebraicClosure Ω ⊗[R] Δ.ring R false)).injective (by
    have := (hε false).map (Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R false)))
    rw [hω] at this
    rw [map_mul]
    exact this)
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 this).imp (fun e b => tensor_map_scalar_tower_injective (Ω := AlgebraicClosure Ω) ?_)
    fun e b => tensor_map_scalar_tower_injective (Ω := AlgebraicClosure Ω) ?_
  · rw [map_zero]; exact (hω b).trans (by rw [e, zero_tmul])
  · rw [map_one]; exact (hω b).trans (by rw [e]; rfl)

end ArithmeticCore.Pipeline
