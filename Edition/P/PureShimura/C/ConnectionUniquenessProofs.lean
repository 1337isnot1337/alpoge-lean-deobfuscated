/- Reading edition
Proves uniqueness of parallel transport, pullback compatibility, Frobenius structure
uniqueness and gauge normal form uniqueness by assembling earlier lifting and Taylor
transport results.
-/

import P.PureShimura.F.FrobeniusTransportMatrices
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.CrystalChartTransportAxioms
import P.PureShimura.L.LargePrimeNormalizationBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.IsPrimrecBoundedIndex
open Matrix Filter PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits
open Transfer4 (WeightedLieData)
variable {n l m m' m'' p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : SquareMatrix n A} {u : Fin m → A}
namespace FlatConnectionData
variable (o : FlatConnectionData p H Λ a)
include o
variable (hp : p.Prime) (h : isChartPlace p I π)
include hp h
variable (hFinMod : AsympMonotone (.span {π}) x x')
include hFinMod
variable (t : IsPrimrecBoundedIndex H a I x x' Y)
include t
end FlatConnectionData
theorem parallelTransportUnique_holds : ParallelTransportUnique := fun _ _ H s => (normalized_inputs_for_large_primes s).imp_of_const fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h hFinMod => by
  have o := withinBounds_zero ok
  refine ⟨o.exists_unique_transport hp h hFinMod, fun Y t => ?_⟩
  obtain ⟨b1, b2⟩ := o.transport_weight_and_congr hp h hFinMod t
  have := h.2.2.1
  exact ⟨b1, fun i j => Ideal.mem_span_singleton.2 (b2 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).exists_twisted_conjugate2 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) b1 (low (e ▸ b2)), fun _ _ => o.transport_trans hp h hFinMod t⟩⟩
theorem transportPullback_holds : TransportCompatibleWithPullback := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ hLevelInput fl _ _ _ _ _ _ h hFinMod t =>
  (withinBounds_zero ok).transport_comm_gauge hp h hFinMod t (withinBounds_zero hLevelInput) fl⟩
theorem frobeniusStructureUnique_holds : FrobeniusStructureUnique := fun _ _ H s => (normalized_inputs_for_large_primes s).imp_of_const fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa hPointInput => by
  have o := withinBounds_zero ok
  have h := isChartPlace_span_p hp (by have := (g.2 p μ hp l w).1; omega) pa
  have hFinMod := fun x : R →+* A => frobenius_congr_mod_p (x := x) hPointInput ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.exists_unique_transport hp h (hFinMod x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨b1, b2⟩ := o.transport_weight_and_congr hp h (hFinMod x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).exists_twisted_conjugate2 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) b1 (low b2)
  obtain ⟨k, hKSpec, hMatrixFactor⟩ := ok.wn
  refine ⟨⟨_, bounded_mul4 c1 (map_ringHom2 hKSpec x), by rw [hMatrixFactor, Matrix.map_mul, pScaling_map, ← mul_assoc, c2, mul_assoc]⟩, fun d => connection_trans
    (o.map_derivation_compat h.2.2.2.1 (flat_connection_self ok) d) (o.connection_of_derivation_kills hp h (hFinMod x) t (d.map_natCast p) (derivation_preserves_pow_span d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have hCompRelation : AsympMonotone _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.exists_unique_transport hp h hCompRelation
  have z' := transport_map φ (span_le_comap φ) z
  have t₃ := o.transport_trans hp h hCompRelation t₂ (hFinMod x') t₁
  rw [Intertwining2, mul_assoc, ← o.transport_comm_gauge hp h z.1 z o (flat_connection_self ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.exists_unique_transport hp h t₃.1).unique t₃ (o.transport_trans hp h (hFinMod x) t z'.1 z')]⟩
theorem gaugeNormalFormUnique_holds : GaugeNormalFormUnique := fun _ _ H s => (normalized_inputs_for_large_primes s).imp_of_const fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.hsCompat.elim fun e he => (withinBounds_zero ok).existsUnique_lift4 hp h G e he x, fun _ => G.exists_unique_exp_normal_form h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end PureShimura2.IsPrimrecBoundedIndex
