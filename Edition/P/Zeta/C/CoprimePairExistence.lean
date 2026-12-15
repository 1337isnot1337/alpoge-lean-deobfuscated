/- Reading edition
For three projective points over 𝔽ₚ and odd e, constructs coprime polynomials of positive
degree with vanishing orders whose total, with the degree, stays below (3e − 1)/2.
-/

module

public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.W.WeightedSupportRationalModel
public import P.Zeta.R.RationalMapPullbackOfFiltrations
import P.PrimeCoordinates.P.ProjectivePolynomialFieldMaps

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.LocalModels AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.WeightedSupport2

variable {p : ℕ} [Fact p.Prime]

theorem projective_pair_eval_embedding_compat (f g : (ZMod p)[X]) (v : OnePoint (ZMod p)) :
    projectiveMapOverClosure f g (embed2 (K := PrimeFieldClosure p) p v) = embed2 (K := PrimeFieldClosure p) p (projectivePairEval f g v) ∧
      ramificationOrder f g (embed2 (K := PrimeFieldClosure p) p v) = projectiveVanishingOrder v (pairDegree f g) (targetPolynomial (projectivePairEval f g v) f g) := by
  have hr : ∀ u : OnePoint (ZMod p), embed2 (K := PrimeFieldClosure p) p u = u.map (algebraMap (ZMod p) (PrimeFieldClosure p)) := fun _ => rfl
  have h1 : projectiveMapOverClosure f g (embed2 (K := PrimeFieldClosure p) p v) = embed2 (K := PrimeFieldClosure p) p (projectivePairEval f g v) := by
    rw [hr, hr]
    show projectivePairEval (f.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (g.map (algebraMap (ZMod p) (PrimeFieldClosure p)))
        (v.map (algebraMap (ZMod p) (PrimeFieldClosure p))) = (projectivePairEval f g v).map (algebraMap (ZMod p) (PrimeFieldClosure p))
    exact FunctionEstimates.projective_pair_eval_map (algebraMap (ZMod p) (PrimeFieldClosure p)) f g v
  refine ⟨h1, ?_⟩
  unfold ramificationOrder
  rw [h1, hr, hr]
  show projectiveVanishingOrder (v.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (pairDegree f g) (targetPolynomial ((projectivePairEval f g v).map (algebraMap (ZMod p) (PrimeFieldClosure p)))
      (f.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (g.map (algebraMap (ZMod p) (PrimeFieldClosure p)))) = _
  rw [FunctionEstimates.targetPolynomial_map, FunctionEstimates.projectiveVanishingOrder_map]

theorem exists_coprime_pair_low_degree (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) {e : ℕ} (he : Odd e) :
    ∃ f g : (ZMod p)[X], IsCoprime f g ∧ 1 ≤ pairDegree f g ∧ ∃ c : OnePoint (ZMod p) → ℕ,
      ∑ v ∈ N, c v + pairDegree f g ≤ (3 * e - 1) / 2 ∧
      (∀ v ∈ N, e - c v ≠ 0 →
        projectiveMapOverClosure f g (embed2 (K := PrimeFieldClosure p) p v) = embed2 (K := PrimeFieldClosure p) p v ∧ e - c v ≤ ramificationOrder f g (embed2 (K := PrimeFieldClosure p) p v)) ∧
      ∀ s : IntegralProjectivePoint, ∃ t : IntegralProjectivePoint, embed2 (K := PrimeFieldClosure p) p (t.weightLevelSet p) = projectiveMapOverClosure f g (embed2 (K := PrimeFieldClosure p) p (s.weightLevelSet p)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ := he
  have hsum : ∑ v ∈ N, (fun _ => 2 * k + 1) v = 2 * ((3 * (2 * k + 1) - 1) / 2) + 1 := by
    simp only [Finset.sum_const, hN, smul_eq_mul]; omega
  have hSumGt : ∀ v ∈ N, ∀ w ∈ N, v ≠ w →
      (3 * (2 * k + 1) - 1) / 2 < (fun _ => 2 * k + 1) v + (fun _ => 2 * k + 1) w := by
    intro v _ w _ _
    show (3 * (2 * k + 1) - 1) / 2 < 2 * k + 1 + (2 * k + 1)
    omega
  obtain ⟨f, g, hfg, h1, hd, c, hc, hCSpec⟩ := ZetaTheory.WeightedSupport2.exists_model_for_weighted_support N hN (fun _ => 2 * k + 1) _ hsum hSumGt
  have hSurj : ∀ x : OnePoint (ZMod p), ∃ t : IntegralProjectivePoint, t.weightLevelSet p = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe a => exact ⟨some (a.val : ℤ), by simp [IntegralProjectivePoint.weightLevelSet, ZMod.natCast_zmod_val]⟩
  refine ⟨f, g, hfg, h1, c, by omega, ?_, ?_⟩
  · intro v hV hPowNeZero
    obtain ⟨-, hVSpec⟩ := hCSpec v hV
    obtain ⟨hfix, hVProp⟩ := hVSpec (show c v < 2 * k + 1 by omega)
    obtain ⟨hr1, hRProp⟩ := projective_pair_eval_embedding_compat f g v
    refine ⟨by rw [hr1, hfix], ?_⟩
    rw [hRProp, hfix]
    exact hVProp
  · intro s
    obtain ⟨t, ht⟩ := hSurj (projectivePairEval f g (s.weightLevelSet p))
    refine ⟨t, ?_⟩
    rw [ht, (projective_pair_eval_embedding_compat f g (s.weightLevelSet p)).1]

end ZetaTheory.LayerDecomposition
