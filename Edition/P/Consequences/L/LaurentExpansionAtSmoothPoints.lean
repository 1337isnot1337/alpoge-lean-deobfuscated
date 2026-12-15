/- Reading edition
Embeds polynomials in k[t] into Laurent series via the Taylor shift t ↦ a + X, proves
injectivity and constant term evaluation, and builds Laurent embeddings of the function
field at smooth points.
-/

module

public import P.Consequences.H.HyperellipticSquareProductReduction
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial IntermediateField ArithmeticResults.Curves2

variable {k : Type} [Field k]

private lemma constantCoeff_eval_shift (a : k) (H : k[X][X]) (c : PowerSeries k) :
    PowerSeries.constantCoeff
        ((H.map (aeval (PowerSeries.C a + PowerSeries.X)).toRingHom).eval c) =
      H.evalEval a (PowerSeries.constantCoeff c) := by
  have h : PowerSeries.constantCoeff.comp (aeval (PowerSeries.C a + PowerSeries.X)).toRingHom =
      evalRingHom a := by
    ext <;> simp
  rw [eval_map, hom_eval₂, h, evalEval, ← coe_evalRingHom, eval, hom_eval₂]
  simp

private lemma aeval_shift_eq_taylor (a : k) (p : k[X]) :
    aeval ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k) p =
      algebraMap k[X] (LaurentSeries k) (taylor a p) := by
  have hC : (algebraMap k[X] (LaurentSeries k)).comp C = algebraMap k (LaurentSeries k) :=
    RingHom.ext fun c => by
      rw [RingHom.comp_apply, algebraMap_hahnSeries_apply, Polynomial.coe_C]
      simp [HahnSeries.algebraMap_apply']
  rw [taylor_apply, comp, hom_eval₂, hC, aeval_def]
  simp [add_comm]

private lemma aeval_shift_injective (a : k) :
    Function.Injective
      (aeval (R := k) ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)) := by
  intro p q h
  rw [aeval_shift_eq_taylor, aeval_shift_eq_taylor] at h
  exact taylor_injective a (algebraMap_hahnSeries_injective ℤ h)

theorem laurent_embedding_at_smooth_point : LaurentEmbeddingFromHensel := by
  intro exists_twisted_conj k K _ _ _ G t y a b hG hab hPointAux
  set ψ := (aeval (PowerSeries.C a + PowerSeries.X) : k[X] →ₐ[k] PowerSeries k).toRingHom
  obtain ⟨s, hs0, hs⟩ := exists_twisted_conj k (G.map ψ) b
    (by rwa [constantCoeff_eval_shift, PowerSeries.constantCoeff_C])
    (by rwa [derivative_map, constantCoeff_eval_shift, PowerSeries.constantCoeff_C])
  set τ := ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)
  let φ₀ : k⟮t⟯ →ₐ[k] LaurentSeries k :=
    (RatFunc.liftAlgHom (aeval τ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_shift_injective a))).comp
      (RatFunc.algEquivOfTranscendental t hG.transcendental).symm.toAlgHom
  have hφ₀ : φ₀ (AdjoinSimple.gen k t) = τ := by
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, RatFunc.algEquivOfTranscendental_symm_gen,
      ← RatFunc.algebraMap_X]
    exact (RatFunc.liftRingHom_algebraMap _ _ X).trans (aeval_X τ)
  have hρ : φ₀.comp (aeval (AdjoinSimple.gen k t)) = aeval τ := algHom_ext (by simp [hφ₀])
  have hψ : (HahnSeries.ofPowerSeries ℤ k).comp ψ = (aeval τ).toRingHom :=
    ringHom_ext (fun c => by simp [ψ, HahnSeries.algebraMap_apply']) (by simp [ψ, τ])
  let _ : Algebra k⟮t⟯ (LaurentSeries k) := φ₀.toRingHom.toAlgebra
  have : FiniteDimensional k⟮t⟯ K :=
    Module.finite_of_finrank_pos (hG.natDegree_eq ▸ hG.natDegree_pos)
  have hint : IsIntegral k⟮t⟯ y := .of_finite _ _
  have htop : k⟮t⟯⟮y⟯ = ⊤ := restrictScalars_injective k (by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, hG.adjoin_eq])
  have hadj : Algebra.adjoin k⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop, top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop hint hadj
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k t)) := by
    refine Function.Injective.of_comp (f := algebraMap k⟮t⟯ K) ?_
    convert transcendental_iff_injective.mp hG.transcendental using 1
    ext p
    simp
  set baseForm := G.map (aeval (R := k) (AdjoinSimple.gen k t)).toRingHom
  have hBaseFormAevalZero : aeval y baseForm = 0 := by
    rw [aeval_def, eval₂_map]
    convert hG.root using 2
    ext <;> simp
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y hBaseFormAevalZero
  have hBaseFormNeZero : baseForm ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr (ne_zero_of_natDegree_gt hG.natDegree_pos)
  have hqNeZero : q ≠ 0 := by rintro rfl; simp_all
  have hqDegZero : q.natDegree = 0 := by
    have h1 := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) hqNeZero, natDegree_map_eq_of_injective hinj,
      hG.natDegree_eq, pb.finrank, PowerBasis.ofAdjoinEqTop_dim] at h1
    omega
  have hMinpolyAevalZero : aeval (s : LaurentSeries k) (minpoly k⟮t⟯ pb.gen) = 0 := by
    have h2 : aeval (s : LaurentSeries k) baseForm = 0 := by
      rw [aeval_def, eval₂_map]
      change eval₂ (φ₀.comp (aeval (AdjoinSimple.gen k t))).toRingHom _ _ = 0
      rw [hρ, ← hψ, ← hom_eval₂, ← eval_map, hs, map_zero]
    rw [hq, eq_C_of_natDegree_eq_zero hqDegZero, map_mul, aeval_C, mul_eq_zero] at h2
    refine h2.resolve_right ?_
    rw [RingHom.algebraMap_toAlgebra]
    refine (_root_.map_ne_zero _).mpr fun h => hqNeZero ?_
    rw [eq_C_of_natDegree_eq_zero hqDegZero, h, map_zero]
  let ψ₁ := pb.lift (s : LaurentSeries k) hMinpolyAevalZero
  refine ⟨{ ψ₁.toRingHom with commutes' c := ?_ }, s, hs0, pb.lift_gen _ hMinpolyAevalZero, ?_⟩
  · change ψ₁ (algebraMap k K c) = _
    rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K, AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    exact φ₀.commutes c
  · change ψ₁ (algebraMap k⟮t⟯ K (AdjoinSimple.gen k t)) = _
    rw [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    exact hφ₀

end ArithmeticResults.HyperellipticHeights
