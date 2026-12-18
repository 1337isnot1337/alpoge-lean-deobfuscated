/- Reading edition
Extends a Uniform2 family independent of a map by one coordinate and proves
BoxAverageEstimate assuming ShearedInterpolationEstimate and ShearedChainTransferBound.
Combining the averaged δ + 1/2 chain-shift bound with two 2/t bounds gives δ + 2.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace BoxAverageEstimate

theorem exists_nondegenerate_indep_succ {N n : ℕ} [NeZero N] {Δ : Type} {E : SampleDomain → Fin n → ZMod N} {Z : SampleDomain → Δ} (hE : Uniform2 E)
    (hi : Indep E Z) : ∃ E' : SampleDomain → Fin (n + 1) → ZMod N, Uniform2 E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := exists_uniform_indep (ZMod N) (hE.1.pair2 hi.2.1)
  have hFE : Indep F E := hFi.mono (Locality.factors_through_self F) (Locality.fst_factors_through_pair E Z)
  have hu : Uniform2 (pair2 E F) := uniform_pair_iff.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (pair2 E F) Z := (hFi.pair_reassoc hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (Locality.factors_through_self Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (pair2 E F ω), Locality.uniform_comp_equiv hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (Locality.factors_through_self Z), fun ω a => ?_⟩
  simp [e, pair2]

end BoxAverageEstimate

theorem box_average_estimate (hCoordTransfer : ShearedInterpolationEstimate) (hPointwiseEstimate3 : ShearedChainTransferBound) : BoxAverageEstimate := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq hParameter hη hI hu hA hk hlk hV hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.box_endpoints i).1]
      exact hI i (by omega)
    · rw [(c.box_endpoints i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, Invariant2 (restrictTo I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).reindex2 (v a)).mono hsub).inv2).2 ω ω' e
  have hCastZModInjective : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have hCastClosureInjective : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hCastZModInjective ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨fixed_smul (fixed_by_stabilizer_eval_int hCastClosureInjective label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', hEPrime, hi', hEPrimeAux2⟩ := BoxAverageEstimate.exists_nondegenerate_indep_succ hE hi
  have hf : determinedBy (fun ω (a : Fin (n + 1)) => project2 (p ^ n) (lift2 (c.X a)) ω) (restrictTo I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [project2, lift2, BoxChain.X, coord2, restrictTo] at h ⊢
    rw [h]
  have hShiftedE : Uniform2 (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) := (TowerApproximation.shift hEPrime hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) (restrictTo I) := (TowerApproximation.shift hEPrime hi' hf).2
  have s0 : shearAndTruncate E' i 0 = E := by
    funext ω a
    simp [shearAndTruncate, hEPrimeAux2]
  have hShiftedAtZero : shearAndTruncate (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) i 0 =
      fun ω a => E ω a + project2 (p ^ n) (lift2 (c.X a)) ω := by
    funext ω a
    simp [shearAndTruncate, hEPrimeAux2]
  have ht : 0 < t := by linarith [hN.logModulusBounds.2.1]
  have one := hCoordTransfer L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hCastZModInjective hEPrime hi' label
  have two := hCoordTransfer L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hCastZModInjective hShiftedE hi'' label
  rw [s0] at one
  rw [hShiftedAtZero] at two
  have hEvalDistLeSum := dist_eval_int_le_sum p hCastClosureInjective
    (fun a => scaledLevelSum L n (shearAndTruncate (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => scaledLevelSum L n (shearAndTruncate E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    hPointwiseEstimate3 L c i (v a) hN hP hq hParameter hI hu hA (hV a) hEPrime hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • fiberInterpInt p (fun a => (v a : ℤ)) (fun a =>
        scaledLevelSum L n (shearAndTruncate (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • fiberInterpInt p (fun a => (v a : ℤ)) (fun a =>
        scaledLevelSum L n (shearAndTruncate E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hKPos]
    exact hEvalDistLeSum.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.logModulusBounds.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end ArithmeticCore.E.PreliminaryApproximation
