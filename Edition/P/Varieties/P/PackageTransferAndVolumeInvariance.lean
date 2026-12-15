/- Reading edition
Compares Hodge-type pairings across isomorphic packages, shows some Lefschetz power
pairing is nonzero, and combines model hypotheses to prove that total volumes agree under
suitable homeomorphisms.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
noncomputable section
open MeasureTheory Complex
open scoped InnerProductSpace ComplexOrder
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel.VolumeEquality
theorem pairing_power_eq_of_isomorphism {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : HodgePackage S} {P₀ : HodgePackage S₀}
    (a : P.HodgePackageAxioms) (a₀ : P₀.HodgePackageAxioms) {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (i : P.IsPackageIso P₀ e e') (hDiffSmall : HodgePackage.IsAnticommutatorBoundary P₀.d (conjugateOp e e' P.L - P₀.L))
    {v : S} (hWitness : P.d v = 0) (k : ℕ) : P.Q v ((P.L ^ k) v) = P₀.Q (e v) ((P₀.L ^ k) (e v)) := by
  obtain ⟨w, hw⟩ := hDiffSmall
  have h : P.d ((P.L ^ k) v) = 0 ∧ ∃ u, e ((P.L ^ k) v) = (P₀.L ^ k) (e v) + P₀.d u := by
    induction k with
    | zero => exact ⟨hWitness, 0, by simp⟩
    | succ k ih =>
      obtain ⟨c, u, hu⟩ := ih
      have h1 : P.L (P.d ((P.L ^ k) v)) = P.d (P.L ((P.L ^ k) v)) := LinearMap.congr_fun a.hCommLd.eq _
      have h2 : P₀.L (P₀.d u) = P₀.d (P₀.L u) := LinearMap.congr_fun a₀.hCommLd.eq _
      have h3 : e (P.L (e' (e ((P.L ^ k) v)))) - P₀.L (e ((P.L ^ k) v)) = P₀.d (w (e ((P.L ^ k) v))) + w (P₀.d (e ((P.L ^ k) v))) :=
        LinearMap.congr_fun hw _
      rw [i.left, ← i.d, c, map_zero, map_zero, add_zero, sub_eq_iff_eq_add'] at h3
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      refine ⟨by rw [← h1, c, map_zero], P₀.L u + w (e ((P.L ^ k) v)), ?_⟩
      rw [h3, map_add P₀.d, ← h2, ← add_assoc, ← map_add, ← hu]
  obtain ⟨-, u, hu⟩ := h
  have s := a₀.dSkewAdj (e v) u
  rw [← i.d, hWitness, map_zero, HodgePackage.Q, inner_zero_left, zero_eq_neg, HodgePackage.Q] at s
  rw [← i.Q, hu, HodgePackage.Q, HodgePackage.Q, map_add, inner_add_right, s, add_zero]

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : FormFiberModel n V}
theorem nz (H : BaseLaws2) (G : FormFiberModel n V) : ∃ k, G.q G.pairing_gamma_eq_det_mul ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul) ≠ 0 := by
  by_contra! z
  obtain ⟨-, -, d0, -, hN, hh, -⟩ := H.contractionIds n V G
  obtain ⟨sl, hDiffSmall, -⟩ := H.lefschetzTriple n V G 1 Matrix.PosDef.one
  have v0 : G.pairing_gamma_eq_det_mul ≠ 0 := fun e => by simpa [e] using G.top_pairing_self_eq_one
  let W := Submodule.span ℂ (Set.range fun k => (G.L 1 ^ k) G.pairing_gamma_eq_det_mul)
  have st : ∀ X : V →L[ℂ] V, (∀ k, X ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul) ∈ W) → ∀ u ∈ W, X u ∈ W := fun X h =>
    (Submodule.span_le (p := W.comap X.toLinearMap)).2 (Set.range_subset_iff.2 h)
  have m : ∀ k, (G.L 1 ^ k) G.pairing_gamma_eq_det_mul ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hPowSucc : ∀ k, (G.L 1 ^ (k + 1)) G.pairing_gamma_eq_det_mul = G.L 1 ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul) := fun k => by rw [pow_succ']; rfl
  have hLStable := st (G.L 1) fun k => hPowSucc k ▸ m (k + 1)
  have hNStable := st G.N fun k => by
    have : G.N ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul) = (G.L 1 ^ k) (G.N G.pairing_gamma_eq_det_mul) := ContinuousLinearMap.ext_iff.1 (hDiffSmall.pow_right k).eq _
    rw [this, hN, ContinuousLinearMap.smul_apply, d0, smul_zero, map_zero]
    exact zero_mem _
  have sh := st G.h fun k => by
    induction k with
    | zero =>
      rw [hh, ContinuousLinearMap.sub_apply]
      exact sub_mem ((d0 _).symm ▸ zero_mem _ : G.shiftDerivation _ G.pairing_gamma_eq_det_mul ∈ W) (W.smul_mem _ (m 0))
    | succ k ih =>
      have : G.h (G.L 1 ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul)) - G.L 1 (G.h ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul)) = (2 : ℂ) • G.L 1 ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul) :=
        ContinuousLinearMap.ext_iff.1 sl.hL _
      rw [hPowSucc, sub_eq_iff_eq_add.1 this]
      exact add_mem (W.smul_mem _ (hLStable _ (m k))) (hLStable _ ih)
  have hLambdaStable := st (G.Λ 1) fun k => by
    induction k with
    | zero => simp [FormFiberModel.Λ, FormFiberModel.a', FormFiberModel.conjLinearPart, G.annihilateVacuum]
    | succ k ih =>
      have : G.L 1 (G.Λ 1 ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul)) - G.Λ 1 (G.L 1 ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul)) = G.h ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul) :=
        ContinuousLinearMap.ext_iff.1 sl.hBracket2 _
      rw [hPowSucc, ← sub_eq_iff_comm.1 this]
      exact sub_mem (hLStable _ ih) (sh _ (m k))
  have hTMem : ∀ j, (G.T 1 ^ j) G.pairing_gamma_eq_det_mul ∈ W := fun j => by
    induction j with
    | zero => exact m 0
    | succ j ih =>
      rw [pow_succ']
      exact add_mem (hNStable _ ih) (W.smul_mem _ (sub_mem (hLStable _ ih) (hLambdaStable _ ih)))
  have sp : ∀ p : Polynomial ℂ, Polynomial.aeval (G.T 1) p G.pairing_gamma_eq_det_mul ∈ W := fun p => by
    rw [Polynomial.aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (hTMem j)
  have sσ : G.σ 1 G.pairing_gamma_eq_det_mul ∈ W := by
    rw [FormFiberModel.σ, alternatingProjectorSum, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (sp _)
  have : G.q G.pairing_gamma_eq_det_mul (G.σ 1 G.pairing_gamma_eq_det_mul) = 0 := (Submodule.span_le (p := LinearMap.ker (G.q G.pairing_gamma_eq_det_mul).toLinearMap)).2 (Set.range_subset_iff.2 z) sσ
  simpa [this] using (H.hodgeSign n V G 1 Matrix.PosDef.one).2.2.1 _ v0
theorem point2 (H : BaseLaws2) {g : SquareMatrix n} (hg : g.PosDef) (k : ℕ) : G.q G.pairing_gamma_eq_det_mul ((G.L g ^ k) G.pairing_gamma_eq_det_mul) / g.det = G.q G.pairing_gamma_eq_det_mul ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul) := by
  obtain ⟨-, -, A, -, hAProp, -, -, -, dA, rfl⟩ := (H.hGNonneg8 n).2.1 g hg
  obtain ⟨-, d, l, -⟩ := (H.lefschetzTriple n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A hAProp dA.ne'
  have e : G.Γ A ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul) = (G.L (pull A 1) ^ k) (G.Γ A G.pairing_gamma_eq_det_mul) := ContinuousLinearMap.ext_iff.1 (SemiconjBy.pow_right l k) _
  have q := (H.G2 n V G).2.2.2.2.1 A G.pairing_gamma_eq_det_mul ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul)
  rw [e, G.fixVacuum] at q
  rw [q, d, Matrix.det_one, mul_one, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 dA.ne')]
theorem exists_primitive_class_pairing (H : ChartAnalysisLaws) {Z : KahlerManifold n} (K : SectionHilbertModel G Z) : ∃ v : K.S, (K.ι v = fun _ => G.pairing_gamma_eq_det_mul) ∧ K.P.d v = 0 ∧
    ∀ k, K.P.Q v ((K.P.L ^ k) v) = K.μ.real Set.univ • G.q G.pairing_gamma_eq_det_mul ((G.L 1 ^ k) G.pairing_gamma_eq_det_mul) := by
  have r : ∀ c : ComplexChart n Z.M, G.rep (fun _ => G.pairing_gamma_eq_det_mul) c = fun _ => G.pairing_gamma_eq_det_mul := fun c => funext fun y => G.fixVacuum _
  obtain ⟨v, hWitness⟩ := (K.range fun _ => G.pairing_gamma_eq_det_mul).2 fun x => ⟨_, Z.holomorphic x, mem_chart_source _ x, .of_forall fun y => r _ ▸ contDiffAt_const⟩
  obtain ⟨hKProp, -, -, -, -, -, -, hGProp, -⟩ := H.PointwiseActionOperators n V G Z K
  have hLMem : K.IntertwinesPointwise K.P.L fun x => G.L (Z.g x) := hKProp _ ((H.auxInput10 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  refine ⟨v, hWitness, K.inj ((K.d_eq v).trans (funext fun x => ?_)), fun k => ?_⟩
  · simp [hWitness, FormFiberModel.standardPencilAt, r, FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, holomorphicPartial, antiholomorphicPartial]
  · have a : ∀ x, K.ι ((K.P.L ^ k) v) x = (G.L (Z.g x) ^ k) G.pairing_gamma_eq_det_mul := fun x => by
      induction k with
      | zero => exact congrFun hWitness x
      | succ k ih => rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, hLMem, ih, ContinuousLinearMap.mul_apply]
    simp only [hGProp, a, hWitness, point2 H.toBaseLaws2 (Z.pos _), integral_const]
theorem total_volume_eq (H : ExtendedLaws) {Z₀ Z : KahlerManifold n} (K₀ : SectionHilbertModel G Z₀) (K : SectionHilbertModel G Z) (Φ : Z₀.M ≃ₜ Z.M) (d : PullbackChartsSmooth Φ) (c : PreservesKahlerClass Φ) :
    K₀.μ.real Set.univ = K.μ.real Set.univ := by
  obtain ⟨e, he, -⟩ := H.harmonicTransfer n V G Z K Z₀ K₀ Φ d
  obtain ⟨e', hESpec, -⟩ := H.harmonicTransfer n V G Z₀ K₀ Z K Φ.symm ((H.seriesInput n Z₀ Z Φ).1 d).1
  obtain ⟨v, v1, v2, v3⟩ := exists_primitive_class_pairing H.toChartAnalysisLaws K
  obtain ⟨v₀, hv0Mem, -, hv0Last⟩ := exists_primitive_class_pairing H.toChartAnalysisLaws K₀
  obtain ⟨k, hk⟩ := nz H.toChartAnalysisLaws.toBaseLaws2 G
  have ev : e v = v₀ := K₀.inj (funext fun x => by
    have := he _ ((H.D1 n Z).1 _ (Z.holomorphic (Φ x))).1 v (pullbackChart Φ (chartAt (E n) (Φ x)) x) (mem_chart_target _ (Φ x))
    rw [(((H.D2 n V G Z₀).1 (K₀.ι (e v)) x).2 _ (d (Φ x)) ⟨trivial, mem_chart_source _ (Φ x)⟩).1, this, v1, hv0Mem, FormFiberModel.rep, G.fixVacuum, G.fixVacuum])
  have := pairing_power_eq_of_isomorphism ((H.modelsExist n V G Z).2 K).1.1 ((H.modelsExist n V G Z₀).2 K₀).1.1 (H.EstimateFacts n V G Z K Z₀ K₀ Φ d e e' he hESpec).1
    (H.OperatorBounds n V G Z K Z₀ K₀ Φ d e e' he hESpec c) v2 k
  rw [ev, v3, hv0Last] at this
  exact (smul_left_injective ℝ hk this).symm
end ProjectiveVarieties2.OperatorModel.VolumeEquality
