/- Reading edition
Shows linearity and boundedness of the shift derivation and its conjugation behaviour,
then derives chart formulas for transported operators along families of manifolds.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.C.ConjugationDerivativeEstimates

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

namespace secondCompanion2

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)

theorem shiftDerivation_sub (X Y : E n →L[ℝ] E n) : G.shiftDerivation (X - Y) = G.shiftDerivation X - G.shiftDerivation Y := by
  unfold FormFiberModel.shiftDerivation
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, map_sub, map_sub, sub_mul, sub_mul]
  abel

theorem exists_shiftDerivation_bound : ∃ C > (0 : ℝ), ∀ X : E n →L[ℝ] E n, ‖G.shiftDerivation X‖ ≤ C * ‖X‖ := by
  obtain ⟨c, hc, he⟩ : ∃ c, 0 < c ∧ ∀ ξ : E n →L[ℝ] ℂ, ‖G.e ξ‖ ≤ c * ‖ξ‖ := G.e.bound
  refine ⟨∑ j, (c * ‖coordProj2 j‖ * ‖G.a' j‖ + c * ‖conjForm (coordProj2 j)‖ * ‖G.b' j‖) + 1, by positivity, fun X => ?_⟩
  have key : ∀ (ξ : E n →L[ℝ] ℂ) (T : V →L[ℂ] V), ‖G.e (ξ ∘L X) * T‖ ≤ c * ‖ξ‖ * ‖T‖ * ‖X‖ := by
    intro ξ T
    calc ‖G.e (ξ ∘L X) * T‖ ≤ ‖G.e (ξ ∘L X)‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ c * (‖ξ‖ * ‖X‖) * ‖T‖ := mul_le_mul_of_nonneg_right ((he _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ξ X) hc.le)) (norm_nonneg _)
      _ = c * ‖ξ‖ * ‖T‖ * ‖X‖ := by ring
  calc ‖G.shiftDerivation X‖ ≤ ∑ j, (c * ‖coordProj2 j‖ * ‖G.a' j‖ + c * ‖conjForm (coordProj2 j)‖ * ‖G.b' j‖) * ‖X‖ := by
        unfold FormFiberModel.shiftDerivation
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_)
        rw [add_mul]
        exact add_le_add (key _ _) (key _ _)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem rep_of_operator_combination {Z₀ Z : KahlerManifold n} (K₀ : SectionHilbertModel G Z₀) (K : SectionHilbertModel G Z) (X₁ X₂ : K₀.S →L[ℂ] K₀.S) (e : K.S →L[ℂ] K₀.S)
    (e' : K₀.S →L[ℂ] K.S) (Y₁ Y₂ : K.S →L[ℂ] K.S) (u : K₀.S) (c : ComplexChart n Z₀.M) (y : E n) :
    G.rep (K₀.ι ((X₁ - X₂ - (2 : ℂ) • conjugateOp e e' (Y₁ + Y₂)) u)) c y = G.rep (K₀.ι (X₁ u)) c y - G.rep (K₀.ι (X₂ u)) c y -
      (2 : ℂ) • (G.rep (K₀.ι (conjugateOp e e' Y₁ u)) c y + G.rep (K₀.ι (conjugateOp e e' Y₂ u)) c y) := by
  simp only [FormFiberModel.rep, conjugateOp, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply]

variable [FiniteDimensional ℂ V]

theorem conj (h2 : PullbackActionProperties) (h3 : ContractionIdentities) {A P : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (X : E n →L[ℝ] E n) : G.Γ A * G.shiftDerivation X * G.Γ P = G.shiftDerivation (P * X * A) := by
  have h0 : X * A = A * (P * X * A) := by rw [← mul_assoc, ← mul_assoc, hr, one_mul]
  have h1 : G.Γ A * G.shiftDerivation X = G.shiftDerivation (P * X * A) * G.Γ A := ((h3 n V G).2.2.2.1 A X (P * X * A) h0).1
  have h4 : G.Γ (P * A) = G.Γ A * G.Γ P := (h2 n V G).2.1 P A
  have h5 : G.Γ 1 = 1 := (h2 n V G).1
  rw [h1, mul_assoc, ← h4, hl, h5, mul_one]

theorem chart_conjugation_shift_identity (h2 : PullbackActionProperties) (h3 : ContractionIdentities) {A P A' P' X M : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (hl' : P' * A' = 1) (hr' : A' * P' = 1) (hX : complexLinearPart3 X = complexLinearPart3 M) (w : V) :
    (G.Γ A * G.N * G.Γ P) w - (G.Γ A' * G.N * G.Γ P') w -
      (2 : ℂ) • ((G.Γ A' * G.endoAction M * G.Γ P') w + (G.Γ A' * G.beltramiBarAction M * G.Γ P') w) =
      (-I) • G.shiftDerivation (P * complexStructure3 n * A - P' * complexStructure3 n * A' - P' * (complexStructure3 n * X - X * complexStructure3 n) * A') w := by
  have hN : G.N = (-I) • G.shiftDerivation (complexStructure3 n) := (h3 n V G).2.2.2.2.1
  have hk : G.endoAction M = G.endoAction X := by unfold FormFiberModel.endoAction; rw [hX]
  have hk' : G.beltramiBarAction M = G.beltramiBarAction X := by unfold FormFiberModel.beltramiBarAction; rw [hX]
  have h5 : (-I) • G.shiftDerivation (complexStructure3 n * X - X * complexStructure3 n) = (2 : ℂ) • (G.endoAction X + G.beltramiBarAction X) :=
    ((h3 n V G).2.2.2.2.2.2.2.2.2.2.2.2 X).2.2
  have one_le_I_one : G.Γ A * G.N * G.Γ P = (-I) • G.shiftDerivation (P * complexStructure3 n * A) := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl hr]
  have three_le_two_pow_I_one : G.Γ A' * G.N * G.Γ P' = (-I) • G.shiftDerivation (P' * complexStructure3 n * A') := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl' hr']
  have one_le_Co : (2 : ℂ) • (G.Γ A' * G.endoAction X * G.Γ P' + G.Γ A' * G.beltramiBarAction X * G.Γ P') =
      (-I) • G.shiftDerivation (P' * (complexStructure3 n * X - X * complexStructure3 n) * A') := by
    rw [← conj G h2 h3 hl' hr', ← smul_mul_assoc (-I), ← mul_smul_comm (-I), h5, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul]
  have K_mul_Co_le_first_aux_constant : (2 : ℂ) • ((G.Γ A' * G.endoAction X * G.Γ P') w + (G.Γ A' * G.beltramiBarAction X * G.Γ P') w) =
      (-I) • G.shiftDerivation (P' * (complexStructure3 n * X - X * complexStructure3 n) * A') w := congrArg (fun T : V →L[ℂ] V => T w) one_le_Co
  rw [hk, hk', K_mul_Co_le_first_aux_constant, one_le_I_one, three_le_two_pow_I_one, shiftDerivation_sub, shiftDerivation_sub]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_sub]

variable {G}

theorem family_conjugation_formula (h : ExtendedLaws) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] {O : Set B}
    {Z : B → KahlerManifold n} {Z₀ : KahlerManifold n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
    {𝓢 : Set (∀ t, (Z t).M → ℂ)} {D : Set (E n × B)} {c₀ : ComplexChart n Z₀.M} {c : ∀ t : O, ComplexChart n (Z t).M}
    {φ : E n × B → E n} (hm : IsHolomorphicFamily2 O Z Z₀ Φ μ 𝓢) (hl : IsFamilyTrivialization O Z Z₀ Φ μ 𝓢 D c₀ c φ) {K₀ : SectionHilbertModel G Z₀}
    {K : ∀ t, SectionHilbertModel G (Z t)} {e : ∀ t, (K t).S →L[ℂ] K₀.S} {e' : ∀ t, K₀.S →L[ℂ] (K t).S}
    (hp : ∀ t : O, SectionsTransport K₀ (K t) (Φ t) (e t) ∧ SectionsTransport (K t) K₀ (Φ t).symm (e' t)) (t : B) (ht : t ∈ O) (y : E n)
    (hy : (y, t) ∈ D) : ∃ P : E n →L[ℝ] E n, P * fderiv ℝ (fun y' => φ (y', t)) y = 1 ∧
      fderiv ℝ (fun y' => φ (y', t)) y * P = 1 ∧ φ (y, t) ∈ (c ⟨t, ht⟩).target ∧
      ∀ X a, (K t).IntertwinesPointwise X a → ∀ u, G.rep (K₀.ι (conjugateOp (e t) (e' t) X u)) c₀ y =
        (G.Γ (fderiv ℝ (fun y' => φ (y', t)) y) * G.chartOperator a (c ⟨t, ht⟩) (φ (y, t)) * G.Γ P) (G.rep (K₀.ι u) c₀ y) := by
  have hDenom2 : y ∈ c₀.target := (hl.sub hy).1
  have hx : c₀.symm y ∈ c₀.source := c₀.map_target hDenom2
  have hxy : c₀ (c₀.symm y) = y := c₀.right_inv hDenom2
  have hs : Φ ⟨t, ht⟩ (c₀.symm y) ∈ (c ⟨t, ht⟩).source := (hl.eq ⟨t, ht⟩ y hy).1
  have hφ : c ⟨t, ht⟩ (Φ ⟨t, ht⟩ (c₀.symm y)) = φ (y, t) := (hl.eq ⟨t, ht⟩ y hy).2
  have hd : PullbackChartsSmooth (Φ ⟨t, ht⟩) := (h.classBound n Z₀ B O Z Φ μ 𝓢 hm ⟨t, ht⟩).1
  have s0 : IsOrientedSmoothChart c₀ := ((h.D1 n Z₀).1 c₀ hl.baseHolomorphic).1
  have st : IsOrientedSmoothChart (c ⟨t, ht⟩) := ((h.D1 n (Z t)).1 (c ⟨t, ht⟩) (hl.holomorphic ⟨t, ht⟩)).1
  have hbStep : IsOrientedSmoothChart (pullbackChart (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) := ((h.seriesInput n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 hd).2 _ st
  have hxb : c₀.symm y ∈ (pullbackChart (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)).source := by
    unfold pullbackChart
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, hs⟩
  have hb : pullbackChart (Φ ⟨t, ht⟩) (c ⟨t, ht⟩) (c₀.symm y) = φ (y, t) := hφ
  have hA : translateWitt c₀ (pullbackChart (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) y = fderiv ℝ (fun y' => φ (y', t)) y := by
    unfold translateWitt
    apply Filter.EventuallyEq.fderiv_eq
    have h1 : ∀ᶠ y' in 𝓝 y, (y', t) ∈ D :=
      (Continuous.prodMk_left t).continuousAt.eventually (hl.isOpen.mem_nhds hy)
    filter_upwards [h1] with y' hy'
    exact (hl.eq ⟨t, ht⟩ y' hy').2
  have l1 := ((h.D1 n Z₀).2.2.2.1 c₀ _ s0 hbStep _ ⟨hx, hxb⟩).2.2.2.2.1
  have routing_lower_bound := ((h.D1 n Z₀).2.2.2.1 _ c₀ hbStep s0 _ ⟨hxb, hx⟩).2.2.2.2.1
  rw [hxy, hA, hb] at l1 routing_lower_bound
  refine ⟨translateWitt (pullbackChart (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) c₀ (φ (y, t)), l1, routing_lower_bound, hφ ▸ (c ⟨t, ht⟩).map_source hs, fun X a ha u => ?_⟩
  have h1 := (h.EstimateFacts n V G (Z (⟨t, ht⟩ : O)) (K (⟨t, ht⟩ : O)) Z₀ K₀ (Φ ⟨t, ht⟩) hd (e t) (e' t) (hp ⟨t, ht⟩).1
    (hp ⟨t, ht⟩).2).2 X a ha (c ⟨t, ht⟩) c₀ st s0 _ hx hs u
  rw [hxy, hA, hφ] at h1
  exact h1

end secondCompanion2

theorem transported_number_operator_expansion : ExtendedLaws → transportedNumberOperatorExpansion := by
  intro h n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' hm hp s hs
  refine isLittleO_norm_right.1 ?_
  refine ((h.PointwiseNormEstimates n V G Z₀ K₀).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) (fun _ => norm_nonneg _)).1 _ fun x => ?_
  obtain ⟨D, c₀, c, φ, hl, hx, hD⟩ := hm.loc x s hs
  refine ⟨c₀, ((h.D1 n Z₀).1 c₀ hl.baseHolomorphic).1, hx, fun ε hε => ?_⟩
  obtain ⟨C, hC, hDerivative⟩ := secondCompanion2.exists_shiftDerivation_bound G
  obtain ⟨hA, hA'⟩ := h.auxIdentity n B D φ hl.isOpen hl.smooth hl.holo
  have hu : ∀ q ∈ D, IsUnit ((fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q) := by
    intro q hq
    obtain ⟨P, h1, h2, -⟩ := secondCompanion2.family_conjugation_formula h hm hl hp q.2 (hl.sub hq).2 q.1 hq
    exact ⟨⟨_, P, h2, h1⟩, rfl⟩
  filter_upwards [ConjugationDerivativeEstimates.eventually_conj_inv_taylor_bound hl.isOpen hA hu (complexStructure3 n) hD (div_pos hε hC)] with q hq u
  obtain ⟨y, t⟩ := q
  obtain ⟨hqLower, hTwoLe7, hq3⟩ := hq
  have ht : t ∈ O := (hl.sub hqLower).2
  obtain ⟨P, p1, p2, hPAux, hP⟩ := secondCompanion2.family_conjugation_formula h hm hl hp t ht y hqLower
  obtain ⟨P', p1', p2', hPs, hP'⟩ := secondCompanion2.family_conjugation_formula h hm hl hp s hs y hTwoLe7
  obtain ⟨X, hX1, hX2⟩ := hl.isVector_sum_elim ⟨s, hs⟩ y (t - s) hTwoLe7
  have hb : ‖P * complexStructure3 n * fderiv ℝ (fun y' => φ (y', t)) y - P' * complexStructure3 n * fderiv ℝ (fun y' => φ (y', s)) y -
      P' * (complexStructure3 n * X - X * complexStructure3 n) * fderiv ℝ (fun y' => φ (y', s)) y‖ ≤ ε / C * ‖t - s‖ :=
    hq3 P P' X p1 p1' (hX2.trans ((hA' (y, s) hTwoLe7).2 (t - s)).2.symm)
  have heightThreshold2 : ∀ r, (K r).IntertwinesPointwise (K r).P.N fun _ => G.N := fun r =>
    (h.PointwiseActionOperators n V G (Z r) (K r)).1 _ ((h.auxInput10 n V G (Z r)).2.2.2.1 _ List.mem_cons_self)
  have levelStepCount := h.K1 n V G (Z s) (K s) (μ s (t - s)) ((h.classBound n Z₀ B O Z Φ μ 𝓢 hm ⟨s, hs⟩).2.1 _)
  have d1 := (h.auxInput10 n V G (Z t)).2.2.1 _ (hl.holomorphic ⟨t, ht⟩) _ hPAux
  have d2 := (h.auxInput10 n V G (Z s)).2.2.1 _ (hl.holomorphic ⟨s, hs⟩) _ hPs
  have e1 := hP _ _ (heightThreshold2 t) u
  have e2 := hP' _ _ (heightThreshold2 s) u
  have e3 := hP' _ _ levelStepCount.1 u
  have hEstimate12 := hP' _ _ levelStepCount.2.1 u
  rw [d1.2.2.1] at e1
  rw [d2.2.2.1] at e2
  rw [(d2.2.2.2.2.2.2.1 _).1] at e3
  rw [(d2.2.2.2.2.2.2.1 _).2] at hEstimate12
  have key := secondCompanion2.rep_of_operator_combination G K₀ (K s) (conjugateOp (e t) (e' t) (K t).P.N) (conjugateOp (e s) (e' s) (K s).P.N) (e s) (e' s)
    ((K s).endoAction (μ s (t - s))) ((K s).beltramiBarAction (μ s (t - s))) u c₀ y
  rw [e1, e2, e3, hEstimate12] at key
  have hKey7 := key.trans (secondCompanion2.chart_conjugation_shift_identity G h.G2 h.contractionIds p1 p2 p1' p2' hX1 _)
  refine (congrArg norm hKey7).le.trans ?_
  rw [norm_smul, norm_neg, norm_I, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((hDerivative _).trans ?_) (norm_nonneg _))
  calc C * _ ≤ C * (ε / C * ‖t - s‖) := mul_le_mul_of_nonneg_left hb hC.le
    _ = ε * ‖t - s‖ := by field_simp

end ProjectiveVarieties2.OperatorModel
