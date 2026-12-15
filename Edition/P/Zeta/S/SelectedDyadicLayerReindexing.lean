/- Reading edition
Reindexes selected binary layers at β = 1/20 as shifted weights, compares their
cardinality with the full family, and establishes nonnegativity of approximation errors.
-/

module
public import P.Zeta.S.SmallIndexThresholdCounts
public import P.Zeta.D.DyadicGridProfileLayers
public import P.Zeta.C.CoordinateProjectionValuationTransfer
public import P.Zeta.S.SelectedThresholdProfileConcentration
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.SieveParams.IntegralDifferentialLift

open Classical

private def IsSelectedSegment {Φ : Type} {r h₀ : ℕ} (x : GridParameters Φ (1 / 20) r × Fin (2 ^ h₀)) : Prop :=
  (((x.1.2 : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * segmentDegree (1 / 20) r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ (1 / 20 : ℝ) * 2 ^ h₀ / 70)

private def segmentIndexEquivSelected (Φ : Type) (r h₀ : ℕ) :
    TaggedSmallIndex Φ (1 / 20) r h₀ × Fin (r + 1) ≃ {x : GridParameters Φ (1 / 20) r × Fin (2 ^ h₀) // IsSelectedSegment x} where
  toFun a := ⟨(((a.1.1, Fin.rev a.2), a.1.2.1.1), a.1.2.1.2), a.1.2.2⟩
  invFun x := ((x.1.1.1.1, (⟨(x.1.1.2, x.1.2), x.2⟩ : SmallIndexPair (1 / 20) r h₀)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨φ, ⟨⟨l, lv⟩, hk⟩⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, lv⟩, hx⟩ := x
    simp

private def selectedLayerSumEquiv (Φ : Type) (r h₀ : ℕ) :
    (TaggedSmallIndex Φ (1 / 20) r h₀ × Fin (r + 1)) ⊕ {x : GridParameters Φ (1 / 20) r × Fin (2 ^ h₀) // ¬ IsSelectedSegment x} ≃
      GridParameters Φ (1 / 20) r × Fin (2 ^ h₀) :=
  (Equiv.sumCongr (segmentIndexEquivSelected Φ r h₀) (Equiv.refl _)).trans (Equiv.sumCompl IsSelectedSegment)

private theorem selected_layers_eq_shifted_weights {h η : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) :
    (fun a => binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := r) h η) (selectedLayerSumEquiv Φ r h₀ (Sum.inl a))) =
      shiftedWeightSystem r (taggedThresholdCount η (1 / 20) r h₀ (Φ := Φ)) := by
  funext a
  obtain ⟨⟨φ, x⟩, s⟩ := a
  change binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := r) h η) (((φ, Fin.rev s), x.1.1), x.1.2) = _
  rw [selected_binary_layer_eq_shifted hh (by norm_num) (by norm_num) φ (Fin.rev s) x]
  congr 1
  simp only [reflectedIndex, Prod.mk.injEq, true_and]
  ext
  simp only [Fin.val_rev]
  omega


private theorem selected_layer_card_bounds (Φ : Type) [Fintype Φ] [Nonempty Φ] {r h₀ : ℕ} (hPowerLowerBound : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (Fintype.card (GridParameters Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) ≤
        640000 * Fintype.card (TaggedSmallIndex Φ (1 / 20) r h₀ × Fin (r + 1)) ∧
      0 < Fintype.card (TaggedSmallIndex Φ (1 / 20) r h₀ × Fin (r + 1)) := by
  have hN : 100000 ≤ 2 ^ h₀ := by exact_mod_cast hPowerLowerBound
  have hW : (segmentDegree (1 / 20) r / 400 : ℕ) ≤ segmentDegree (1 / 20) r := Nat.div_le_self _ _
  let f : Fin (segmentDegree (1 / 20) r / 400 + 1) × Fin (2 ^ h₀ / 1400) → SmallIndexPair (1 / 20) r h₀ := fun p =>
    ⟨(⟨p.1, by have := p.1.isLt; omega⟩, ⟨p.2, by have := p.2.isLt; omega⟩), by
      constructor
      · have h1 : (p.1 : ℕ) ≤ segmentDegree (1 / 20) r / 400 := by have := p.1.isLt; omega
        calc ((p.1 : ℕ) : ℝ) ≤ ((segmentDegree (1 / 20) r / 400 : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ (segmentDegree (1 / 20) r : ℝ) / 400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * segmentDegree (1 / 20) r / 20 := by ring
      · have h2 : (p.2 : ℕ) + 1 ≤ 2 ^ h₀ / 1400 := p.2.isLt
        calc ((p.2 : ℕ) : ℝ) + 1 = (((p.2 : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast h2
          _ ≤ ((2 ^ h₀ : ℕ) : ℝ) / 1400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * 2 ^ h₀ / 70 := by push_cast; ring⟩
  have hf : Function.Injective f := by
    intro p p' hpp
    have h := congrArg (fun x : SmallIndexPair (1 / 20) r h₀ => ((x.1.1 : ℕ), (x.1.2 : ℕ))) hpp
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hK := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hK ⊢
  have hΦ : 0 < Fintype.card Φ := Fintype.card_pos
  have hb : 71 ≤ 2 ^ h₀ / 1400 := by omega
  have ha : segmentDegree (1 / 20) r + 1 ≤ 400 * (segmentDegree (1 / 20) r / 400 + 1) := by omega
  have hb' : 2 ^ h₀ ≤ 1600 * (2 ^ h₀ / 1400) := by omega
  have hCardLower : (segmentDegree (1 / 20) r + 1) * 2 ^ h₀ ≤ 640000 * Fintype.card (SmallIndexPair (1 / 20) r h₀) :=
    calc (segmentDegree (1 / 20) r + 1) * 2 ^ h₀ ≤ (400 * (segmentDegree (1 / 20) r / 400 + 1)) * (1600 * (2 ^ h₀ / 1400)) :=
          Nat.mul_le_mul ha hb'
      _ = 640000 * ((segmentDegree (1 / 20) r / 400 + 1) * (2 ^ h₀ / 1400)) := by ring
      _ ≤ 640000 * Fintype.card (SmallIndexPair (1 / 20) r h₀) := Nat.mul_le_mul_left _ hK
  have hCardPos : 0 < Fintype.card (SmallIndexPair (1 / 20) r h₀) :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (by omega)) hK
  refine ⟨?_, by positivity⟩
  have hTotalCountLe : Fintype.card Φ * (r + 1) * (segmentDegree (1 / 20) r + 1) * 2 ^ h₀ ≤
      640000 * (Fintype.card Φ * Fintype.card (SmallIndexPair (1 / 20) r h₀) * (r + 1)) := by
    calc Fintype.card Φ * (r + 1) * (segmentDegree (1 / 20) r + 1) * 2 ^ h₀ =
          Fintype.card Φ * (r + 1) * ((segmentDegree (1 / 20) r + 1) * 2 ^ h₀) := by ring
      _ ≤ Fintype.card Φ * (r + 1) * (640000 * Fintype.card (SmallIndexPair (1 / 20) r h₀)) :=
          Nat.mul_le_mul_left _ hCardLower
      _ = 640000 * (Fintype.card Φ * Fintype.card (SmallIndexPair (1 / 20) r h₀) * (r + 1)) := by ring
  exact_mod_cast hTotalCountLe

private theorem local_product_epsilon_nonneg {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ}
    (s : HasLocalProductExpansion w sc h η P q D R o ε) : 0 ≤ ε := by
  obtain ⟨E, -, -, hE, -⟩ := AuxiliaryTheory.PrimeCoordinates.exists_disjoint_uniform_copy (Box q) ∅
  have h1 := s.controlled_approx_of_same_point E hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

private theorem dominance_delta_nonneg {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → WeightSystem} {qs : ℕ} [NeZero qs]
    {y : StructuralData w (Box fun _ : σ => qs)} {δ : ℝ}
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hS : HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc)
    (hPolySpec9 : ∀ α, (P α).withinBounds m k₀ k₁) (hLogQLeU2 : Real.log qs + 30 * Real.log sc.T ≤ U)
    (hlo : lo + 30 * Real.log sc.T ≤ U) (hA : PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) y lo U δ) : 0 ≤ δ := by
  have hPowerLowerBound : (2 : ℝ) ≤ 10 ^ 5000 :=
    calc (2 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hTwoLeT : (2 : ℝ) ≤ sc.T := le_trans hPowerLowerBound hT.1
  have hTPos : 0 < sc.T := by linarith
  have hLogLe41 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hTwoLeT
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqs : (1 : ℝ) ≤ qs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne qs)
  have hlq : 0 ≤ Real.log qs := Real.log_nonneg hqs
  set a := max lo (Real.log qs + 10 * Real.log sc.T) with ha
  have ha0 : 0 ≤ a := le_max_of_le_right (by linarith)
  have haU : a ≤ U - Real.log 2 := max_le (by linarith) (by linarith)
  have hOneLeExpA : 1 ≤ Real.exp a := Real.one_le_exp ha0
  set Q₀ : ℕ := ⌈Real.exp a⌉₊ with hQ3
  have hExpALeQ : Real.exp a ≤ Q₀ := Nat.le_ceil _
  have hQPos : (0 : ℝ) < Q₀ := lt_of_lt_of_le (by linarith) hExpALeQ
  have : NeZero Q₀ := ⟨by exact_mod_cast hQPos.ne'⟩
  have hQLeTwoExpA : (Q₀ : ℝ) ≤ 2 * Real.exp a := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hALeLogQ : a ≤ Real.log Q₀ := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) hExpALeQ
  have hLogQLeU : Real.log Q₀ ≤ U := by
    calc Real.log Q₀ ≤ Real.log (2 * Real.exp a) := Real.log_le_log hQPos hQLeTwoExpA
      _ = Real.log 2 + a := by rw [Real.log_mul (by norm_num) (Real.exp_pos a).ne', Real.log_exp]
      _ ≤ U := by linarith
  have hQsTPowLeQ : (qs : ℝ) * sc.T ^ 10 ≤ Q₀ := by
    have hpos : 0 < (qs : ℝ) * sc.T ^ 10 := by positivity
    have hLogQsTPowLeA : Real.log ((qs : ℝ) * sc.T ^ 10) ≤ a := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      exact le_max_right _ _
    calc (qs : ℝ) * sc.T ^ 10 = Real.exp (Real.log ((qs : ℝ) * sc.T ^ 10)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr hLogQsTPowLeA
      _ ≤ Q₀ := hExpALeQ
  have hLoLeLogQ : lo ≤ Real.log Q₀ := (le_max_left _ _).trans hALeLogQ
  have hU' : Real.log Q₀ ≤ U + 30 * Real.log sc.T := by linarith
  have J : ∀ α, w.VanishingWeights sc Q₀ (boundedStepFamily h η P α) := fun α =>
    Classical.choice ((hS (P α) (hPolySpec9 α)).1 Q₀ hLoLeLogQ hU')
  have hAJ := hA (fun _ => Q₀) (fun _ => hQsTPowLeQ) (fun _ => ⟨hLoLeLogQ, hLogQLeU⟩) J
  obtain ⟨E, -, -, hE, -⟩ := AuxiliaryTheory.PrimeCoordinates.exists_disjoint_uniform_copy ((Box fun _ : σ => Q₀) × Box fun _ : σ => qs) ∅
  have h1 := hAJ.2 (fun o => (E o).1) (fun o => (E o).2) hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

theorem selected_layer_expansion_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {r h₀ : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ deltaR : ℝ},
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η r k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := r) h η) α).withinBounds r k₀ k₁) →
    0 < h → 1 ≤ r → (10 : ℝ) ^ 5 ≤ 2 ^ h₀ →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (Fintype.card (GridParameters Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card (GridParameters Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log qs + 30 * Real.log sc.T ≤ U → lo + (c + 60 + 30 * h₀) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : HasLocalProductExpansion w sc h η (binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := r) h η)) (fun _ => qs) D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (shiftedWeightSystem r (taggedThresholdCount η (1 / 20) r h₀ (Φ := Φ))) (fun _ => qs)
          (D + S₁ ^ 6 * Real.log S) (R + deltaR) (o + 2 * deltaR) (800 * ε + o₁ sc),
        ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := r) h η))) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η r (taggedThresholdCount η (1 / 20) r h₀ (Φ := Φ))) s'.y lo (U - 10 * Real.log sc.T)
            (800 * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := ZetaTheory.WeightedStepFiberCompatibility.exists_left_projection_transfer
  refine ⟨c, ?_⟩
  intro w sc h η k₀ k₁ lo U zc z r h₀ Φ _ _ _ qs _ D R o ε S S₁ deltaR hT he hS hPolySpec9 hh hr hPowerLowerBound hCond hqz hz hzLower2 hcard
    hParam11 hR hSRel hD hLogQLeU2 hLoLePrime hUT s
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLogLe41 : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hcNonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hloc : lo + ((c : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc' : (c : ℝ) + 30 ≤ (c : ℝ) + 60 + 30 * (h₀ : ℝ) := by
      have hh0Nonneg : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
      linarith
    linarith [mul_le_mul_of_nonneg_right hc' hLogLe41]
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (30 : ℝ) ≤ (c : ℝ) + 30) hLogLe41]
  obtain ⟨count, hpos⟩ := selected_layer_card_bounds Φ (r := r) hPowerLowerBound
  obtain ⟨s₁, -, hsSpec⟩ := hc (selectedLayerSumEquiv Φ r h₀) hT he hS hPolySpec9 (fun _ => hCond) (fun _ => hqz) hz hcard hParam11 hR
    hSRel hD (fun _ => hLogQLeU2) hloc hzLower2 hUT hpos s
  have hsq : Real.sqrt ((Fintype.card (GridParameters Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (TaggedSmallIndex Φ (1 / 20) r h₀ × Fin (r + 1))) ≤ 800 := by
    have hp : (0 : ℝ) < Fintype.card (TaggedSmallIndex Φ (1 / 20) r h₀ × Fin (r + 1)) := by exact_mod_cast hpos
    calc _ ≤ Real.sqrt 640000 := Real.sqrt_le_sqrt ((div_le_iff₀ hp).mpr count)
      _ = 800 := by rw [show (640000 : ℝ) = 800 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hε : 0 ≤ ε := local_product_epsilon_nonneg s
  obtain ⟨s₂, hy₂⟩ := HasLocalProductExpansion.congr_weights_preserving_y (selected_layers_eq_shifted_weights (η := η) (h₀ := h₀) (Φ := Φ) hh) s₁
  obtain ⟨s₃, hsMono⟩ := HasLocalProductExpansion.mono (ε' := 800 * ε + o₁ sc) le_rfl le_rfl le_rfl
    (by nlinarith [Real.sqrt_nonneg ((Fintype.card (GridParameters Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (TaggedSmallIndex Φ (1 / 20) r h₀ × Fin (r + 1)))]) s₂
  refine ⟨s₃, fun δ hδ => ?_⟩
  have hDeltaNonneg : 0 ≤ δ := dominance_delta_nonneg hT hS hPolySpec9 hLogQLeU2 hlo hδ
  have h1 := hsSpec δ hδ
  rw [hsMono, hy₂]
  have hst : boundedStepFamily h η (fun a => binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := r) h η)
      (selectedLayerSumEquiv Φ r h₀ (Sum.inl a))) = shiftedBoundedStep h η r (taggedThresholdCount η (1 / 20) r h₀ (Φ := Φ)) := by
    rw [selected_layers_eq_shifted_weights hh]; rfl
  rw [hst] at h1
  exact dominance_mono_upper_error le_rfl (by nlinarith [Real.sqrt_nonneg ((Fintype.card (GridParameters Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (TaggedSmallIndex Φ (1 / 20) r h₀ × Fin (r + 1)))]) h1

end ZetaTheory.SieveParams.towerOutputBound
