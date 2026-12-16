/- Reading edition
Extend the fibre interpolation formula from scaled indicators to admissible
weights by measurable approximation. For independent vectors d and d′, realize
their pencil as the standard projective line in a transported family.
-/

module

public import P.PrimeCoordinates.A.AdmissibleProjectiveFieldNorms
public import P.PrimeCoordinates.L.LipschitzInterpolationCoefficients

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedProjectiveInterpolation
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

def interpField (γ : ℝ → ℝ≥0) : M.F := field B (hom (baseCoeff N) γ) fun t => hom (pointCoeff N s t) γ
def weightTarget (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := uniformLimitSlopeMap N (γ μ / μ.toNNReal) s

theorem admissibleScale_of_eq_on_support (hγ : isAdmissibleWeight p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    AdmissibleScale (weightTarget N s γ') (hom (baseCoeff N) γ) fun t => hom (pointCoeff N s t) γ where
  base := (baseCoeff_lipschitz N).admissible_hom hγ
  point_admissible t := (pointCoeff_lipschitz N s t).admissible_hom hγ
  supp t μ h0 := by rw [weightTarget, ← h μ (target_eq_of_hom_pointCoeff_ne_zero N s t h0).1, (target_eq_of_hom_pointCoeff_ne_zero N s t h0).2]
theorem admissibleScale_weightTarget (hγ : isAdmissibleWeight p γ) : AdmissibleScale (weightTarget N s γ) (hom (baseCoeff N) γ) fun t => hom (pointCoeff N s t) γ :=
  admissibleScale_of_eq_on_support N s hγ fun _ _ => rfl
theorem admissibleScales_of_disjoint (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    AdmissibleScale (weightTarget N s (γ + γ')) (hom (baseCoeff N) γ) (fun t => hom (pointCoeff N s t) γ) ∧
      AdmissibleScale (weightTarget N s (γ + γ')) (hom (baseCoeff N) γ') fun t => hom (pointCoeff N s t) γ' :=
  ⟨admissibleScale_of_eq_on_support N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    admissibleScale_of_eq_on_support N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
theorem interpField_add_of_disjoint (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    interpField B N s (γ + γ') = interpField B N s γ ⊞₂ interpField B N s γ' := by
  have parts := admissibleScales_of_disjoint N s hγ hγ' h0
  simp only [interpField, (baseCoeff_lipschitz N).hom_add_of_disjoint h0, (pointCoeff_lipschitz N s _).hom_add_of_disjoint h0]
  exact parts.1.field_add B parts.2
theorem interpField_smul_indicator {I : Set ℝ} (hγ : isAdmissibleWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    interpField B N s (ω • γ) = baseCoeff N ω • V B γ ⊞₂ uniformLimitDensity N ω • projectivePoint B γ (uniformLimitSlopeMap N ω s) := by
  have hHomSmul : ∀ t, hom (pointCoeff N s t) (ω • γ) = pointCoeff N s t ω • γ := fun t => hI ▸ hom_smul_indicator _ (pointCoeff_lipschitz N s t).zero ω I
  have hBaseHomSmul : hom (baseCoeff N) (ω • γ) = baseCoeff N ω • γ := hI ▸ hom_smul_indicator _ (baseCoeff_lipschitz N).zero ω I
  rw [interpField, (admissibleScale_weightTarget N s (hγ.smul ω)).field_eq_of_single_point_support B (s := uniformLimitSlopeMap N ω s) fun u hu μ _ => by simp [hHomSmul, pointCoeff, hu.symm],
    hBaseHomSmul, hHomSmul, V_smul B hγ, projectivePoint, B.F_smul_weight hγ _ (projectiveVector_ne_zero _)]
  simp [pointCoeff]
theorem dist_interpField_le (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (interpField B N s γ) (interpField B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have hHomDiff : ∀ f, ZeroPreservingLipschitz N.card f → ∀ μ ∈ Set.Ico 1 (p : ℝ), |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    fun f hf μ hμ => (hf.hom_lipschitz_of_pos (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (admissibleScale_weightTarget N s hγ).dist_field_le B (admissibleScale_weightTarget N s hγ') (by positivity) (hHomDiff _ (baseCoeff_lipschitz N))
    fun t => hHomDiff _ (pointCoeff_lipschitz N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.isCancelledAll (y v))
def HasInterpolationFormula (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  fibreInterp p N (fun v => projectivePoint B γ v ⊞₂ y v) s = interpField B N s γ ⊞₂ fibreInterp p N y s

theorem interpolationFormula_zero : HasInterpolationFormula B N s y 0 := by
  have h0 : isAdmissibleWeight p 0 := .const 0
  have hInterpZero := interpField_smul_indicator B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [_root_.zero_smul, (baseCoeff_lipschitz N).zero, uniformLimitDensity_zero, MetricCone.zero_smul2, MetricCone.zero_smul2, box_zero] at hInterpZero
  rw [HasInterpolationFormula, hInterpZero, zero_box]
  exact projective_op_congr N s fun v _ => by rw [projectivePoint, F_eq_zero_of_zero_on_interval B h0 (projectiveVector_ne_zero v) fun _ _ => rfl, zero_box]
include hy
theorem HasInterpolationFormula.add_disjoint_smul_indicator {I : Set ℝ} (hγ : isAdmissibleWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : HasInterpolationFormula B N s y γ') : HasInterpolationFormula B N s y (ω • γ + γ') := by
  have hDisjointProd : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have hRatioAdd : ∀ v ∈ N, projectivePoint B (ω • γ + γ') v ⊞₂ y v = ω • projectivePoint B γ v ⊞₂ (projectivePoint B γ' v ⊞₂ y v) := fun v hvMem => by
    have mem : ∀ β, isAdmissibleWeight p β → projectivePoint B β v ∈ orthogonalCore (projectivePairs B fun _ => v) := fun β hβ =>
      (projectivePairs_compatible B _).fst_mem_orthogonalCore (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [projectivePoint, B.F_add_weight (hγ.smul ω) hγ' (projectiveVector_ne_zero v), ← B.F_smul_weight hγ ω (projectiveVector_ne_zero v)]
    exact orthogonalCore.box_assoc2 (mem _ (hγ.smul ω)) (orthogonalCore.orthogonalToFamily (mem _ hγ')) (orthogonalToFamily_of_cancelled (hy v hvMem) _)
  have parts := admissibleScales_of_disjoint N s (hγ.smul ω) hγ' hDisjointProd
  rw [HasInterpolationFormula, projective_op_congr N s hRatioAdd,
    fibreInterp_scaled_indicator_add hγ hI ω N fun v hvMem => (nonneg_grams_point_of_disjoint hγ' hγ h0 v).box (nonneg_grams_of_cancelled hγ (hy v hvMem)), h,
    interpField_add_of_disjoint B N s (hγ.smul ω) hγ' hDisjointProd, ← baseCoeff, ← interpField_smul_indicator B N s hγ hI]
  exact (orthogonalCore.box_assoc2 (parts.1.field_mem_orthogonalCore B) (orthogonalCore.orthogonalToFamily (parts.2.field_mem_orthogonalCore B))
    (orthogonalToFamily_of_cancelled (B.isFibreClosedCone_cancelled.fib N y s hy) _)).symm
theorem interpolationFormula_simple_weight {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    isAdmissibleWeight p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      HasInterpolationFormula B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, interpolationFormula_zero B N s⟩
  | succ n ih =>
    have hIndAdmissible : isAdmissibleWeight p ((κ ⁻¹' {n}).indicator Real.toNNReal) := isAdmissibleWeight.id2.indicator3 (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(hIndAdmissible.smul _).add ih.1, HasInterpolationFormula.add_disjoint_smul_indicator B N s hy hIndAdmissible rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

omit hy [Fact p.Prime] in
theorem exists_measurable_weight_approx (hγ : isAdmissibleWeight p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have hDeltaPos : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right hDeltaPos.le hμ.1
  · have pos : 0 < δ * μ := mul_pos hDeltaPos (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le hDeltaPos.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

theorem interpolationFormula_of_admissible (hγ : isAdmissibleWeight p γ) : HasInterpolationFormula B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have hDistBound : ∀ δ : ℝ≥0, 0 < δ →
      dist (fibreInterp p N (fun v => projectivePoint B γ v ⊞₂ y v) s) (interpField B N s γ ⊞₂ fibreInterp p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := exists_measurable_weight_approx hγ hδ
    obtain ⟨hγ', e⟩ := interpolationFormula_simple_weight B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have close : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (fibreInterp p N (fun v => projectivePoint B γ v ⊞₂ y v) s) (fibreInterp p N (fun v => projectivePoint B γ' v ⊞₂ y v) s) ≤
        N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (dist_projective_op_le_sum N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (dist_box_le_add_dist _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact dist_embed_le_sqrt_sum B hγ hγ' (projectiveVector_ne_zero v) (by positivity) close
    have h₂ := (dist_box_le_add_dist (interpField B N s γ) (fibreInterp p N y s) (interpField B N s γ') (fibreInterp p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := dist_interpField_le B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall hDistBound))

omit hy in
theorem fibreInterp_eq_interpField (hγ : isAdmissibleWeight p γ) : fibreInterp p N (projectivePoint B γ) s = interpField B N s γ := by
  have := interpolationFormula_of_admissible B N s (y := fun _ => 0) (fun _ _ => B.isFibreClosedCone_cancelled.cone.zero) hγ
  simpa only [HasInterpolationFormula, box_zero, fibreInterp_zero] using this

omit hy in
theorem exists_renaming_transport {d d' : CoordSpace p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : TransportedFamily p M, B'.m = B.m ∧
    (∀ y, B.isCancelledAll y → B'.isCancelledAll y) ∧ ∀ γ, isAdmissibleWeight p γ → ∀ v, B.F γ (pencilLine p d d' v) = projectivePoint B' γ v := by
  obtain ⟨φ, fin, dual⟩ := exists_admissible_dual_forms _ hd
  obtain ⟨g, hg⟩ := finitaryGL.exists_map_dual_frame _ φ fin dual
  let B' : TransportedFamily p M :=
    { B with φ := B.φ.comp (B.a.hom g), size2 := fun ι _ S => (B.size2 ι _).trans (B.a.size2 g ι S) }
  have hF : ∀ γ, isAdmissibleWeight p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v hvNeZero => by
    rw [F_eq_map_weight B' hγ, F_eq_map_weight B hγ, ← EquivariantFiltrationPair.F_equivariant _ g v hvNeZero]; rfl
  have hH : ∀ γ, isAdmissibleWeight p γ → ∀ ψ, IsAdmissibleForm p ψ → B'.H γ ψ = B.H γ (dualAction g ψ) := fun γ hγ ψ hψ => by
    rw [H_eq_map_weight B' hγ, H_eq_map_weight B hγ, ← EquivariantFiltrationPair.G_equivariant _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ hEvalNe => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => hEvalNe (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.dualAction g) (by simpa using hEvalNe)
  · have h₀ : g.1 (e p 0) = d := (hg 0).1
    have h₁ : g.1 (e p 1) = d' := (hg 1).1
    rw [projectivePoint, hF γ hγ _ (projectiveVector_ne_zero v)]
    induction v <;> simp [pencilLine, projectiveVector, h₀, h₁]

end AuxiliaryTheory.PrimeCoordinates.WeightedProjectiveInterpolation
