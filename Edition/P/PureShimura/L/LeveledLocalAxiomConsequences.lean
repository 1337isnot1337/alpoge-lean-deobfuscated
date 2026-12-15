/- Reading edition
Defines the leveled form of the local axioms at the full lattice, derives it from the
uniqueness inputs, and combines it with lift inputs to obtain split height descent and
ring data.
-/

import P.PureShimura.F.FullLatticeAxiomPackaging
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrobeniusLiftStripStatements
import P.PureShimura.L.LeveledLocalAxiomsFromUniqueness
import P.PureShimura.E.EnvironmentLevelLiftingAndAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix X
abbrev LeveledLocalAxioms : Prop := LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e => AutomorphyHypothesis p e.H e.μ ⊤
theorem leveled_axioms_of_uniqueness (ty : ParallelTransportUnique) (fb : FrobeniusStructureUnique) (hgZero2 : GaugeNormalFormUnique) : LeveledLocalAxioms := PureShimura2.LatticeModel.X.LevelledUniform.up ( (lift_from_weight_family (leveled_local_axioms_of_uniqueness ty fb hgZero2)).mono fun _ ⟨_, h⟩ => h)
theorem split_height_descent_of_axioms (W : LeveledLocalAxioms) (hOrderAux : PowerSeriesLiftProperties) : SplitHeightDescent := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( W.mono fun {_ _ p _} e W ok M c a ha O _ j φ t N a' ha' κ hκ B _ i ψ β φ' x x' G G' Γ Z
    P l st bi f1 f2 hCombined3 ⟨φ₁, l₁, b⟩ ⟨φ₀, l₀, b'⟩ u pr z f => by
  intro β₀ ⟨x₂, Y₂, t₂, s⟩
  have o := Witness.selectedChart_withinBounds e ha' l₀
  obtain ⟨x₁, Y₁, m₁, t₁, f₁⟩ := W.exists_transport_of_exp_normal_form o (posDef_succ_smul_sub_of_form_le W.hp.1 W.hp.2 P) x' z f
  obtain ⟨rfl, rfl⟩ := W.transport_normal_form_unique o (posDef_succ_smul_sub_of_form_le W.hp.1 W.hp.2 t.1) (isRegular_det_of_upper t.1.1 (upper_map pr.up β₀)) (comp6 m₁ β₀ (span_natCast_le_comap _)) (map24 t₁ β₀ (span_natCast_le_comap _))
    (by rw [← Matrix.map_mul]; exact isWeightTriangular_map f₁ _) (t₂ φ₀).1 (t₂ φ₀) (lower_triangular_of_bounded_degree (bounded_degree_of_adjusted t.1 s))
  obtain ⟨G₁, b₁, -⟩ := ((W.ch _ _ _ o).2.1 B ψ x₁ P l).1
  rw [← Matrix.map_mul] at s
  have := ok.power_series_congruence_lift_of_inputs M c a ha O j φ t N a' ha' κ hκ φ' (β.comp x) (β.comp x₁) (G.map β) (G₁.map β) ((Y₁ * Γ).map β) f1 f2
    ⟨φ₁, l₁, map_of_comp_eq2 b β hCombined3⟩ ⟨φ₀, l₀, map_of_comp_eq2 b₁ β hCombined3⟩ (hMapEq12 u β)
    (commutesWithCalc_map (computable_nat_mul pr.stabilizer_proj_eq_of_cond_indep ((((W.ch _ _ _ o).2.1 B ψ x' P l).2 _ b').2.2 _ _ _ b₁ t₁)) β hCombined3) (isWeightTriangular_map f₁ β) s
  rw [← bi] at this
  exact ⟨x₁, Y₁, transport_of_local t₁, fun k q h => pow_dvd_of_saturated st (hOrderAux p 0 O φ W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2.1.1 k _ (map_val8 β q ▸ this k q h)⟩)
theorem ring_data_of_lift_filtration (W : LeveledLocalAxioms) (recoversCoordinates_of_inputs : LiftFiltrationProperties) : ApproximateSolutionExists := PureShimura2.LatticeModel.forAllRingData.up ( (W.conj2 (lift_from_loc_family recoversCoordinates_of_inputs)).mono fun {_ _ p _} e ⟨W, _, recoversCoordinates_of_inputs⟩ r ok M c a ha a' ha' N κ f f' Γ k k' j d
    ⟨x₂, Y₂, t₂, s⟩ up hk ⟨Z, z, hFixedPair, hDataZ⟩ integratedStepDimension i u π hi hu hπ => by
  obtain ⟨auxAlgebra, iA, -, ad⟩ := recoversCoordinates_of_inputs r
  obtain ⟨u', π', hu', hπ', pd', -⟩ := ad d j integratedStepDimension
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  obtain rfl : π = π' := Subtype.ext (hπ.trans hπ'.symm)
  obtain ⟨hK, hKAux⟩ := hk k (Or.inl rfl)
  obtain ⟨k1', hKPrimeAux⟩ := hk k' (Or.inr rfl)
  obtain ⟨φ₀, l₀⟩ := Witness.exists_frobeniusLift e ha'
  have o := Witness.selectedChart_withinBounds e ha' l₀
  have := pd'.2.2.1
  have E := W.hRelation3 _ _ this pd'.2.2.2.1
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Vec2 _ (r.A d), ∀ c, (Z' c).1 = r.τ.1 ^ j * Z c := ⟨fun c => ⟨_, auxAlgebra (by omega) (hDataZ c)⟩, fun _ => rfl⟩
  have e1 : (ex e.H (π • Z') * Γ.map i).map (r.A d).subtype = ex e.H ((p : r.O) • Z) * Γ.map r.ι := by
    rw [Matrix.map_mul, E.map_ex, ← hi, show (r.A d).subtype ∘ (π • Z') = (p : r.O) • Z from funext fun c =>
      show π.1 * (Z' c).1 = p * Z c by rw [hπ, hZ', mul_assoc, ← mul_assoc _ _ (Z c), ← mul_pow, Units.inv_mul, one_pow, one_mul]]
    rfl
  obtain ⟨Z₁, z₁, f₁⟩ := E.left (Γ := (k'⁻¹ * Γ * k).map i) (Z := Z') pd'.2.1 (IsAdicComplete.le_jacobson_bot _ pd'.2.2.2.2.1) (map_ringHom2 k1' i)
    (isWeightTriangular_map hKPrimeAux i) (fun c h => z c fun q => h (Subtype.ext (by rw [hZ', q, mul_zero]; rfl))) (by
      rw [← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det2 k1'), Matrix.map_mul, ← mul_assoc]
      exact isWeightTriangular_mul (fun s t h => Subtype.ext ((congrFun₂ e1 s t).trans (hFixedPair s t h))) (isWeightTriangular_map hKAux i))
  obtain ⟨x', Y, m₁, t₁, f₂⟩ := W.exists_transport_of_exp_normal_form o pd' (i.comp f') z₁ f₁
  have U := isRegular_det_of_upper r.of_boundedStrip.1.1 (upper_map (upper_conj_mul (nonsing_inv k1') up hK) r.ι)
  have hEvalConstants : ∀ t ev, r.consistentBlockSum d t ev → ev.comp (i.comp MvPowerSeries.C) = e.ι := fun t ev h => RingHom.ext fun c =>
    (congrArg ev (Subtype.ext (DFunLike.congr_fun hi (MvPowerSeries.C c)))).trans (h.2.2.1 c (iA d _))
  rw [← hi] at t₂ s U ⊢
  have f₃ := isWeightTriangular_map f₂ (r.A d).subtype
  rw [Matrix.map_mul] at f₃
  obtain ⟨rfl, rfl⟩ := W.transport_normal_form_unique o (posDef_succ_smul_sub_of_form_le W.hp.1 W.hp.2 r.of_boundedStrip.1) U (comp6 m₁ _ (le π _ hπ)) (map24 t₁ _ (le u _ hu)) f₃ (t₂ φ₀).1 (t₂ φ₀)
    (lower_triangular_of_bounded_degree (bounded_degree_of_adjusted r.of_boundedStrip.1 s))
  have s' : exponentialTransportMatrix e N a a' κ ((r.A d).subtype.comp (i.comp MvPowerSeries.C)) ((r.A d).subtype.comp (i.comp f))
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) := by rw [Matrix.map_mul]; exact s
  exact ⟨x', Y, m₁, transport_of_local t₁, s', fun t ev h => ok.extended_group_law_consequences M c a ha a' ha' N κ _ _ _
    (hEvalConstants t ev h ▸ map12 ev (of_injective3 _ Subtype.val_injective (bounded_degree_of_adjusted r.of_boundedStrip.1 s')))⟩)
end PureShimura2.LatticeModel.TriBits
