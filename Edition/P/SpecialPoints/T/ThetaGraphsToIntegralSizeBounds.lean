/- Reading edition
Identifies theta correspondences with projective graphs and combines congruence invariance
and growth estimates to derive imported inputs and integral size bounds.
-/

import P.SpecialPoints.M.MatrixReductionAndIntegralSizeCriteria
import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.PureShimura.R.RationalMatrixActionsAndCongruence

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z.ThetaGraphInputTransfer
open PureShimura2 PureShimura2.Z PureShimura2.H Matrix
open PureShimura2.EntrywiseAnalyticAt (blockMinGram)
variable {D : Datum2} {R R' M M' k : ℕ} {C : D.ThetaFamilyData} {α : SquareMatrix D.n ℚ}

theorem is_bounded_datum_mono2 (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨linear_log_le_sq h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => algebraic_bound_mono (h.2.2 i) l⟩
theorem squareZeroMap (h : D.EquivariantBasisChanges D α) : SymplecticGrowth D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (realMatrix α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.partner 0 ≤ ⊥) u), mulVec_zero]
theorem theta_relation_eq_projective_graph : IsThetaCorrespondencePair C M M' α = scaledThetaPairs D.X (C.θ M) fun y => C.θ M' (realMatrix α *ᵥ y + 0) := by
  simp only [add_zero]
  exact funext fun u => propext ⟨fun ⟨x, m, ⟨s, h, e⟩, s', h', e'⟩ => ⟨x, m, s, s', h, h', Prod.ext e e'⟩,
    fun ⟨x, m, s, s', h, h', e⟩ => ⟨x, m, ⟨s, h, congrArg Prod.fst e⟩, s', h', congrArg Prod.snd e⟩⟩
theorem arithmetic_action_mul4 (a b : IntGL D.n) (x : Vec2 D.n ℝ) : act2 (a * b) x = act2 a (act2 b x) := by
  unfold act2
  rw [mulVec_mulVec, Units.val_mul]
  exact congrArg (· *ᵥ x) (Matrix.map_mul (f := Int.castRingHom ℝ))
theorem leading_block_matrix_bound (x : Vec2 D.n ℝ) : act2 1 x = x := by
  unfold act2
  rw [Units.val_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
theorem shift2 (f : ∀ i, D.IsAutomorphicForm M k (C.θ M · i)) {t δ : IntGL D.n} (h : δ ∈ D.level2 M) {u} (g : IsThetaCorrespondencePair C M M (castMap2 t) u) : IsThetaCorrespondencePair C M M (castMap2 (t * δ)) u := by
  obtain ⟨x, m, ⟨s, s0, e⟩, q⟩ := g
  have m' := logT.action_mem_domain2 (inv_mem h) m
  have c : act2 δ (act2 δ⁻¹ x) = x := by rw [← arithmetic_action_mul4, mul_inv_cancel, leading_block_matrix_bound]
  have k : ∀ γ ∈ D.level2 M, ∀ y ∈ D.X, ∃ s : ℂ, C.θ M (act2 γ y) = s • C.θ M y := fun γ a y b => ⟨_, funext fun i => (f i).2 γ a y b⟩
  obtain ⟨a, ha⟩ := k δ h _ m'
  obtain ⟨b, hb⟩ := k _ (inv_mem h) x m
  rw [c] at ha
  refine ⟨_, m', ?_, by rw [logT.actOn_intCast_eq_arithmeticAction, arithmetic_action_mul4, c, ← logT.actOn_intCast_eq_arithmeticAction]; exact q⟩
  by_cases z : a = 0
  · rw [z, zero_smul] at ha
    exact ⟨1, one_ne_zero, by rw [e, hb, ha]; simp⟩
  · exact ⟨s * a, mul_ne_zero s0 z, by rw [e, mul_smul, ← ha]⟩
theorem hyPos (h : isBoundedDatum D R) : ‖D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  have := (K.EqualityExpansion.algebraic_height_properties R _ (K.EqualityExpansion.height_bound_map Complex.ofRealHom (h.2.2 (i, ())))).1
  exact (Complex.norm_real _).symm.trans_le this

theorem fixesLowVectors_iff_dvd : importedInputsOfRepresentatives := fun F S g nm red cone hProperty mult normalization_scale dep jacobianBound_scale fin D R sd => by
  have up : ∀ {j} R, j ≤ 99 → F^[j] R ≤ hxPolar F R := fun R h => iterate_mono_left g h R
  have le : ∀ R, R ≤ F R := A_le_of_ground_relation g (Nat.zero_le 9)
  have hLeF : ∀ {a b}, a ≤ (b + 3) ^ 3 → a ≤ F b := fun h => (ad_cube_zero_real_cast h).trans (A_le_of_ground_relation g (by omega) _)
  have hLinLeCube : ∀ b : ℕ, 4 * b + 1 ≤ (b + 3) ^ 3 := fun b => by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]
  have hLevelThree : ∀ {R}, isBoundedDatum D R → logT 3 R := fun h => ⟨by omega, dvd_rfl, le_trans (by norm_num) h.1⟩
  have z0 : ∀ {R}, isBoundedDatum D R → hasBoundedCoords ℝ R (0 : Vec2 D.n ℝ) := fun h j => AlgebraicHeight.bounded_zero3 (le_trans (by norm_num) h.1)
  have u1 : F R ≤ hxPolar F R := up (j := 1) R (by omega)
  have hFFLeIter : F (F R) ≤ hxPolar F R := up (j := 2) R (by omega)
  have hRLarge2 : 65536 ≤ R := sd.1
  have lR := le R
  obtain ⟨c, hc, -⟩ := (hProperty D R _ sd le_rfl).1
  have sampleThree := nm.nm D 3 R sd (hLevelThree sd)
  obtain ⟨k, hk, -, -, hkProp, -⟩ := sampleThree.bs
  have my : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  refine ⟨c, ⟨linear_log_le_sq sd.1 (lR.trans u1), (hLeF ?_).trans hFFLeIter, k, hk.trans u1, hkProp⟩, fun y m => ⟨?_, ?_⟩, mult D R _ sd u1, ?_, fun m => ?_, fun q q0 => ?_⟩
  · have := hLinLeCube (F R); have := sampleThree.r; have := sd.2.1.1; omega
  · refine ((cone D R _ sd le_rfl).1 y m).2.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h : F R ^ F R ≤ hxPolar F R := ((scale2 (b := F R) (by omega) (by omega)).trans (A_le_of_ground_relation g (by omega) _)).trans hFFLeIter
    rw [ValuationMatrixBounds.bracket2, mul_pow]
    exact mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) u1) (by positivity) (by positivity)
  · obtain ⟨γ, h, l⟩ := normalization_scale D R _ sd u1 k hkProp y m
    refine ⟨γ, h, le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) l⟩
    have p : 0 ≤ ‖(S.C D).θ 3 y‖ ^ 2 * blockMinGram D y ^ k := mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) _)
    have p' := norm_nonneg (act2 γ y)
    exact le_trans (by nlinarith [mul_nonneg p p']) (le_self_pow₀ (by nlinarith [mul_nonneg p p']) (by omega))
  · have b := c.bij.2 _ my
    have p : (0 : ℝ) < hxPolar F R := Nat.cast_pos.2 (by omega)
    have l : R + 1 ≤ F R := hLeF (by have := hLinLeCube R; omega)
    refine ⟨_, b.1, (1 / hxPolar F R) ^ hxPolar F R, by positivity, _, le_rfl, fun t r ht e => ?_⟩
    rw [b.2.1] at e ⊢
    obtain ⟨i₀, I, h⟩ := jacobianBound_scale D (F R) _ (is_bounded_datum_mono2 sd lR) hFFLeIter c hc _ ⟨my, (hyPos sd).trans (by exact_mod_cast l)⟩ t r ht
      (by rw [e, ← mul_pow, one_div_mul_eq_div])
    exact ⟨i₀, I, h.1, h.2.1, h.2.2.1, fun v m => (h.2.2.2.1 v m).2.2, h.2.2.2.2⟩
  · obtain ⟨q, l, q0, h⟩ := dep D (hxPolar F R + m) _ (is_bounded_datum_mono2 sd (by omega)) (up (j := 1) _ (by omega))
    have p : (0 : ℝ) < hxPolar F (hxPolar F R + m) := Nat.cast_pos.2 (by omega)
    refine ⟨q, l, _, inv_pos.2 p, q0, fun y my => (h m (by omega) y my).imp fun α h => ⟨h.1, (inv_mul_le_iff₀ p).2 h.2⟩⟩
  · have s0 : isBoundedDatum D (hxPolar F R + q) := is_bounded_datum_mono2 sd (by omega)
    obtain ⟨M, a, 𝒜, l, o, lv, sq, h⟩ := fin D _ _ s0 le_rfl q (by omega) q0
    generalize hxPolar F R + q = T at s0 l sq ⊢
    have s1 := is_bounded_datum_mono2 s0 (le T)
    have s2 := is_bounded_datum_mono2 s1 (le _)
    obtain ⟨q', d, dq⟩ := lv.2.1
    have hLevelF : logT M (F T) := ⟨lv.1, (dvd_mul_right 3 _).trans d, by omega⟩
    have hLevelFF : logT M (F (F T)) := ⟨hLevelF.1, hLevelF.2.1, hLevelF.2.2.trans (le _)⟩
    have sampleM := nm.nm D M _ s1 hLevelF
    have sampleThree2 := nm.nm D 3 _ s1 (hLevelThree s1)
    obtain ⟨k', -, -, -, hkPrimeProp, -⟩ := sampleM.bs
    refine ⟨M, a, 𝒜, AdmissibleLevelData.mono ⟨⟨lv, o⟩, ⟨hLeF ?_, algebraic_bound_mono sampleM.ζ (le _), algebraic_bound_mono sampleThree2.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
      (show F (F (F T)) ≤ _ from up (j := 3) T (by omega)), h⟩
    · have := hLinLeCube (F (F T)); have := sampleM.r; have := sampleThree2.r; have := s2.2.1.1; have := le (F T); omega
    · rw [theta_relation_eq_projective_graph]
      exact is_type_invariant_mono (nm.inducedMap D D _ 0 M 3 _ s1 s1 hLevelF (hLevelThree s1) (sq i) (z0 s1) (squareZeroMap (dq i).1.1)) (le _)
    · obtain ⟨t, st, t1, hδ⟩ := ((red D _ s1).2.2 M hLevelF.1 hLevelF.2.2).2 γ (logT.mem_congruence_of_congr hγ fun _ _ => one_dvd _)
      have e : IsThetaCorrespondencePair (S.C D) M M (castMap2 γ) = IsThetaCorrespondencePair (S.C D) M M (castMap2 t) := funext fun u => propext
        ⟨fun p => by simpa using shift2 hkPrimeProp (inv_mem hδ) p, fun p => by simpa using shift2 hkPrimeProp hδ p⟩
      rw [e, theta_relation_eq_projective_graph]
      exact nm.inducedMap D D _ 0 M M _ s2 s2 hLevelFF hLevelFF (fun i j => AlgebraicHeight.of_int_cast_abs_le (st i j).1 (le_trans (by norm_num) s2.1)) (z0 s2) (squareZeroMap (logT.basisChange_of_mem_congruence t1))

theorem integral_size_of_representatives : integralSizeOfImportedInputs := fun sz F S g fixesLowVectors_iff_dvd D R sd y k _ r i hIndex => by
  obtain ⟨c, h⟩ := fixesLowVectors_iff_dvd D R sd
  obtain ⟨e, l, H⟩ := sz D _ c F _ g h
  have g1 := N.ground_iterate99 g
  have g2 := N.ground_relation_integer_log_height g1
  have hRLarge2 : 65536 ≤ R := sd.1
  have hRLeIter : R ≤ hxPolar F R := A_le_of_ground_relation g1 (Nat.zero_le 9) R
  have l1 : F R ≤ integerLogHeight (hxPolar F) R := (iterate_mono_left g (j := 1) (k := 99) (by omega) R).trans (iterate_mono_left g1 (j := 1) (k := hxPolar F R) (by omega) R)
  have heLeIter : e ≤ hxPolar (integerLogHeight (hxPolar F)) R := l.trans ((g2.mono l1).trans (iterate_mono_left g2 (j := 2) (k := 99) (by omega) R))
  obtain ⟨p, s, s0, q⟩ := H y k r i hIndex
  have o : (1 : ℝ) ≤ Module.finrank ℚ k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
  have m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o heLeIter) (nonneg_of_mul_nonneg_right p (by positivity))
  exact ⟨p.trans m, s, s0, fun i => ⟨(q i).1, (q i).2.1, fun σ => ((q i).2.2 σ).trans (Real.exp_le_exp.2 m)⟩⟩
end PureShimuraBounds2.Z.ThetaGraphInputTransfer
