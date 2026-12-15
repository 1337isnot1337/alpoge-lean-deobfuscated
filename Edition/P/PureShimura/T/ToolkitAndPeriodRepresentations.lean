/- Reading edition
Provides closure toolkits for finite extensions, basic structure-constant identities, and
period representations at zero, then combines them with minuscule criteria to obtain
period representations from chart bounds.
-/

import P.PureShimura.G.GaloisCompatibleLieRepresentations
import P.PureShimura.S.SiegelComplexStructureDescent
import P.PureShimura.S.SpecialUnitaryAlgebraCoordinates
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexStructureOfSiegelPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.M
open Matrix Complex PureShimura2.Lie PureShimura2.L PureShimura2.Top PureShimura2.Top.U
variable {n r : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : TriBits} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem closureToolkit_nonempty (F : TriBits) [FiniteDimensional ℚ F] : Nonempty (GaloisTraceDual F) := exists_galois_basis fun φ =>
  (Siegel2.F.complex_extensions_and_independence F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ.toRingHom
omit [Fintype ι] [DecidableEq ι] in
theorem eq_sum_single (ρ : Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x : Vec2 n ℂ) : ρ x = ∑ k, x k • ρ (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul]
omit [Fintype ι] [DecidableEq ι] in
theorem map_eq_sum_single (ρ : Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (σ : ℂ ≃+* ℂ) (x : Vec2 n ℂ) :
    (ρ x).map σ = ∑ k, σ (x k) • (ρ (Pi.single k 1)).map σ := by
  rw [eq_sum_single ρ x]; ext; simp [Matrix.sum_apply]
theorem ad_single_single {R : Type} [CommRing R] (i j k : Fin n) : (ad L R (Pi.single i 1) *ᵥ Pi.single j 1) k = L.c i k j := by
  simp [ad, Pi.single_apply, Matrix.sum_apply]
theorem DegreeCompatible.eq_zero_of_rep_rat_cast (R : DegreeCompatible L J E ι) {c : Vec2 n ℚ} (z : R.ρ (padicVal ℂ c) = 0) : c = 0 := funext fun k =>
  Rat.cast_eq_zero.1 (congrFun (R.inj _ fun σ => (congrArg R.ρ (funext fun _ => map_ratCast σ _)).trans z) k)
theorem DegreeCompatible.exists_period_representation3 (R : DegreeCompatible L J E ι) (cm : IsSpecialPoint E) : ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation L J g m) := by
  have := cm.1
  obtain ⟨F, _, hF⟩ := exists_real_subfield E
  obtain ⟨K⟩ := closureToolkit_nonempty F
  obtain ⟨g, ρ, z, t, a, b, c, d, e⟩ := M.exists_period_representation3 K hF cm.2.2 (B := fun k => R.ρ (Pi.single k 1)) (y := J) cm.2.1 R.partitionEntropy
    (fun p => (hF _).2 (R.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using R.fiberPerm (Pi.single k 1)) fun σ => by
      simpa only [map_eq_sum_single R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, permutationTags] using R.third_joint_of_generation_and_bounds σ
  obtain ⟨τ, p, q⟩ := small_integral_kernel_rank_bound (e _ rfl).1 (e _ rfl).2
  exact ⟨g, _, ⟨⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u => congrFun (R.eq_zero_of_rep_rat_cast ((eq_sum_single _ _).trans ((a c).1 u))),
    fun i j => (a _).2 i j (by rw [← R.lie, eq_sum_single]; simp only [ad_single_single, Rat.cast_intCast]), b, c, d, p, q⟩⟩⟩
theorem period_rep_at_zero (h : 0 ∈ periodPoints2 L) : ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation L 0 g m) := by
  obtain ⟨z, T, a, b, c, d⟩ := exists_symplectic_complex_structure (Q := -killingMatrix2 L ℚ) (by
    have := h.2
    rw [ad_zero, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [killingMatrix2])
  have s : ∀ x : Vec2 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [ad_sum, ad_smul]
  refine ⟨n, 1, ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (eq_zero_of_ad_eq_zero h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => block_diag_commutator_sum (by rw [← ad_bracket_eq_commutator, s]; simp only [ad_single_single]), fun i => block_diag_mem_symplectic _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, ad_skew_killing, neg_zero]), fun _ => rfl⟩, c, by simpa [Siegel2.isComplexStructureAt] using d⟩⟩⟩
  simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)

theorem minuscule_of_explicit (h : eligible A) {l μ : Fin r → ℤ} (z : μ ≠ 0) (a : ExplicitAbc A l μ) : isMinuscule Aᵀ l := by
  have k := h.con {i | ∃ μ, ExplicitAbc A l μ ∧ μ i ≠ 0} ((Function.ne_iff.1 z).imp fun i b => ⟨μ, a, b⟩) fun i ⟨μ, a, b⟩ j c => by
    refine (_root_.em (μ j = 0)).elim (fun y => ⟨μ - Pi.single i (μ i) ᵥ* Aᵀ, fun m m' o o' => ?_, ?_⟩) fun y => ⟨μ, a, y⟩
    · rw [dot_reflection_swap]
      convert a _ _ (o.s m i) (o'.s m' i) using 2
      rw [mulVec_transpose, sub_vecMul]
      simp only [Pi.sub_apply, Pi.single_sub]; abel
    · obtain ⟨d, d1, d2⟩ := h.pos
      have := congrFun₂ d2.1 i j
      rw [conjTranspose_apply, star_trivial, mul_diagonal, mul_diagonal] at this
      simpa [y, b] using left_ne_zero_of_mul (this ▸ mul_ne_zero c (d1 j).ne')
  have q : ∀ j m', IsInvariantFamily Aᵀ (Aᵀ j) m' → ∀ m, IsInvariantFamily A l m → |(Pi.single j 1 - m') ⬝ᵥ (l - m ᵥ* A)| ≤ 1 := fun j m' o => by
    induction o with
    | z =>
      intro m o
      obtain ⟨μ, a, b⟩ := k.ge (Set.mem_univ j)
      have u := a _ _ o (o.s m j)
      have v := a _ _ (o.s m j) o
      rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at u
      rw [add_sub_cancel_left, single_dotProduct] at v
      rw [sub_zero, single_dotProduct, one_mul]
      exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs b)).trans ((abs_mul _ _).ge.trans (abs_le'.2 ⟨v, u⟩))
    | s m' i _ ih =>
      intro m o
      have := ih _ (o.s m i)
      rw [add_vecMul, ← sub_sub, dot_reflection_swap, sub_sub, mulVec_sub, mulVec_single_one, ← vecMul_transpose] at this
      exact this
  rintro _ ⟨j, m, o, rfl⟩
  simpa only [zero_vecMul, sub_zero] using q j m o 0 .z

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem weights_ab_of_periods (P : RationalSlTwoFrame L J E A ⊤) (hIndexJ : J ∈ periodPoints2 L) (cm : IsSpecialPoint E) (z : J ≠ 0) {g m} (C : HermitianTransfer.PeriodRepresentation L J g m) :
    Ab A (Set.range P.μ) := by
  let φ : Siegel2.MatrixFamily g ℚ →+* Siegel2.MatrixFamily g ℂ := (Rat.castHom ℂ).mapMatrix
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Vec2 n ℂ →ₗ[ℂ] Siegel2.MatrixFamily g ℂ, ∀ x, ρ x = ∑ k, x k • φ (C.ρ k) :=
    ⟨Fintype.linearCombination ℂ fun k => φ (C.ρ k), fun _ => rfl⟩
  have lie : ∀ x y, ⁅ρ x, ρ y⁆ = ρ (ad L ℂ x *ᵥ y) := fun x y => by
    rw [hρ, hρ, hρ]
    refine (sum_ad_smul_eq_commutator _ (fun i j => ?_) x y).symm
    rw [← map_mul, ← map_mul, ← map_sub, C.lie]
    ext; simp [φ, Matrix.sum_apply]
  have := cm.1
  obtain ⟨K⟩ := closureToolkit_nonempty E
  have inj : ∀ x, ρ x = 0 → x = 0 := fun x q => K.inj (B := fun k (p : _ × _) => (C.ρ k p.1 p.2 : ℂ))
    (fun _ _ => SubfieldClass.ratCast_mem E _) (fun c u => funext (Fintype.linearIndependent_iff.1 C.ind c
      (Matrix.ext fun a b => by rw [Matrix.sum_apply]; exact_mod_cast u (a, b)))) fun t p => by
    simpa [hρ, φ, Matrix.sum_apply] using congrFun₂ q p.1 p.2
  have progression2 : ∀ σ : ℂ ≃+* ℂ, IsTranslationBound A (fun i => ρ (σ ∘ P.e i)) fun i => ρ (σ ∘ P.f i) := fun σ =>
    have r := (EndomorphismLevelData.progression2 P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.hf i j), fun i j d => by
      rw [lie, ← ρ.map_zero]; exact congrArg ρ (r.hEq6 i j d)⟩
  have ne := fun σ i q => U.EndomorphismLevelData.discriminant_ne_zero_of_adjoint P σ i (inj _ q)
  obtain ⟨l, hEigenval, v, v0, q⟩ := (progression2 (RingEquiv.refl ℂ)).wt (V := Fin g ⊕ Fin g → ℂ) P.isActiveSlot.1.two (ne _) ⟨0, P.isActiveSlot.2⟩ fun q =>
    ne _ _ (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  obtain ⟨x, sq, hcLe2⟩ : ∃ x : Siegel2.MatrixFamily g ℂ, x * x = -1 ∧ x = (2 : ℂ) • ρ (permutationTags J) + ∑ k, (C.t k : ℂ) • φ (C.z k) := by
    obtain ⟨a, -, -, -, b⟩ := (Siegel2.complex_structure_properties g).1 _ C.mem
    refine ⟨ofRealHom.mapMatrix (Siegel2.hcLe2 C.τ₀), by rw [← map_mul, a, map_neg, map_one], ?_⟩
    rw [← (b _).1 C.hcLe2]
    ext; simp [hρ, φ, permutationTags, Matrix.sum_apply]
  have hEigenBracket : ∀ (y : Vec2 n ℂ) (c : ℂ), ad L ℂ (permutationTags J) *ᵥ y = c • y → ⁅x, ρ y⁆ = (2 * c) • ρ y := fun y c u => by
    rw [hcLe2, add_lie, smul_lie, lie, u, map_smul, smul_smul, hρ y]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, Ring.lie_def (φ _), ← map_mul, (C.lieCenter _).1, sub_self, smul_zero,
      Finset.sum_const_zero, add_zero]
  have hWeightAll : ∀ σ, ExplicitAbc A l (P.μ σ) := fun σ => by
    have a := fun i => And.intro ((hEigenBracket _ _ (P.third_joint_of_generation_and_bounds σ i)).trans (congrArg (· • _) (by ring : _ = P.μ σ i * (2 * I))))
      ((hEigenBracket _ _ (EndomorphismLevelData.basisThreePointLimit P cm σ i)).trans (congrArg (· • _) (by ring : _ = -(P.μ σ i * (2 * I)))))
    obtain ⟨c, w⟩ := HasShiftedWeightVector.z (A := A) (l := l) (v := σ ∘ v) a (fun u => v0 (funext fun i => σ.map_eq_zero_iff.1 (congrFun u i)))
      fun j => by
        have u := q j
        rw [lie] at u ⊢
        rw [← comp_ad_mulVec]
        refine funext fun i => show (_ *ᵥ _) i = _ from ?_
        have := congrArg σ (congrFun (show ρ (ad L ℂ (P.e j) *ᵥ P.f j) *ᵥ v = _ from u) i)
        generalize ad L ℂ (P.e j) *ᵥ P.f j = y at this ⊢
        simpa [hρ, φ, mulVec, dotProduct, Matrix.sum_apply] using this
    have k : ∀ m, IsInvariantFamily A l m → HasShiftedWeightVector (Fin g ⊕ Fin g → ℂ) x c A _ _ (P.μ σ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s (progression2 σ) P.isActiveSlot.1.two (ne σ) a i
    exact fun m m' o o' => (k m o).eq_zero_of_zsmul_eq_zero (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨σ, u⟩ := exists_weight_coord_ne_zero P hIndexJ z
  exact ⟨l, ⟨hEigenval, minuscule_of_explicit P.isActiveSlot.1 u (hWeightAll σ)⟩, Set.forall_mem_range.2 hWeightAll⟩

theorem period_rep_of_chart_bounds : PeriodRepresentationOfChartBounds := fun _ _ _ hIndexJ _ _ _ P cm => ⟨fun h => h.elim (fun e => by subst e; exact period_rep_at_zero hIndexJ) fun a =>
  let ⟨_, _, ⟨R⟩⟩ := rep P hIndexJ cm a; R.exists_period_representation3 cm, fun ⟨_, _, ⟨C⟩⟩ => or_iff_not_imp_left.2 fun z => weights_ab_of_periods P hIndexJ cm z C⟩
end PureShimura2.LT.M
