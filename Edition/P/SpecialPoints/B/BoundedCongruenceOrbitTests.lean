/- Reading edition
Uses finite-dimensional stabilization and matrix product bounds to reduce a congruence
orbit condition to finitely many bounded matrix tests.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.PureShimura.A.AlgebraicMatrixFunctionsAndLevels
import P.PureShimura.D.DomainCayleySurjectivity
import P.PureShimura.P.ProjectorLiftDeterminantCocycle

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.CuspNeighborhoods
open PureShimura2 Matrix Complex PureShimura2.L PureShimura2.H.LevelBoundAlgebraic K Module

theorem chain_of_normal {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : G → M →ₗ[ℂ] M)
    (m : ∀ a b u, ρ (a * b) u = ρ b (ρ a u)) (o : ∀ u, ρ 1 u = u) (N : Submodule ℂ M) {T : ℕ → Set G} (t : Monotone T) (t1 : 1 ∈ T 0)
    {S : Set G} (s : ∀ a ∈ S, ∀ k, ∀ b ∈ T k, a * b ∈ T (k + 1) ∧ a⁻¹ * b ∈ T (k + 1)) {u : M} (h : ∀ b ∈ T (finrank ℂ M), ρ b u ∈ N) :
    ∀ a ∈ Subgroup.closure S, ρ a u ∈ N := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Submodule ℂ M, ∀ k u, u ∈ V k ↔ ∀ b ∈ T k, ρ b u ∈ N :=
    ⟨fun k => ⨅ b ∈ T k, N.comap (ρ b), fun k u => by simp [Submodule.mem_iInf]⟩
  obtain ⟨k, l, e⟩ : ∃ k ≤ finrank ℂ M, V k ≤ V (k + 1) := by
    by_contra! c
    have : ∀ k ≤ finrank ℂ M + 1, finrank ℂ (V k) + k ≤ finrank ℂ M := fun k => by
      induction k with
      | zero => exact fun _ => (V 0).finrank_le
      | succ k i =>
        intro l
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
          (fun u a => (hV k u).2 fun b q => (hV (k + 1) u).1 a b (t k.le_succ q)) (c k (by omega)))
        have := i (by omega)
        omega
    have := this _ le_rfl
    omega
  have : ∀ a ∈ Subgroup.closure S, ∀ u ∈ V k, ρ a u ∈ V k ∧ ρ a⁻¹ u ∈ V k := fun a q => by
    induction q using Subgroup.closure_induction with
    | mem a q =>
      exact fun u c => ⟨(hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).1,
        (hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).2⟩
    | one => exact fun u c => by rw [inv_one, o]; exact ⟨c, c⟩
    | mul a b _ _ p q => exact fun u c => by rw [_root_.mul_inv_rev, m, m]; exact ⟨(q _ (p u c).1).1, (p _ (q u c).2).2⟩
    | inv a _ p => exact fun u c => by rw [inv_inv]; exact (p u c).symm
  intro a q
  rw [← o (ρ a u)]
  exact (hV _ _).1 (this a q u ((hV _ _).2 fun b r => h b (t l r))).1 1 (t k.zero_le t1)

variable {D : Datum2} {y : Vec2 D.n ℝ} {R : ℕ}
theorem projector_vanishing_iff_conjugate {δ : IntGL D.n} (g : IsAut2 D.L D.y₀ δ) (u : SquareMatrix D.n ℂ) :
    (1 - D.bracket2 (act2 δ y)) * u * D.bracket2 (act2 δ y) = 0 ↔ (1 - D.bracket2 y) * (hgZero2 ℂ δ⁻¹ * u * hgZero2 ℂ δ) * D.bracket2 y = 0 := by
  rw [← (IsUnit.of_mul_eq_one _ (cast_integral_matrix_inv_products (R := ℂ) δ).1).mul_right_eq_zero (b := (1 - D.bracket2 y) * _ * _),
    ← (IsUnit.of_mul_eq_one _ (cast_integral_matrix_inv_products (R := ℂ) δ).2).mul_left_eq_zero (a := hgZero2 ℂ δ * _), upperProj_eq,
    show permutationTags (act2 δ y) = hgZero2 ℂ δ *ᵥ permutationTags y from (complexify_mulVec2 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ofReal_intCast _)),
    harm.scaling_zero_iff_components (cast_matrix_intertwines_ad g) (cast_integral_matrix_inv_products _).1, negProj_conj (cast_integral_matrix_inv_products _).2, ← upperProj_eq]
  simp only [mul_sub, sub_mul, one_mul, mul_assoc]
  rw [← mul_assoc (hgZero2 ℂ δ) (hgZero2 ℂ δ⁻¹), (cast_integral_matrix_inv_products δ).1, one_mul]
instance instBoundedCoordinateEvaluation {s : Sc} {n j : ℕ} [levelPowerOperator s n j] {b : Bool} : Place2 ℂ s (fun x : LayeredIndex n → ℂ => coordMatrix x b) (j + 4) :=
  have h : Place2 ℂ s (fun a : LayeredIndex n → ℂ => a) (j + 4) := Place2.id'.up'
  .matrixSubring h.c fun x y => Place2.map_mem2 (x := (b, x, y)) (h := h)

theorem intStep {n k : ℕ} {a b : SquareMatrix n ℤ} (p : ∀ i j, |a i j| ≤ R) (q : ∀ i j, |b i j| ≤ ((n * R + 1) ^ k : ℕ)) (i j) :
    |(a * b) i j| ≤ ((n * R + 1) ^ (k + 1) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (abs_mul _ _).trans_le (mul_le_mul (p i l) (q l j) (abs_nonneg _) R.cast_nonneg)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, pow_succ']
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)

variable (lv : PureShimura2.F.CanonicalHeights2) (bs : PureShimura2.ThetaBaseExistence) (hFixedPair : PureShimura2.H.OrbitDensityOnSubvarieties)
include lv bs hFixedPair
theorem hRatio5 (ge : congruenceGeneration D 3 R) (m : y ∈ D.X) {u : SquareMatrix D.n ℂ} (h : ∀ δ ∈ D.level2 3, (∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ (D.n * D.n) : ℕ)) →
    (1 - D.bracket2 (act2 δ y)) * u * D.bracket2 (act2 δ y) = 0) : PreservesUpper D u := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ (c : δ ∈ D.level2 3) => (((lv D 3).1 _).1 c).1
  refine preservesUpper_of_dense_subset bounded_frobenius_prime_holds domain_automorphism_properties3 (S := Set.range fun δ : D.level2 3 => act2 δ.1 y)
    (Set.range_subset_iff.2 fun δ => (g _ δ.2).2.le ⟨y, m, rfl⟩)
    (fun P k => (hFixedPair D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
    (Set.forall_mem_range.2 fun δ => (projector_vanishing_iff_conjugate (g _ δ.2) u).2 ?_)
  have := chain_of_normal (fun δ : IntGL D.n => LinearMap.mulLeftRight ℂ (hgZero2 ℂ δ⁻¹, hgZero2 ℂ δ))
    (fun a b u => by simp only [LinearMap.mulLeftRight_apply, _root_.mul_inv_rev, cast_integral_matrix_mul, mul_assoc])
    (fun u => by simp only [LinearMap.mulLeftRight_apply, inv_one, cast_integral_matrix_one, one_mul, mul_one])
    (LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - D.bracket2 y, D.bracket2 y)))
    (T := fun k => {δ ∈ D.level2 3 | ∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ k : ℕ)})
    (fun k l e δ q => ⟨q.1, fun i j => (q.2 i j).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) e))⟩)
    ⟨one_mem _, fun i j => by rw [Units.val_one, one_apply]; split_ifs <;> simp⟩
    (S := {γ ∈ D.level2 3 | CellAssignment R γ}) (fun a p k b q => ⟨⟨mul_mem p.1 q.1, intStep (fun i j => (p.2 i j).1) q.2⟩, mul_mem (inv_mem p.1) q.1,
      intStep (fun i j => (p.2 i j).2) q.2⟩) (u := u) (fun b q => by
        rw [finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at q
        simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using (projector_vanishing_iff_conjugate (g b q.1) u).1 (h b q.1 q.2)) δ (ge.1 δ.2)
  simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using this

theorem bounded_congruence_tests_of_domain_and_valuation_inputs (idealUnit : Siegel2.F.domainAutomorphismProperties) (exists_bezout_on_zero_locus : vanishingSurvivesValuationStatement) : uniformLevelBound := fun D R y m h ge ay => by
  have B := h.1
  have : DomainSizeBound (hcLe3 B) D 0 := ⟨h⟩
  have : smallCols ℝ (hcLe3 B) y 0 := ⟨ay⟩
  have hRatio5 := fun u => hRatio5 lv bs hFixedPair ge m (u := u)
  have hO := le_affineLineGrading_of_le (hcLe3 B) ((D.n * R + 1) ^ (D.n * D.n)) 4
  generalize (D.n * R + 1) ^ (D.n * D.n) = c at hRatio5 hO
  have fin : {δ : D.level2 3 | ∀ i j, |δ.1.1 i j| ≤ c}.Finite :=
    ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => Set.finite_Icc (-c : ℤ) c).preimage (f := fun δ : D.level2 3 => δ.1.1)
      (Units.val_injective.comp Subtype.val_injective).injOn).subset fun δ q i j => abs_le.1 (q i j)
  have hSmallPert : ∀ δ : IntGL D.n, (∀ i j, |δ.1 i j| ≤ c) → smallCols ℝ (hcLe3 B) (act2 δ y) 8 := fun δ q =>
    have : ∀ i j, levelPowerOperator (hcLe3 B) (δ.1 i j).natAbs 4 := fun i j => .abs2 ((q i j).trans (Nat.cast_le.2 hO))
    ⟨degreeBlock _ 8⟩
  have sc : ∀ {M : SquareMatrix D.n ℂ}, hasBoundedCoords ℝ ((hcLe3 B).affineLineGrading 20) M → ∀ i j, flagWeightsSatisfy (A 21 R) (M i j) := fun q i j =>
    AlgebraicHeight.alg_bound_mono ((everyAtom.coordinate_height_transfer.2.2 (A 20 R) _ (Setup6.hundred_le_lam B)).2 fun t => q (i, j, t)) Setup6.A_comp_eq_add.le
  refine ⟨(A 9 (A 40 R)).factorial, Setup6.toPoint2 B (Setup6.up Setup6.A_comp_eq_add.le), fin.toFinset, Nat.factorial_pos _, fun O w c0 c1 c2 hLift hSpec i j => ?_⟩
  obtain ⟨pt, p0, p1, p2⟩ := exists_integral_inverse_pair O w c1
  have mv : ∀ (W : SquareMatrix D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ augmentedCoords ℂ a = augmentedCoords ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (augmentedCoords ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (PureShimura2.H.SpecialPointTorsion.ad_map_ringHom (Int.castRingHom ℂ) a).symm
  have := exists_bezout_on_zero_locus (LayeredIndex D.n) {f | ArithmeticCompatibleForms ℂ ((hcLe3 B).affineLineGrading 40) f ∧ O.valuation (f pt) < 1} (fun x => (coordMatrix x true - 1 : SquareMatrix D.n ℂ) i j) (A 40 R) (Setup6.hundred_le_lam B)
    (le_affineLineGrading_of_le (hcLe3 B) _ 40) (Set.forall_mem_insert.2 ⟨bracket2 (hcLe3 B) 40, fun f q => q.1⟩) (fun x x1 u0 => ?_) O c0 pt p0 fun f q => q.2
  · beta_reduce at this
    rwa [p1, ← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  have us : ∀ F : (LayeredIndex D.n → ℂ) → SquareMatrix D.n ℂ, ArithmeticCompatibleForms ℂ ((hcLe3 B).affineLineGrading 40) F → (∀ i j, O.valuation (F pt i j) < 1) → F x = 0 := fun F p q =>
    Matrix.ext fun i j => u0 (F · i j) ⟨fun t => p (i, j, t), q i j⟩
  refine congrFun (congrFun (sub_eq_zero.2 (one2 idealUnit (w := coordMatrix x true) (w' := coordMatrix x false) (fun i j => (x1 _).isIntegral)
    (sub_eq_zero.1 (us (fun x => coordMatrix x true * coordMatrix x false - 1) (bracket2 _ 40) fun i j => ?_)) (fun z => ?_) (fun a k => ?_)
      fun σ => hRatio5 _ fun δ k q => ?_)) i) j
  · simp only [p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have s : ∀ i, (Pi.single i 1 : Vec2 D.n ℂ) = augmentedCoords ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [augmentedCoords, Pi.single_apply]; split_ifs <;> simp
    have hConjAd : ∀ l, coordMatrix x true * ad D.L ℂ (Pi.single l 1) = ad D.L ℂ (coordMatrix x true *ᵥ Pi.single l 1) * coordMatrix x true := fun l =>
      sub_eq_zero.1 (us (fun x => coordMatrix x true * ad D.L ℂ (Pi.single l 1) - ad D.L ℂ (coordMatrix x true *ᵥ Pi.single l 1) * coordMatrix x true) (bracket2 _ 40)
        fun i j => by
          simp only [p1, s, mv, az]
          rw [← map_mul, ← map_mul, ← map_sub]
          exact c2 _ i j)
    rw [pi_eq_sum_univ' z]
    simp only [ad_sum, ad_smul, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    simp only [hConjAd]
  · have hCastEq : ∀ a : Vec2 D.n ℤ, permutationTags (countable_algebraicClosure_rat (matrixCentralizer a)) = augmentedCoords ℂ a := fun a => funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer]
    have hSpan := (everyAtom.bounded_integral_kernel (Fin D.n) (A 21 R)
        {l | ∃ δ ∈ D.level2 3, (∀ i j, |δ.1 i j| ≤ c) ∧ ∃ i, l = D.complexAdjoint (act2 δ y) i} (Setup6.hundred_le_lam       B) (le_affineLineGrading_of_le (hcLe3 B) _ 21)
        fun l ⟨δ, _, q, i, e⟩ t => by have := hSmallPert δ q; rw [e]; exact sc (M := D.complexAdjoint (act2                δ y)) (degreeBlock _ 20) i t.1).1 (matrixCentralizer a) (fun l ⟨δ, g, _, i, e⟩ => by
          rw [e]
          exact (congrFun (complexAdjoint_complexify _ (countable_algebraicClosure_rat (matrixCentralizer a))) i).trans (by
            rw [k _ ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩)]; exact ofReal_zero)) fun                             i => Rat.den_intCast _
    have := (AddSubgroup.closure_le ((coordMatrix x true - 1).mulVecLin.toAddMonoidHom.comp
      ((Rat.castHom ℂ).compLeft (Fin D.n)).toAddMonoidHom).ker).2 ?_ hSpan
    · replace this : (coordMatrix x true - 1) *ᵥ permutationTags (countable_algebraicClosure_rat (matrixCentralizer a)) = 0 := this
      rwa [hCastEq, sub_mulVec, one_mulVec, sub_eq_zero] at this
    rintro z ⟨hZMem, hDenOne⟩
    obtain ⟨a, rfl⟩ : ∃ a, z = matrixCentralizer a := ⟨fun i => (z i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (hDenOne i).1).symm⟩
    have : ∀ i, levelPowerOperator (hcLe3 B) (a i).natAbs 22 := fun i => .abs2 (by
      have := (hDenOne i).2
      rw [Setup6.A_comp_eq_add, matrixCentralizer] at this
      exact_mod_cast this)
    show (coordMatrix x true - 1) *ᵥ permutationTags (countable_algebraicClosure_rat (matrixCentralizer a)) = 0
    rw [hCastEq, sub_mulVec, one_mulVec]
    refine funext fun i => u0 (fun x => (coordMatrix x true *ᵥ augmentedCoords ℂ a - augmentedCoords ℂ a) i) ⟨bracket2 _ 40, ?_⟩
    beta_reduce
    rw [p1, mv, Pi.sub_apply, ← Int.cast_sub]
    refine hLift a (fun v hV2 => funext fun l => ofReal_injective ((congrFun (complexAdjoint_complexify v _) l).symm.trans (congrFun (map_filter_compl
      (hRatio5 _ fun δ g q => ?_) hV2) l))) i
    have e : Commute (ad D.L ℂ (permutationTags (countable_algebraicClosure_rat (matrixCentralizer a)))) (D.complexAdjoint (act2 δ y)) := (sub_eq_zero.1 ((ad_bracket_eq_commutator _ _).symm.trans
      ((congrArg _ (funext fun l => hZMem _ ⟨δ, g, q, l, rfl⟩)).trans ad_zero))).symm
    rw [mul_assoc, (show Commute _ (D.bracket2 (act2 δ y)) from (((e.smul_right I).add_right (e.pow_right 2)).smul_right _).neg_right).eq,
      ← mul_assoc, sub_mul, one_mul, EntrywiseAnalyticAt.P.digitCombo_idempotent ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩), sub_self, zero_mul]
  · have := hSmallPert δ q
    have : smallCols ℂ (hcLe3 B) ((D.bracket2 (act2 δ y)).map σ.symm) 21 := ⟨fun t => (everyAtom.algebraic_height_properties _ _ (sc (degreeBlock _ 20) t.1 t.2.1)).2.2.2.1 σ.symm⟩
    have := congrArg σ.mapMatrix (us (fun x => (1 - (D.bracket2 (act2 δ y)).map σ.symm) * coordMatrix x true * (D.bracket2 (act2 δ y)).map σ.symm) (bracket2 _ 40)
      fun i j => by
        simp only [p1]
        exact hSpec ⟨δ, k⟩ (fin.mem_toFinset.2 q) σ.symm i j)
    simp only [map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.bracket2 (act2 δ y)).map σ.symm) = D.bracket2 (act2 δ y) from σ.mapMatrix.apply_symm_apply _] at this

end PureShimuraBounds2.heightSubmodule.CuspNeighborhoods
