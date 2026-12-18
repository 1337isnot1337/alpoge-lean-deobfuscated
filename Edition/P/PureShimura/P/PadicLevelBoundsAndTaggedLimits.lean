/- Reading edition
Develops ℓ-adic entrywise level bounds for matrices, closed under sums and products, and
uses them to construct unique ℓ-adic limits of coherent integer matrix sequences
compatible with products.
-/

import P.PureShimura.R.ReductionInterfacesForLieGaloisBounds
import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing
import P.PureShimura.I.InverseGaloisMatchingProperties
import P.PureShimura.P.PoincareSeriesLocalApproximation
import P.PureShimura.G.GaloisOrbitProjectiveEquivalence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity
open Matrix Filter Topology PureShimura2.L PureShimura2.LinearGroup
open Siegel2 (NonzeroScalarProportional)
variable {n m k : ℕ} {L : LieLattice2 n}

section
variable {R S : Type} [CommRing R] [CommRing S]
theorem ad_map2 (f : R →+* S) (x : Vec2 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem ringHom_comp_mulVec2 (f : R →+* S) (A : weights5 m n R) (x : Vec2 n R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem isHomogeneous_of_int_vectors {g : SquareMatrix n R} (h : ∀ a : Vec2 n ℤ, g * ad L R (Int.castRingHom R ∘ a) = ad L R (g *ᵥ (Int.castRingHom R ∘ a)) * g) : harm L g :=
  LinearMap.congr_fun (f := (LinearMap.mulLeft R g).comp (adLinear L R)) (g := (LinearMap.mulRight R g).comp ((adLinear L R).comp g.mulVecLin))
    ((Pi.basisFun R _).ext fun i => by
      rw [Pi.basisFun_apply, show (Pi.single i 1 : Vec2 n R) = Int.castRingHom R ∘ Pi.single i 1 from funext fun j => by
        simp [Pi.single_apply]]
      exact h _)
theorem hasHomogeneousRepresentation_map2 (f : R →+* S) {g : SquareMatrix n R} (h : harm L g) : harm L (g.map f) := isHomogeneous_of_int_vectors fun a => by
  have := congrArg (·.map f) (h (Int.castRingHom R ∘ a))
  simp only [Matrix.map_mul, ad_map2, ringHom_comp_mulVec2] at this
  rwa [show f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a from funext fun _ => map_intCast f _] at this
theorem homogeneous_trans (f : R →+* S) (i : Function.Injective f) {g : SquareMatrix n R} (h : harm L (g.map f)) : harm L g := fun x =>
  Matrix.map_injective i (by simpa only [Matrix.map_mul, ad_map2, ringHom_comp_mulVec2] using h (f ∘ x))
end

theorem intCastMatrix_mul4 (A : weights5 m n ℤ) (B : weights5 n k ℤ) : queryKey (A * B) = queryKey A * queryKey B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem ratMatrixToReal_mul (A : weights5 m n ℚ) (B : weights5 n k ℚ) : realMatrix (A * B) = realMatrix A * realMatrix B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem isUnit_det_of_rank_eq {α : SquareMatrix n ℚ} (h : α.rank = n) : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℚ).symm))))
theorem neat_level_three_action (lv : F.CanonicalHeights2) : neatLevelThreeAction := fun D => by
  refine ⟨fun g ⟨⟨w, e⟩, a⟩ y u v => ?_, fun γ g y u e => congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion lv dvd_rfl u ⟨γ, g⟩ e)⟩
  have d := congrArg det (harm.killingMatrix2 a (e ▸ w.mul_inv))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ (by exact_mod_cast d))
  have z := homogeneous_trans (Int.castRingHom ℚ) Int.cast_injective a
  have k : ∀ γ : IntGL D.n, harm D.L γ.1 → ∀ y ∈ D.X, act2 γ y ∈ D.X → act2 γ '' D.X ⊆ D.X := fun γ a y u v =>
    ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, u, rfl⟩ (Set.forall_mem_image.2 fun _ t => (hasHomogeneousRepresentation_map2 (Int.castRingHom ℝ) a).periodPoints2 (cast_integral_matrix_inv_products γ).1
        (connectedComponentIn_subset _ _ t))).trans (connectedComponentIn_eq v).ge
  replace v : act2 γ y ∈ D.X := PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ ▸ v
  exact ⟨γ, HasLocalProductExpansion.mem_level_one_of_isAut lv ⟨z, (k γ z y u v).antisymm fun x t => ⟨_, k γ⁻¹ (z.inv2 γ.mul_inv) _ v ((arithmetic_action_inv_apply2 γ y).symm ▸ u) ⟨x, t, rfl⟩,
    arithmetic_action_inv_apply2 γ⁻¹ x⟩⟩, rfl⟩

variable {ℓ : ℕ} [p : Fact ℓ.Prime] {a b : ℤ} {g g' : weights5 m n ℚ_[ℓ]}
abbrev intMatrixCastLinearMap (ℓ : ℕ) [Fact ℓ.Prime] (A : weights5 m n ℤ) : weights5 m n ℚ_[ℓ] := A.map (Int.castRingHom ℚ_[ℓ])
theorem one_lt_prime_cast3 : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 p.out.one_lt
theorem integerLogHeight (j : ℕ) : 0 < ℓ ^ j := pow_pos p.out.pos j
theorem EntrywiseNormBound2.mono (h : EntrywiseNormBound2 ℓ a g) (l : b ≤ a) : EntrywiseNormBound2 ℓ b g := fun i k => (h i k).trans (zpow_le_zpow_right₀ one_lt_prime_cast3.le (neg_le_neg l))
theorem EntrywiseNormBound2.add (h : EntrywiseNormBound2 ℓ a g) (h' : EntrywiseNormBound2 ℓ a g') : EntrywiseNormBound2 ℓ a (g + g') := fun i k =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i k) (h' i k))
theorem EntrywiseNormBound2.neg2 (h : EntrywiseNormBound2 ℓ a g) : EntrywiseNormBound2 ℓ a (-g) := fun i k => (norm_neg _).trans_le (h i k)
theorem EntrywiseNormBound2.finset_sum20 {ι : Type} {s : Finset ι} {f : ι → weights5 m n ℚ_[ℓ]} (h : ∀ x ∈ s, EntrywiseNormBound2 ℓ a (f x)) : EntrywiseNormBound2 ℓ a (∑ x ∈ s, f x) :=
  Finset.sum_induction f _ (fun _ _ => EntrywiseNormBound2.add) (fun _ _ => norm_zero.trans_le (by positivity)) h
theorem EntrywiseNormBound2.mul {w : weights5 n k ℚ_[ℓ]} (h : EntrywiseNormBound2 ℓ a g) (h' : EntrywiseNormBound2 ℓ b w) : EntrywiseNormBound2 ℓ (a + b) (g * w) := fun i k => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, neg_add, zpow_add₀ (one_pos.trans one_lt_prime_cast3).ne']
  exact mul_le_mul (h i j) (h' j k) (norm_nonneg _) (by positivity)
theorem EntrywiseNormBound2.smul (h : EntrywiseNormBound2 ℓ a g) (b : ℤ) : EntrywiseNormBound2 ℓ (b + a) ((ℓ : ℚ_[ℓ]) ^ b • g) := fun i k => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_add, zpow_add₀ (one_pos.trans one_lt_prime_cast3).ne']
  exact mul_le_mul_of_nonneg_left (h i k) (by positivity)
theorem intMatrix_level_zero (A : weights5 m n ℤ) : EntrywiseNormBound2 ℓ 0 (intMatrixCastLinearMap ℓ A) := fun i k => (Padic.norm_int_le_one _).trans_eq (by simp)
theorem sameValueAt_pow_iff_normBound {A B : weights5 m n ℤ} {j : ℕ} : sameValueAt (ℓ ^ j) A B ↔ EntrywiseNormBound2 ℓ j (intMatrixCastLinearMap ℓ A - intMatrixCastLinearMap ℓ B) := forall₂_congr fun i k => by
  rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, Matrix.sub_apply, Int.cast_sub]
  rfl
theorem EntrywiseNormBound2.mul_vec_eq_of_cm_fixed_torsion {c : ℤ} {g : weights5 m n ℚ_[ℓ]} (h : EntrywiseNormBound2 ℓ c g) (x : Vec2 n ℚ_[ℓ]) : ‖g *ᵥ x‖ ≤ (ℓ : ℝ) ^ (-c) * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
      (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) (by positivity))
theorem padicCast_eq_zpow_smul {A : weights5 m n ℤ} {α : weights5 m n ℚ} {e : ℕ} (h : queryKey A = (ℓ ^ e : ℚ) • α) :
    intMatrixCastLinearMap ℓ A = (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map (Rat.castHom ℚ_[ℓ]) := Matrix.ext fun i j => by
  simpa using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun₂ h i j)
theorem tendsto_prime_zpow_neg_atTop : Tendsto (fun j : ℕ => (ℓ : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  simp only [_root_.zpow_neg, zpow_natCast]
  exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_prime_cast3 (ℓ := ℓ))).inv_tendsto_atTop
theorem tendsto_zero_of_level_bounds {x : ℕ → weights5 m n ℚ_[ℓ]} (h : ∀ j : ℕ, EntrywiseNormBound2 ℓ j (x j)) : Tendsto x atTop (𝓝 0) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => squeeze_zero_norm (fun j => h j i k) tendsto_prime_zpow_neg_atTop
theorem exists_eq_one_add (g : weights5 m n ℚ_[ℓ]) : ∀ᶠ c : ℕ in atTop, EntrywiseNormBound2 ℓ (-c) g := eventually_all.2 fun i => eventually_all.2 fun k => by
  simpa only [neg_neg, zpow_natCast] using (tendsto_pow_atTop_atTop_of_one_lt (one_lt_prime_cast3 (ℓ := ℓ))).eventually_ge_atTop ‖g i k‖
variable {u u' : ℕ → SquareMatrix n ℤ} {h h' : SquareMatrix n ℚ_[ℓ]}
theorem taggedLimit_approx (t : HasTaggedMatrixLimit ℓ u h) (j : ℕ) : EntrywiseNormBound2 ℓ j (h - intMatrixCastLinearMap ℓ (u (ℓ ^ j))) := t j
theorem taggedLimit_tendsto (t : HasTaggedMatrixLimit ℓ u h) : Tendsto (fun j => intMatrixCastLinearMap ℓ (u (ℓ ^ j))) atTop (𝓝 h) := by
  simpa using (tendsto_zero_of_level_bounds (taggedLimit_approx t)).const_sub h
theorem exists_unique_taggedLimit (c : IsCoherentSeq u) : ∃! h, HasTaggedMatrixLimit ℓ u h := by
  have d : ∀ j j' : ℕ, j ≤ j' → EntrywiseNormBound2 ℓ j (intMatrixCastLinearMap ℓ (u (ℓ ^ j')) - intMatrixCastLinearMap ℓ (u (ℓ ^ j))) := fun j j' l =>
    sameValueAt_pow_iff_normBound.1 (sameValueAt_symm (c _ _ (integerLogHeight j') (pow_dvd_pow ℓ l)))
  choose h t using fun i k => cauchySeq_tendsto_of_complete (u := fun j => (u (ℓ ^ j) i k : ℚ_[ℓ])) (cauchySeq_of_le_tendsto_0' _
    (fun j j' l => (dist_eq_norm' _ _).trans_le (d j j' l i k)) tendsto_prime_zpow_neg_atTop)
  exact existsUnique_of_exists_of_unique ⟨of h, fun j i k => le_of_tendsto ((t i k).sub_const _).norm
    ((eventually_ge_atTop j).mono fun j' l => d j j' l i k)⟩ fun _ _ a b => tendsto_nhds_unique (taggedLimit_tendsto a) (taggedLimit_tendsto b)
theorem padicCast_one : intMatrixCastLinearMap ℓ (1 : SquareMatrix n ℤ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem taggedLimit_integral (t : HasTaggedMatrixLimit ℓ u h) : EntrywiseNormBound2 ℓ 0 h := by
  have := (taggedLimit_approx t 0).add (intMatrix_level_zero (u (ℓ ^ 0)))
  rwa [sub_add_cancel] at this
theorem taggedLimit_sub_one_bound (t : HasTaggedMatrixLimit ℓ u h) {j : ℕ} (c : sameValueAt (ℓ ^ j) (u (ℓ ^ j)) 1) : EntrywiseNormBound2 ℓ j (h - 1) := by
  have := (taggedLimit_approx t j).add (sameValueAt_pow_iff_normBound.1 c)
  rwa [sub_add_sub_cancel, padicCast_one] at this
theorem taggedLimit_mul (t : HasTaggedMatrixLimit ℓ u h) (t' : HasTaggedMatrixLimit ℓ u' h') : HasTaggedMatrixLimit ℓ (fun N => u' N * u N) (h' * h) := fun j => by
  have := (((taggedLimit_approx t' j).mul (taggedLimit_integral t)).mono (add_zero _).ge).add (((intMatrix_level_zero (u' (ℓ ^ j))).mul (taggedLimit_approx t j)).mono (zero_add _).ge)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, ← Matrix.map_mul] at this
  exact this
theorem limit_mul_eq_of_congr {v : ℕ → SquareMatrix m ℤ} {w : SquareMatrix m ℚ_[ℓ]} {A B : weights5 m n ℤ} (t : HasTaggedMatrixLimit ℓ u h) (t' : HasTaggedMatrixLimit ℓ v w)
    (c : ∀ N, 0 < N → sameValueAt N (v N * A) (B * u N)) : w * intMatrixCastLinearMap ℓ A = intMatrixCastLinearMap ℓ B * h := sub_eq_zero.1 (tendsto_nhds_unique
  (((Continuous.tendsto (f := fun q : SquareMatrix m ℚ_[ℓ] × SquareMatrix n ℚ_[ℓ] => q.1 * intMatrixCastLinearMap ℓ A - intMatrixCastLinearMap ℓ B * q.2) (by fun_prop) (w, h)).comp
    ((taggedLimit_tendsto t').prodMk_nhds (taggedLimit_tendsto t)))) (tendsto_zero_of_level_bounds fun j => by
      have := sameValueAt_pow_iff_normBound.1 (c _ (integerLogHeight (ℓ := ℓ) j))
      simp only [Matrix.map_mul] at this
      exact this))
theorem taggedLimit_one (c : ∀ N, 0 < N → sameValueAt N (u N) 1) : HasTaggedMatrixLimit ℓ u 1 := fun j => by
  have := sameValueAt_pow_iff_normBound.1 (sameValueAt_symm (c _ (integerLogHeight (ℓ := ℓ) j)))
  rw [padicCast_one] at this
  exact this

theorem proportional_of_fixed_ratios {ι : Type} {x : ι → ℂ} (x0 : x ≠ 0) {σ : ℂ ≃+* ℂ} (f : ∀ i j, σ (x i / x j) = x i / x j) : NonzeroScalarProportional x fun i => σ (x i) := by
  obtain ⟨j, (a : x j ≠ 0)⟩ := Function.ne_iff.1 x0
  have b := (map_ne_zero σ).2 a
  exact ⟨σ (x j) / x j, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← f, map_div₀, div_mul_cancel₀ _ b]⟩
theorem group_compatibility_of_lifts (lv : F.CanonicalHeights2) (hStabFixes2 : StabilizerFixesCentralizerModLevel) (S : Scheme2) : GaloisLimitStatement S := fun D ℓ _ y m => by
  classical
  generalize S.C D = C
  have co : ∀ {σ u}, C.GaloisCompatibleData σ y y u → IsCoherentSeq u := fun t => (C.wf _ _ _ _ t).2.2.2.1
  refine ⟨fun σ u t => ⟨exists_unique_taggedLimit (co t), fun u' t' N q => ?_⟩, fun M q => ?_, fun s => ⟨⟨⟨C.rho2 ℓ s y, ?_⟩, .refl ℂ, fun _ => 1, fun _ _ => rfl,
    (C.one y m _ _).2 ⟨1, one_mem _, (PrimeFiltrationFamily.arithmeticAction_one_apply y).symm, fun _ _ => congr_refl2⟩, taggedLimit_one fun _ _ => congr_refl2⟩, rfl, ?_⟩⟩
  · obtain ⟨w, a, b⟩ := C.inv _ _ _ _ t
    obtain ⟨γ, c, d, e⟩ := (C.one y m _ _).1 (σ.symm_trans_self ▸ C.mul _ _ _ _ _ _ _ a t')
    obtain rfl := (neat_level_three_action lv D).2 γ c y m d.symm
    have t1 := sameValueAt_mul2 (e N q) (congr_refl2 (A := u N))
    have t2 := sameValueAt_mul2 (congr_refl2 (A := u' N)) (b N q)
    simp only [Units.val_one, one_mul, mul_one, mul_assoc] at t1 t2
    exact sameValueAt_trans (sameValueAt_symm t1) t2
  · have q' : 0 < 3 * M := by omega
    have B := (C.base _ q' (dvd_mul_right 3 M)).1
    refine ⟨insert (C.ζ (3 * M)) (Finset.univ.image fun p : _ × _ => C.θ (3 * M) y p.1 / C.θ (3 * M) y p.2), fun σ f => ?_⟩
    obtain ⟨a, b⟩ := C.ex _ σ q' (dvd_mul_right 3 M) (f _ (Finset.mem_insert_self _ _))
    obtain ⟨y', u, c, d⟩ := a y m
    obtain ⟨γ, i, rfl⟩ := (B.sep y m y' (b _ _ _ c d).2.1).1 (FiniteCoords.orthogonal_trans (proportional_of_fixed_ratios (B.model.ne y m) fun i j =>
      f _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))) (b _ _ _ c d).2.2)
    have e := ((inverse_matching_holds D (correspondenceOfDatum C) _ _ _ _ c).2.2.1 _ (inv_mem (roundedWeight_le_scaled (dvd_mul_right 3 M) i))).1
    rw [arithmetic_action_inv_apply2] at e
    exact ⟨_, e, sameValueAt_trans (co e _ _ q' (dvd_mul_left M 3)) (sameValueAt_of_dvd (dvd_mul_left M 3)
      (by simpa using sameValueAt_mul2 (((lv D _).1 _).1 (inv_mem i)).2 d))⟩
  · rintro _ _ ⟨σ, u, a, b, c⟩ ⟨σ', u', a', b', c'⟩
    exact ⟨_, _, fun z i => (congrArg σ (a' z i)).trans (a z i), C.mul _ _ _ _ _ _ _ b' b, taggedLimit_mul c' c⟩
  · rintro g ⟨σ, u, a, b, c⟩
    obtain ⟨w, d, e⟩ := C.inv _ _ _ _ b
    obtain ⟨g', f, -⟩ := exists_unique_taggedLimit (ℓ := ℓ) (co d)
    have o := (exists_unique_taggedLimit ((co d).mul (co b))).unique (taggedLimit_mul c f) (taggedLimit_one e)
    refine ⟨⟨IsUnit.of_mul_eq_one_right _ o, isHomogeneous_of_int_vectors fun x => sub_eq_zero.1 (tendsto_nhds_unique ((Continuous.tendsto
      (f := fun q : SquareMatrix D.n ℚ_[ℓ] => q * ad D.L _ (Int.castRingHom _ ∘ x) - ad D.L _ (q *ᵥ (Int.castRingHom _ ∘ x)) * q)
        (by unfold ad; fun_prop) g).comp (taggedLimit_tendsto c)) (tendsto_zero_of_level_bounds fun j => by
          have := sameValueAt_pow_iff_normBound.1 ((C.wf _ _ _ _ b).2.2.2.2 _ (integerLogHeight (ℓ := ℓ) j) x).1
          simp only [Matrix.map_mul, ad_map2, ringHom_comp_mulVec2] at this
          exact this))⟩, taggedLimit_integral c,
      ⟨g', ⟨_, _, fun z i => σ.symm_apply_eq.2 (a z i).symm, d, f⟩, o⟩, fun x i => ?_⟩
    obtain ⟨r, A, -, hAProp, j, -⟩ := exists_common_denominator_vec x x
    have := limit_mul_eq_of_congr (A := replicateCol (Fin 1) A) (B := replicateCol (Fin 1) A) (taggedLimit_one (u := fun _ => 1) fun _ _ => congr_refl2) c fun N q k _ => by
      rw [Matrix.mul_one]
      refine hStabFixes2 D C σ y u b A ?_ N k q
      rw [j, show countable_algebraicClosure_rat ((r : ℚ) • x) = (r : ℝ) • countable_algebraicClosure_rat x from funext fun _ => by simp [countable_algebraicClosure_rat], mulVec_smul, show _ *ᵥ countable_algebraicClosure_rat x = 0 from i, smul_zero]
    have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
      simpa [matrixCentralizer] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
    refine smul_right_injective _ (Nat.cast_ne_zero.2 hAProp.ne' : (r : ℚ_[ℓ]) ≠ 0) ?_
    simp only [← mulVec_smul, z]
    rw [Matrix.mul_one] at this
    exact funext fun k => congrFun₂ this k 0

end PureShimura2.baseMultiplicity
