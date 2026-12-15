/- Reading edition
Proves composition rules for linear polynomial substitution, rank equality from equal
kernels, row factorization and nilpotence of adjoint eigenvectors, then derives bounded
coordinate descent under stated hypotheses.
-/

import P.PureShimura.K.KernelProjectionAndRowVanishing

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Complex Filter Topology PureShimura2.L
open scaleFactor5 (LocalAlgebraicChart)
open normProduct (GradedPairingData)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (mem_periodPoints_of_mem_domain adjoint_antiholoProj_eigen adjoint_holoProj_eigen positive_proj_eq_self_of_eigen_I holoProj_mulVec_eq antiholoProj_mulVec_eq)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n N N' N'' : ℕ} {c : FiniteCoords μ n} {y : Vec2 D.n ℝ} {A B R : Type} [CommRing A] [CommRing B]
  [CommRing R]

theorem substPoly_comp (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') R)
    (Q : MvPolynomial (Fin N) A) : hbStep φ' h (hbStep φ g Q) = hbStep (φ'.comp φ) (g.map φ' * h) Q := by
  refine (MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom _ _) _ _ Q).trans (congrArg₂ (MvPolynomial.eval₂ · · Q)
    (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ _) ?_)
  rw [comp_mulVec4, Matrix.map_mul, ← mulVec_mulVec]
  exact congrArg₂ _ (Matrix.ext fun _ _ => MvPolynomial.eval₂Hom_C _ _ _) (funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
theorem substPoly_one (φ : A →+* B) (Q : MvPolynomial (Fin N) A) : hbStep φ 1 Q = MvPolynomial.map φ Q := by
  rw [hbStep, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, MvPolynomial.map_eq_eval₂Hom_C_comp]; rfl
theorem map_substPoly (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    MvPolynomial.map φ' (hbStep φ g Q) = hbStep (φ'.comp φ) (g.map φ') Q := by rw [← substPoly_one, substPoly_comp, Matrix.mul_one]
theorem substPoly_mul (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') B) (Q : MvPolynomial (Fin N) A) :
    hbStep φ (g * h) Q = hbStep (.id B) h (hbStep φ g Q) := (substPoly_comp φ (.id B) g h Q).symm
theorem substPoly_map_id (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    hbStep (.id B) g (MvPolynomial.map φ Q) = hbStep φ g Q := by rw [← substPoly_one, ← substPoly_mul, Matrix.one_mul]
theorem rank_eq_of_same_kernel {m : ℕ} {S : Matrix (Fin N) (Fin m) ℂ} {T : Matrix (Fin N') (Fin m) ℂ} (h : ∀ x, S *ᵥ x = 0 ↔ T *ᵥ x = 0) :
    S.rank = T.rank := add_right_cancel (S.mulVecLin.finrank_range_add_finrank_ker.trans
  ((Submodule.ext h : LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin) ▸ T.mulVecLin.finrank_range_add_finrank_ker.symm))
theorem factor_through_of_kernel {E : Matrix (Fin N) (Fin D.n) ℂ} {X : Matrix (Fin D.n) (Fin N) ℂ} {S : Matrix (Fin N') (Fin D.n) ℂ} (e : E * X = 1)
    (h : ∀ x, E *ᵥ x = 0 → S *ᵥ x = 0) : S * X * E = S := ext_iff_mulVec.2 fun x => by
  rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub]
  exact h _ (by rw [mulVec_sub, mulVec_mulVec, e, one_mulVec, sub_self])
theorem eq_of_mul_right_inverse {F : Type} [CommRing F] {m : ℕ} {ι : Type} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (e : E * X = 1)
    {S T : Matrix ι (Fin N) F} (h : S * E = T * E) : S = T := by
  simpa only [Matrix.mul_assoc, e, Matrix.mul_one] using congrArg (· * X) h
theorem isUnit_of_mul_isUnit {a b : SquareMatrix N B} (h : IsUnit (a * b)) : IsUnit a :=
  (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (det_mul a b ▸ (isUnit_iff_isUnit_det _).1 h))
theorem ad_pow_three_eq_zero (hy : y ∈ D.X) {s : ℂ} (hs : s * s = -1) {q : Vec2 D.n ℂ} (e : D.complexAdjoint y *ᵥ q = s • q) : ad D.L ℂ q ^ 3 = 0 :=
  ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.cube_apply_eq_zero (E := (D.complexAdjoint y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) hs (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ResidueVector (mem_periodPoints_of_mem_domain hy)) (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.shift e) x

section
variable {P : isChartPlace A N n} {φ : A →+* μ.M} {𝓔 : Matrix (Fin N) (Fin D.n) μ.M} (ok : P.withinBounds) (re : Real c P φ 𝓔)
include ok re
theorem frame_row_mem_of_closed (U : AddSubmonoid (Vec2 D.n μ.M)) (s : ∀ a, ∀ r ∈ U, φ a • r ∈ U) (h : ∀ w b, c.row w b ∈ U) (i : Fin N) :
    𝓔 i ∈ U := by
  obtain ⟨k, z, r, e⟩ := Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
  choose w b p using fun j => (r j).2
  refine (congrArg (· ∈ U) ?_).mp (U.sum_mem (t := univ) fun j _ => s (z j) _ (h (w j) (b j)))
  simp only [← realized_jet_row_eq re, ← smul_vecMul, ← sum_vecMul]
  refine (congrArg (· ᵥ* 𝓔) (funext fun l => ?_)).trans (single_one_vecMul i 𝓔)
  simpa [p, Pi.single_apply, apply_ite φ] using congrArg φ (congrFun e l)
theorem mulVec_eq_of_rows_agree {u v : Vec2 D.n μ.M} (h : ∀ w b, c.row w b ⬝ᵥ u = c.row w b ⬝ᵥ v) : 𝓔 *ᵥ u = 𝓔 *ᵥ v := funext fun i =>
  frame_row_mem_of_closed ok re ⟨⟨{r | r ⬝ᵥ u = r ⬝ᵥ v}, fun a b => by simp only [Set.mem_setOf_eq, add_dotProduct] at *; rw [a, b]⟩, by simp⟩
    (fun _ _ a => (smul_dotProduct _ _ _).trans ((congrArg _ a).trans (smul_dotProduct _ _ _).symm)) h i
theorem frame_section_row_values {Y : Matrix (Fin D.n) (Fin N) μ.M} (e : 𝓔 * Y = 1) : (∀ b, c.row [] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = 0) ∧
    ∀ i b, c.row [i] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = if i = b then -1 else 0 := by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  simp only [← realized_jet_row_eq re, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec, ← φ.map_dotProduct, ok.hsCompat]
  refine ⟨fun b => ?_, fun i b => by split_ifs <;> simp⟩
  have a := congrArg (· *ᵥ Y *ᵥ (φ ∘ P.h)) (re.lie.2 (Y *ᵥ (φ ∘ P.h)))
  simp only [← mulVec_mulVec, show ∀ x, ad D.L μ.M x *ᵥ x = 0 from fun x => funext fun k =>
    CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_antisymm x x) k), mulVec_zero] at a
  have g := congrArg (fun M => φ ∘ (M *ᵥ P.h)) ok.inducedMap.2
  simp only [mulVec_mulVec _ 𝓔, e, one_mulVec, isChartPlace.ad] at a
  simp only [← mulVec_mulVec, comp_mulVec4 φ P.l (_ *ᵥ _), comp_mulVec4 φ (continuous_ad _ _), structureCombination_map, ← a, mulVec_zero, neg_mulVec] at g
  exact neg_eq_zero.1 ((map_neg φ _).symm.trans (congrFun g b).symm)
end
theorem lift (hy : y ∈ D.X) {ι κ : Type} {S : Matrix ι κ μ.M} {S'} (h : entrywiseSpecializes μ y S S') {ε : μ.O y →ₐ[ℂ] ℂ} (e : ∀ a, ε a = μ.val y a) :
    ∃ S₁ : Matrix ι κ (μ.O y), S₁.map (μ.O y).val.toRingHom = S ∧ S₁.map ε.toRingHom = S' :=
  ⟨of fun i j => ⟨_, (h i j).1⟩, rfl, Matrix.ext fun i j => (e _).trans (h i j).2⟩

theorem height_condition_of_subgroup_vanishing (ch : PureShimura2.N.BoundedFrobeniusPrime) (idealUnit : PureShimura2.N.domainAutomorphismProperties) (aevalTower_aeval_scaled : DerivationFromBoundedRelations) : LocalStructureStatement :=
    fun D s l H ν 𝒬 E₀ sh ⟨_, ⟨rk, hRelativeMass, hTraceLift, hRelZero, _⟩, hRegularOfDiffZero⟩ K μ c A _ P φ 𝓔 y ε ok re r v => by
  have hy := r.1
  obtain ⟨⟨hPrime, hIntegerLift⟩, -, hInvAux⟩ := sh.inv
  replace hIntegerLift := fun g => (hIntegerLift ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hPrime.factorial_ne_zero)⟩ g).1
  rw [← sh.standard_statement.1] at hIntegerLift hInvAux
  have o : ∀ i k, 𝓔 i k ∈ μ.O y := frame_row_mem_of_closed ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩, fun _ => zero_mem _⟩
    (fun a _ b k => mul_mem (v a).1 (b k)) (row_mem2 r)
  have ev : entrywiseSpecializes μ y 𝓔 (𝓔.map (μ.val y)) := fun i k => ⟨o i k, rfl⟩
  refine ⟨o, ?_⟩
  generalize 𝓔.map (μ.val y) = V at ev
  have mv := fun (z : Vec2 D.n ℂ) i => consistentBlockSum.ofReal_dotProduct hy (ev i) fun k => consistentBlockSum.const hy (z k)
  have lm : ∀ z, V * ad D.L ℂ z = P.ad ε (V *ᵥ z) * V := fun z => Matrix.ext fun i j =>
    (ev.mul hy (entrywiseSpecializes.ad hy fun k => consistentBlockSum.const hy (z k)) i j).2.symm.trans ((congrArg (fun M => μ.val y (M i j)) (re.lie.2 _)).trans
      ((entrywiseSpecializes.continuous_ad hy (fun _ _ _ => v _) (mv z)).mul hy ev i j).2)
  have hRowCompEqVecMul : ∀ w b, μ.val y ∘ c.row w b = (ε ∘ P.jets w b) ᵥ* V := fun w b => realized_jet_row_eq re w b ▸ funext fun k =>
    (consistentBlockSum.ofReal_dotProduct hy (fun i => v _) fun i => ev i k).2
  have hVKernelIff : ∀ x, V *ᵥ x = 0 ↔ stripRegion D x := fun x => ⟨fun h => (((aevalTower_aeval_scaled D K μ _ c).2 y r).1 x).2.2.1 fun w b _ => by
    rw [hRowCompEqVecMul, ← dotProduct_mulVec, h, dotProduct_zero], fun h => funext fun i => (mv x i).2.symm.trans ((congrArg _ (congrFun
      ((mulVec_eq_of_rows_agree ok re fun w b => ((aevalTower_aeval_scaled D K μ _ c).1 x h w b).trans (dotProduct_zero _).symm).trans (mulVec_zero _)) i)).trans
        (consistentBlockSum.topPath hy).2)⟩
  obtain ⟨Y, hY⟩ := exists_right_inverse_of_full_rank ((rank_eq_of_same_kernel fun x => (hVKernelIff x).trans (hTraceLift x).symm).trans rk)
  obtain ⟨X, hX⟩ := exists_right_inverse_of_full_rank rk
  obtain ⟨lieMatrix, hM⟩ := exists_right_inverse_of_full_rank re.lie.1
  have hRowEvalEq : ∀ w b z, consistentBlockSum μ y (c.row w b ⬝ᵥ lieMatrix *ᵥ (φ ∘ P.h)) z → (μ.val y ∘ c.row w b) ⬝ᵥ Y *ᵥ (ε ∘ P.h) = z := fun w b z e => by
    rw [← realized_jet_row_eq re, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec] at e
    rw [hRowCompEqVecMul, ← dotProduct_mulVec, mulVec_mulVec, hY, one_mulVec]
    exact (consistentBlockSum.ofReal_dotProduct hy (fun i => v _) fun i => v _).2.symm.trans e.2
  obtain ⟨p, p1, -, -, -, hPSpec⟩ := hPoint4 idealUnit aevalTower_aeval_scaled r (fun b => hRowEvalEq _ _ _ ((frame_section_row_values ok re hM).1 b ▸ consistentBlockSum.topPath hy)) fun i b => hRowEvalEq _ _ _ (by
    rw [(frame_section_row_values ok re hM).2]; split_ifs; exacts [(consistentBlockSum.one2 hy).neg2 hy, consistentBlockSum.topPath hy])
  rw [← hVKernelIff, mulVec_sub, mulVec_mulVec, hY, one_mulVec, sub_eq_zero] at hPSpec
  have hChartAux := EntrywiseAnalyticAt.P.chart_single_step_contraction ch idealUnit hy
  have hVXEZeroEqV : V * X * E₀ = V := factor_through_of_kernel hX fun x h => (hVKernelIff x).2 ((hTraceLift x).1 h)
  refine ⟨?_, fun g gi => ?_⟩
  · have ex : ∀ Z, ad D.L ℂ Z ^ 3 = 0 → Lie.truncatedExp s.L (E₀ *ᵥ Z) * E₀ = E₀ * D.e2 Z ∧ Lie.truncatedExp s.L (E₀ *ᵥ Z) ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ := fun Z z =>
      ⟨by simp only [Lie.truncatedExp, Datum2.e2, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, sq, ← Matrix.mul_assoc E₀, hRelativeMass, Matrix.mul_assoc (ad s.L ℂ _)], hInvAux _ (eq_of_mul_right_inverse hX (by
          simpa only [pow_three, ← Matrix.mul_assoc E₀, hRelativeMass, Matrix.mul_assoc (ad s.L ℂ _), Matrix.mul_zero, Matrix.zero_mul]
            using congrArg (E₀ * ·) z))⟩
    have t := (EntrywiseAnalyticAt.P.chart2 ch idealUnit hy).2.1.2
    have e1 : D.complexAdjoint D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y := (((ch D).1 _ EntrywiseAnalyticAt.P.base_point_mem_domain).2 y hy).1 ▸ adjoint_holoProj_eigen D.mem _
    obtain ⟨q, hQEigenI, hEActionEq⟩ : ∃ q, D.complexAdjoint y *ᵥ q = I • q ∧ EntrywiseAnalyticAt.P.E D y *ᵥ (-I • permutationTags D.y₀) = -I • permutationTags y + p - q :=
      ⟨p - I • (permutationTags y - EntrywiseAnalyticAt.P.E D y *ᵥ permutationTags D.y₀), by rw [mulVec_sub, p1, mulVec_smul, ← t, adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain hy), smul_sub I p],
        by rw [mulVec_smul]; module⟩
    obtain ⟨a1, a2⟩ := ex (-D.co D.y₀ y) (ad_pow_three_eq_zero EntrywiseAnalyticAt.P.base_point_mem_domain FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.negI_mul_negI (by rw [mulVec_neg, e1, smul_neg]))
    obtain ⟨qWitness, hQWitness⟩ := ex q (ad_pow_three_eq_zero hy I_mul_I hQEigenI)
    have m := mul_mem a2 hQWitness
    have z : (Lie.truncatedExp s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.truncatedExp s.L (E₀ *ᵥ q) * E₀) *ᵥ (-I • permutationTags y + p) = E₀ *ᵥ (-I • permutationTags D.y₀) := by
      have z0 : ∀ u, D.complexAdjoint y *ᵥ u = I • u → ad D.L ℂ q *ᵥ u = 0 := fun u e => by
        rw [← positive_proj_eq_self_of_eigen_I e, mulVec_mulVec, EntrywiseAnalyticAt.P.exists_fourth_roots hy hQEigenI, zero_mulVec]
      have hAdQEqNegQ : ad D.L ℂ q *ᵥ (-I • permutationTags y + p) = -q := by
        rw [mulVec_add, z0 p p1, add_zero, mulVec_smul, ad_mul_vec_antisymm, show ad D.L ℂ (permutationTags y) *ᵥ q = _ from hQEigenI, neg_smul_neg, smul_smul,
          I_mul_I, neg_one_smul]
      rw [Matrix.mul_assoc, qWitness, ← Matrix.mul_assoc, a1, ← mulVec_mulVec, ← mulVec_mulVec, show D.e2 q *ᵥ _ = _ from Eq.trans (by
        rw [Datum2.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, hAdQEqNegQ, mulVec_neg, z0 q hQEigenI, neg_zero,
          smul_zero, add_zero, sub_eq_add_neg]) hEActionEq.symm, mulVec_mulVec _ (D.e2 _), FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.e2_neg_mul_self D.mem e1, one_mulVec]
    generalize Lie.truncatedExp s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.truncatedExp s.L (E₀ *ᵥ q) = k at m z
    obtain ⟨u, hUSpec⟩ := ((hIntegerLift k).1 m).1
    have hKEZeroYVEqKEZero : k * E₀ * Y * V = k * E₀ := factor_through_of_kernel hY fun x h => by rw [← mulVec_mulVec, (hTraceLift x).2 ((hVKernelIff x).1 h), mulVec_zero]
    have hAdIntertwine : ∀ x, k * E₀ * Y * P.ad ε (V *ᵥ x) = ad s.L ℂ ((k * E₀) *ᵥ x) * (k * E₀ * Y) := fun x => eq_of_mul_right_inverse hY (by
      rw [Matrix.mul_assoc _ _ V, ← lm, ← Matrix.mul_assoc, Matrix.mul_assoc (ad _ _ _), hKEZeroYVEqKEZero, Matrix.mul_assoc, hRelativeMass,
        ← Matrix.mul_assoc, hUSpec, mulVec_mulVec, Matrix.mul_assoc])
    refine ⟨k * E₀ * Y, k, m, ⟨isUnit_of_mul_isUnit (b := V * X) (by
      rwa [← Matrix.mul_assoc, hKEZeroYVEqKEZero, Matrix.mul_assoc, hX, mul_one]), fun x => ?_, ?_⟩, hKEZeroYVEqKEZero⟩
    · simpa only [mulVec_mulVec, hY, one_mulVec] using hAdIntertwine (Y *ᵥ x)
    · rw [hPSpec, hAdIntertwine, z, eq_of_mul_right_inverse hX ((hRelativeMass _).symm.trans (((congrArg _ (ad_smul _ _))).trans hRegularOfDiffZero))]
  have u := (isUnit_iff_isUnit_det _).1 gi.1
  have lE : ∀ x, g * V * ad D.L ℂ x = ad s.L ℂ ((g * V) *ᵥ x) * (g * V) := fun x => by
    rw [Matrix.mul_assoc, lm, ← Matrix.mul_assoc, gi.2.1, mulVec_mulVec, Matrix.mul_assoc]
  have hGVKernelIff : ∀ x, (g * V) *ᵥ x = 0 ↔ stripRegion D x := fun x => by
    rw [← hVKernelIff, ← mulVec_mulVec]; exact ⟨eq_zero_of_mulVec_eq_zero u.ne_zero, fun h => by rw [h, mulVec_zero]⟩
  have hLEAtShift := lE (-I • permutationTags y + p)
  rw [← mulVec_mulVec, ← hPSpec, ad_frame_eq_grading gi] at hLEAtShift
  have hGVRightInv : g * V * (Y * g⁻¹) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hY, one_mul, mul_nonsing_inv _ u]
  have hGVXEZeroEqGV : g * V * X * E₀ = g * V := by rw [Matrix.mul_assoc g, Matrix.mul_assoc g, hVXEZeroEqV]
  refine ⟨?_, fun t => ?_⟩
  · generalize g * V = E at lE hGVKernelIff hLEAtShift hGVRightInv
    have hRankPreserved : ∀ (E : Matrix (Fin s.N) (Fin D.n) ℂ) y, y ∈ D.X → (∀ x, E *ᵥ x = 0 ↔ stripRegion D x) → (E * D.bracket2 y).rank = (D.bracket2 y).rank :=
      fun E y m k => rank_eq_of_same_kernel fun x => by
        rw [← mulVec_mulVec, k]
        exact ⟨fun h => (smul_eq_zero_iff_right I_ne_zero).1 ((adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain m) x).symm.trans (h y m)),
          fun h => h ▸ fun _ _ => mulVec_zero _⟩
    have hRowAdEigen : ∀ a x, E a ⬝ᵥ ad D.L ℂ (-I • permutationTags y + p) *ᵥ x = (((s.w a : ℕ) : ℂ) - 1) * (E a ⬝ᵥ x) := fun a x =>
      (congrFun (mulVec_mulVec x E _) a).trans (by rw [hLEAtShift, ← mulVec_mulVec, intervalGrading, mulVec_diagonal]; rfl)
    have hRowVanishes : ∀ a x, s.w a ≠ 2 → D.complexAdjoint y *ᵥ x = I • x → E a ⬝ᵥ x = 0 := fun a x h e => eq_zero_of_mul_sub (s := s) (two_ne_zero.isUnit)
      (Fin.lt_last_iff_ne_last.2 h) (by
        have := hRowAdEigen a x
        rw [ad_add, add_mulVec, ← positive_proj_eq_self_of_eigen_I e, mulVec_mulVec _ (ad _ _ p), EntrywiseAnalyticAt.P.exists_fourth_roots hy p1, zero_mulVec, add_zero, positive_proj_eq_self_of_eigen_I e, ad_smul,
          smul_mulVec, show ad D.L ℂ (permutationTags y) *ᵥ x = _ from e, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
        rw [Fin.val_last, Nat.cast_two]; linear_combination this)
    refine ⟨rank_eq_of_right_inverse hGVRightInv, lE, hGVKernelIff, ?_, fun a => ⟨fun h => dotProduct_eq_zero _ fun x => by
      rw [← dotProduct_mulVec, hRowVanishes a _ h (adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain hy) x)], fun h => dotProduct_eq _ _ fun x => ?_⟩⟩
    · rw [hRankPreserved E y hy hGVKernelIff, ← hRelZero, hRankPreserved E₀ _ EntrywiseAnalyticAt.P.base_point_mem_domain hTraceLift]
      exact le_antisymm ((congrArg rank ((mul_nonsing_inv_cancel_left _ _ hChartAux.u).symm.trans (congrArg _ hChartAux.b.symm))).trans_le
        ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))) ((congrArg rank ((nonsing_inv_mul_cancel_left _ _ hChartAux.u).symm.trans
          (congrArg _ hChartAux.a.symm))).trans_le ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _)))
    · have a0 : ad D.L ℂ (permutationTags y) *ᵥ (x - D.pm y *ᵥ x - D.bracket2 y *ᵥ x) = 0 := by
        simp only [holoProj_mulVec_eq, antiholoProj_mulVec_eq, Datum2.complexAdjoint, mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ResidueVector (mem_periodPoints_of_mem_domain hy)]
        module
      have hWeightNeTwo : s.w a ≠ 2 := by simp [h]
      have := hRowAdEigen a (x - D.pm y *ᵥ x - D.bracket2 y *ᵥ x)
      rw [ad_add, add_mulVec, ad_smul, smul_mulVec, a0, smul_zero, zero_add, hRowVanishes a _ hWeightNeTwo ((FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.shift p1 _).trans (by
        rw [a0, mulVec_zero, zero_add])), dotProduct_sub, dotProduct_sub, hRowVanishes a _ hWeightNeTwo (adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain hy) x), h] at this
      rw [← dotProduct_mulVec]
      simp only [Fin.val_zero, Nat.cast_zero] at this
      linear_combination -this
  have tV : ∀ Q ∈ 𝒬, hbStep ε V (P.τ Q) = hbStep (Int.castRingHom ℂ) E₀ Q := fun Q m => by
    obtain ⟨η, e⟩ := (μ.hom y hy).1
    obtain ⟨S, s1, s2⟩ := lift hy ev e
    obtain ⟨T, t1, t2⟩ := lift hy (entrywiseSpecializes.const hy E₀) e
    have := congrArg (MvPolynomial.map η.toRingHom) (MvPolynomial.map_injective (μ.O y).val.toRingHom Subtype.val_injective
      (a₁ := hbStep (φ.codRestrict (μ.O y) fun a => (v a).1) S (P.τ Q)) (a₂ := hbStep (Int.castRingHom _) T Q) (by
        rw [map_substPoly, map_substPoly, s1, t1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]; exact t Q m))
    rwa [map_substPoly, map_substPoly, s2, t2, RingHom.ext_int (RingHom.comp _ (Int.castRingHom _)) (Int.castRingHom _),
      show η.toRingHom.comp _ = ε from RingHom.ext fun a => (e _).trans (v a).2] at this
  refine ⟨fun i => ⟨g * V * X, (hIntegerLift _).2 ⟨⟨.of_mul_eq_one (E₀ * (Y * g⁻¹)) (by rw [← Matrix.mul_assoc, hGVXEZeroEqGV, hGVRightInv]), fun x => eq_of_mul_right_inverse hX ?_⟩,
    fun Q m => by rw [substPoly_mul, substPoly_mul, i.2 Q m, substPoly_map_id, tV Q m, ← substPoly_mul, hX, substPoly_one]⟩, hGVXEZeroEqGV.symm⟩, fun ⟨k, m, e⟩ => ⟨gi, fun Q a => by
      rw [← mul_one g, ← hY, ← Matrix.mul_assoc, e, substPoly_mul, substPoly_mul, ((hIntegerLift k).1 m).2 Q a, substPoly_map_id, ← tV Q a, ← substPoly_mul, hY, substPoly_one]⟩⟩
  have := hRelativeMass (X *ᵥ x)
  rw [mulVec_mulVec, hX, one_mulVec] at this
  rw [Matrix.mul_assoc _ _ E₀, ← this, ← Matrix.mul_assoc, hGVXEZeroEqGV, lE, Matrix.mul_assoc (ad _ _ _), hGVXEZeroEqGV, mulVec_mulVec]

end PureShimura2.matrixSubring2.P
