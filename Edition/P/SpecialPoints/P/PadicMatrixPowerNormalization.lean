/- Reading edition
Shows that factorial powers of algebraic root norms are integral powers of the prime and
establishes a matrix normalization result with bounded powers and inverses.
-/

import P.SpecialPoints.P.PadicReductionAndCountingStatements
import P.PureShimura.J.JordanTorusPowerMembership

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.PadicQuantitativeReduction
open Matrix Polynomial PureShimura2 PureShimura2.LatticeModel PureShimura2.LatticeModel.B PureShimura2.L
theorem norm2 {q n : ℕ} [Fact q.Prime] {f : ℚ_[q][X]} (hAtZero3 : f ≠ 0) (d : f.natDegree ≤ n) {μ : PadicAlgCl q} (m0 : μ ≠ 0)
    (h : aeval μ f = 0) : ∃ a : ℤ, ‖μ‖ ^ n.factorial = (q : ℝ) ^ a := by
  have i : IsIntegral ℚ_[q] μ := Algebra.IsIntegral.isIntegral μ
  have p0 := minpoly.natDegree_pos i
  obtain ⟨k, hk⟩ := Nat.dvd_factorial p0 ((natDegree_le_of_dvd (minpoly.dvd _ _ h) hAtZero3).trans d)
  have e : ‖μ‖ = ‖(minpoly ℚ_[q] μ).coeff 0‖ ^ (1 / (minpoly ℚ_[q] μ).natDegree : ℝ) :=
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow _ _ μ
  refine ⟨-((minpoly ℚ_[q] μ).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul, e, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) p0.ne',
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero i m0), _root_.zpow_mul, _root_.zpow_natCast]

theorem exists_bounded_power_correction : BoundedPowerCorrection := fun n L q _ x hk a ⟨f, fs, hAtZero3⟩ => by
  classical
  let ι := algebraMap ℚ_[q] (PadicAlgCl q)
  let Φ : SquareMatrix n ℚ_[q] →+* SquareMatrix n (PadicAlgCl q) := ι.mapMatrix
  have hPhiInjective : Function.Injective Φ := Matrix.map_injective ι.injective
  have hPhiAeval : ∀ (A : SquareMatrix n ℚ_[q]) (P : ℚ_[q][X]), Φ (aeval A P) = aeval (Φ A) (P.map ι) := fun A P => by
    rw [aeval_map_algebraMap]; exact (aeval_algHom_apply (Algebra.ofId ℚ_[q] (PadicAlgCl q)).mapMatrix A P).symm
  obtain ⟨s, hs⟩ : ∃ s, s = Φ x.1 := ⟨_, rfl⟩
  have a' : harm L s := hs ▸ B.isHom_intMatrixToReal ι a
  have t : extendedDegree s := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (fs.map (f := ι)).squarefree (by
    rw [show s.mulVecLin = Matrix.toLinAlgEquiv' s from rfl, aeval_algHom_apply, hs, ← hPhiAeval, hAtZero3, map_zero, map_zero])).iSup_eigenspace_eq_top
  obtain ⟨φ, hPhiDef⟩ : ∃ φ : PadicAlgCl q → ℤ, ∀ μ, φ μ = Int.log q (‖μ‖ ^ n.factorial) := ⟨_, fun _ => rfl⟩
  have hqGtOne : 1 < q := (Fact.out : q.Prime).one_lt
  have q0 : (0 : ℝ) < q := by positivity
  have hφ : ∀ μ ∈ consistentBlockSum s, ‖μ‖ ^ n.factorial = (q : ℝ) ^ φ μ := fun μ ⟨v, o, c⟩ => by
    obtain ⟨k, e⟩ := norm2 (n := n) (μ := μ) x.1.charpoly_monic.ne_zero (by simp) (fun z => o (by
      rw [← one_mulVec v, ← map_one Φ, ← x.inv_mul, map_mul, ← mulVec_mulVec, ← hs, c, z, zero_smul, mulVec_zero])) ((smul_eq_zero.1 (by
      rw [← eval_map_algebraMap, ← aeval_mulVec_eigenvector3 c, hs, ← hPhiAeval, aeval_self_charpoly, map_zero, zero_mulVec])).resolve_right o)
    rw [hPhiDef, e, Int.log_zpow hqGtOne]
  have add : ∀ μ ∈ consistentBlockSum s, ∀ ν ∈ consistentBlockSum s, φ (μ * ν) = φ μ + φ ν := fun μ m ν m' => by
    rw [hPhiDef, norm_mul, mul_pow, hφ μ m, hφ ν m', ← zpow_add₀ q0.ne', Int.log_zpow hqGtOne]
  have fn : ∀ ψ : PadicAlgCl q → PadicAlgCl q, ∃ δ : SquareMatrix n _, ∀ μ v, s *ᵥ v = μ • v → δ *ᵥ v = ψ μ • v := fun ψ => ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (aeval_mulVec_eigenvector3 h (Lagrange.interpolate (eval_eq_sum2 (s := s)).toFinset id ψ)).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (eval_eq_sum2.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨δ, hδ⟩ := fn fun μ => φ μ
  obtain ⟨y, rfl⟩ := B.tripleUltrafilter hk (δ := δ) (linearMap_eq_on_eigenvectors t (f := adLinear L _ ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft (PadicAlgCl q) δ - LinearMap.mulRight (PadicAlgCl q) δ) ∘ₗ adLinear L (PadicAlgCl q)) fun μ v o h => matrix_eq_on_eigenvectors t fun ν w o' h' => by
      show ad L _ (δ *ᵥ v) *ᵥ w = (δ * ad L _ v - ad L _ v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a'.monoElt, h, h', ad_smul, smul_mulVec, mulVec_smul, mul_smul]), add μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, ad_smul, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  have fx : ∀ g : Gal(PadicAlgCl q/ℚ_[q]), g ∘ y = y := fun g => by
    refine sub_eq_zero.1 (FiniteGrowthAlgebra.evalSup.eq_zero_of_ad_eq_zero2 (killing_det_ne_zero_of_rat hk) ?_)
    rw [ad_sub, sub_eq_zero]
    refine matrix_eq_on_eigenvectors t fun μ v _ c => ?_
    obtain ⟨v, rfl⟩ : ∃ w, v = g ∘ w := ⟨g.symm ∘ v, by ext; simp⟩
    obtain ⟨μ, rfl⟩ := g.surjective μ
    have m : ∀ (A : SquareMatrix n (PadicAlgCl q)) w, A.map g *ᵥ (g ∘ w) = g ∘ (A *ᵥ w) := fun A w => funext fun i =>
      (g.toRingEquiv.toRingHom.map_mulVec A w i).symm
    have sg : s.map g = s := hs ▸ Matrix.ext fun i j => g.commutes _
    have c' : s *ᵥ v = μ • v := funext fun i => g.injective (((congrFun (m s v) i).symm.trans (congrFun (sg.symm ▸ c) i)).trans (map_mul g _ _).symm)
    rw [hδ _ _ c, show ad L _ (g ∘ y) = (ad L _ y).map g from (B.ad_map_ringHom g.toRingEquiv.toRingHom y).symm, m, hδ _ _ c', hPhiDef, hPhiDef, E.CompletionExtension.norm_galois_apply_eq]
    ext i
    simp
  choose h hh using fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[q]) (y i)).2 fun g => congrFun (fx g) i
  have e2 : ∀ (P : ℚ_[q][X]) μ v, s *ᵥ v = μ • v → Φ (aeval (ad L _ h) P) *ᵥ v = ι (P.eval (φ μ : ℚ_[q])) • v := fun P μ v c => by
    rw [hPhiAeval, show Φ (ad L _ h) = ad L _ y from (B.ad_map_ringHom ι h).trans (congrArg _ (funext hh)), aeval_mulVec_eigenvector3 (hδ μ v c), ← map_intCast ι,
      eval_map, eval₂_at_apply]
  have hPhiMemImage : ∀ μ ∈ consistentBlockSum s, φ μ ∈ (eval_eq_sum2 (s := s)).toFinset.image φ := fun μ m => Finset.mem_image_of_mem φ (eval_eq_sum2.mem_toFinset.2 m)
  generalize (eval_eq_sum2 (s := s)).toFinset.image φ = S at hPhiMemImage
  have u := UnipotentWeightBounds.scaled_power_mem_group (killing_det_ne_zero_of_rat hk) (z := (q : ℚ_[q])) (Nat.cast_ne_zero.2 (by omega)) (s := S) (h := h) (hPhiInjective (matrix_eq_on_eigenvectors t fun μ v o c => by
    rw [e2 _ μ v c, Lagrange.eval_nodal_at_node (hPhiMemImage μ ⟨v, o, c⟩), map_zero, map_zero, zero_smul, zero_mulVec]))
  have hτ : ∀ μ v, s *ᵥ v = μ • v → Φ (UnipotentWeightBounds.toPoint2 L S (fun i => (q : ℚ_[q]) ^ ((((n + 1) ^ n).factorial : ℕ) * i)) h) *ᵥ v =
      ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) • v := fun μ v c => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · rw [UnipotentWeightBounds.toPoint2, e2 _ μ v c, Lagrange.eval_interpolate_at_node _ Int.cast_injective.injOn (hPhiMemImage μ ⟨v, o, c⟩)]
  generalize UnipotentWeightBounds.toPoint2 L S _ h = τ at u hτ
  obtain ⟨τ, rfl⟩ : IsUnit τ := let ⟨_, _, i⟩ := exists_right_inv_unipotent u; .of_mul_eq_one _ i
  refine ⟨τ, u, fun η c => Units.ext (hPhiInjective (matrix_eq_on_eigenvectors t fun μ v _ k => ?_)), ?_⟩
  · rw [Units.val_mul, Units.val_mul, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hτ μ v k, mulVec_smul, hτ μ]
    rw [mulVec_mulVec, hs, ← map_mul, ← Units.val_mul, ← c.eq, Units.val_mul, map_mul, ← mulVec_mulVec, ← hs, k, mulVec_smul]
  choose π hπ using fun ν => fn fun μ => if μ = ν then 1 else 0
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ μ ∈ (eval_eq_sum2 (s := s)).toFinset, ∑ a, ∑ b, ‖π μ a b‖) (Nat.one_lt_cast (α := ℝ).2 hqGtOne)
  have hPowEigenvector : ∀ (A : SquareMatrix n (PadicAlgCl q)) μ v (k : ℕ), A *ᵥ v = μ • v → (A ^ k) *ᵥ v = μ ^ k • v := fun A μ v k c => by
    simpa using aeval_mulVec_eigenvector3 c (X ^ k)
  have hUnitEigenvalueCriterion : ∀ (z : SquareMatrix n ℚ_[q]) (ψ : PadicAlgCl q → PadicAlgCl q), (∀ μ v, v ≠ 0 → s *ᵥ v = μ • v → Φ z *ᵥ v = ψ μ • v ∧ ‖ψ μ‖ = 1) →
      ∀ (k : ℕ) a b, ‖(z ^ k) a b‖ ≤ q ^ j := fun z ψ c k a b => by
    have : Φ (z ^ k) = ∑ μ ∈ (eval_eq_sum2 (s := s)).toFinset, ψ μ ^ k • π μ := matrix_eq_on_eigenvectors t fun μ v o e => by
      rw [map_pow, hPowEigenvector _ _ _ k (c μ v o e).1, sum_mulVec, Finset.sum_eq_single_of_mem μ (eval_eq_sum2.mem_toFinset.2 ⟨v, o, e⟩) fun ν _ d => by
        rw [smul_mulVec, hπ ν μ v e, if_neg d.symm, zero_smul, smul_zero], smul_mulVec, hπ μ μ v e, if_pos rfl, one_smul]
    rw [← norm_algebraMap' (PadicAlgCl q), show algebraMap _ _ ((z ^ k) a b) = _ from congrFun₂ this a b, Matrix.sum_apply]
    refine (norm_sum_le_of_le _ fun μ m => ?_).trans hj.le
    obtain ⟨v, o, e⟩ := eval_eq_sum2.mem_toFinset.1 m
    rw [Matrix.smul_apply, norm_smul, norm_pow, (c μ v o e).2, one_pow, one_mul]
    exact (Finset.single_le_sum (f := fun b => ‖π μ a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖π μ a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))
  have hScaledEigenpair : ∀ μ v, v ≠ 0 → s *ᵥ v = μ • v → Φ (x ^ mul_supported n * τ).1 *ᵥ v = (ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) * μ ^ mul_supported n) • v ∧
      ‖ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) * μ ^ mul_supported n‖ = 1 := fun μ v o c => ⟨by
    rw [Units.val_mul, map_mul, ← mulVec_mulVec, hτ μ v c, mulVec_smul, Units.val_pow_eq_pow_val, map_pow, ← hs, hPowEigenvector _ _ _ _ c, mul_smul], by
    rw [norm_mul, norm_algebraMap', norm_pow, mul_supported, mul_comm _ n.factorial, pow_mul, hφ μ ⟨v, o, c⟩, norm_zpow, Padic.norm_p, _root_.inv_zpow,
      ← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm (φ μ), inv_mul_cancel₀ (zpow_ne_zero _ q0.ne')]⟩
  generalize x ^ mul_supported n * τ = z at hScaledEigenpair
  refine ⟨j, fun k a b => ⟨Units.val_pow_eq_pow_val z k ▸ hUnitEigenvalueCriterion _ _ hScaledEigenpair k a b, ?_⟩⟩
  rw [← inv_pow, Units.val_pow_eq_pow_val]
  refine hUnitEigenvalueCriterion _ (fun μ => (ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) * μ ^ mul_supported n)⁻¹) (fun μ v o c => ?_) k a b
  obtain ⟨hEigen, hEigenvalueNormOne⟩ := hScaledEigenpair μ v o c
  refine ⟨(eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hEigenvalueNormOne.trans_ne one_ne_zero))).2 ?_, by rw [norm_inv, hEigenvalueNormOne, inv_one]⟩
  rw [← mulVec_smul, ← hEigen, mulVec_mulVec, ← map_mul, z.inv_mul, map_one, one_mulVec]

end PureShimuraBounds2.PadicQuantitativeReduction
