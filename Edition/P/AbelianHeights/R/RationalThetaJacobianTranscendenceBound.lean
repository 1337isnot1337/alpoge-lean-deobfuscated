/- Reading edition
Combines homogeneous dimension growth with monomial independence over a finite cyclotomic
extension to bound the rational transcendence degree of the theta Jacobian algebra.
-/

module
public import P.AbelianHeights.H.HomogeneousThetaSpaceDimension
public import P.AbelianHeights.C.CyclotomicAdjoinScalarDescent
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private def filteredThetaSpace (g M N : ℕ) : Submodule ℂ (SiegelChartAlgebra g) :=
  Submodule.span ℂ {F | F ∈ thetaJacobianAlgebra g M ∧ ∃ e < N, isHomogeneousInScale e F}

private theorem filteredThetaSpace_mono {M A B : ℕ} (h : A ≤ B) : filteredThetaSpace g M A ≤ filteredThetaSpace g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem mem_filteredThetaSpace_of_homogeneous {M N e : ℕ} {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M)
    (hd : isHomogeneousInScale e F) (he : e < N) : F ∈ filteredThetaSpace g M N :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem filteredThetaSpace_zero (g M : ℕ) : filteredThetaSpace g M 0 = ⊥ := by
  rw [filteredThetaSpace, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem filteredThetaSpace_succ (g M N : ℕ) : filteredThetaSpace g M (N + 1) = filteredThetaSpace g M N ⊔ boundedDegreeSpan2 g M N := by
  rw [filteredThetaSpace, filteredThetaSpace, boundedDegreeSpan2, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one N), hd⟩
    · exact ⟨hF, N, Nat.lt_add_one N, hd⟩

private theorem filteredThetaSpace_finrank_bound {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (boundedDegreeSpan2 g M d) ∧
      Module.finrank ℂ (boundedDegreeSpan2 g M d) ≤ C * (d + 1) ^ n) (N : ℕ) :
    FiniteDimensional ℂ (filteredThetaSpace g M N) ∧ Module.finrank ℂ (filteredThetaSpace g M N) ≤ N * (C * N ^ n) := by
  induction N with
  | zero =>
    rw [filteredThetaSpace_zero]
    exact ⟨inferInstance, by simp⟩
  | succ N ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨hBound, hle'⟩ := hC N
    rw [filteredThetaSpace_succ]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : N ^ n ≤ (N + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ N) n
    calc Module.finrank ℂ (filteredThetaSpace g M N) + Module.finrank ℂ (boundedDegreeSpan2 g M N)
        ≤ N * (C * N ^ n) + C * (N + 1) ^ n := add_le_add hle hle'
      _ ≤ N * (C * (N + 1) ^ n) + C * (N + 1) ^ n := by gcongr
      _ = (N + 1) * (C * (N + 1) ^ n) := by ring

private theorem mul_mem_filteredThetaSpace {M A B : ℕ} {F G : SiegelChartAlgebra g} (hF : F ∈ filteredThetaSpace g M A)
    (hG : G ∈ filteredThetaSpace g M B) : F * G ∈ filteredThetaSpace g M (A + B) := by
  have h : filteredThetaSpace g M A * filteredThetaSpace g M B ≤ filteredThetaSpace g M (A + B) := by
    rw [filteredThetaSpace, filteredThetaSpace, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', hGSpec, hd'⟩, rfl⟩
    exact mem_filteredThetaSpace_of_homogeneous (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem one_mem_filteredThetaSpace (g M : ℕ) : (1 : SiegelChartAlgebra g) ∈ filteredThetaSpace g M 1 :=
  mem_filteredThetaSpace_of_homogeneous (one_mem _) (by simpa using is_homogeneous_in_scale_const (g := g) 1) Nat.zero_lt_one

private theorem prod_mem_filteredThetaSpace {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → SiegelChartAlgebra g) (A : ι → ℕ)
    (h : ∀ i ∈ s, F i ∈ filteredThetaSpace g M (A i)) : ∏ i ∈ s, F i ∈ filteredThetaSpace g M (∑ i ∈ s, A i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_filteredThetaSpace g M
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_assoc]
    exact mul_mem_filteredThetaSpace (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem pow_mem_filteredThetaSpace {M D : ℕ} {F : SiegelChartAlgebra g} (hF : F ∈ filteredThetaSpace g M D) (a : ℕ) :
    F ^ a ∈ filteredThetaSpace g M (D * a + 1) := by
  induction a with
  | zero => simpa using one_mem_filteredThetaSpace g M
  | succ a ih =>
    rw [pow_succ]
    have h := mul_mem_filteredThetaSpace ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem exists_filtered_degree_of_jacobian {M : ℕ} {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M) :
    ∃ D, F ∈ filteredThetaSpace g M D := by
  obtain ⟨D, G, hG, rfl⟩ := theta_jacobian_homogeneous_decomp g M F hF
  exact ⟨D, Submodule.sum_mem _ fun d hd => mem_filteredThetaSpace_of_homogeneous (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩

private theorem finiteDimensional_twist_root_adjoin {M : ℕ} (hM : 0 < M) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {thetaRootOfUnity M}) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ : IsPrimitiveRoot (thetaRootOfUnity M) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
    rw [thetaRootOfUnity]
    convert h using 3
    push_cast
    ring
  exact IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral (by positivity)).tower_top)

private theorem linear_independent_bounded_monomials {M : ℕ} (hM : 0 < M) {m : ℕ} (k : ℕ) {x : Fin m → SiegelChartAlgebra g}
    (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent (IntermediateField.adjoin ℚ {thetaRootOfUnity M})
      (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  set K := IntermediateField.adjoin ℚ {thetaRootOfUnity M}
  have := finiteDimensional_twist_root_adjoin hM
  let φ : K →+* SiegelChartAlgebra g := (algebraMap ℂ (SiegelChartAlgebra g)).comp K.val.toRingHom
  let ψ : MvPolynomial (Fin m) K →+* SiegelChartAlgebra g := MvPolynomial.eval₂Hom φ x
  have hψ : Function.Injective ψ := by
    let _ := MvPolynomial.algebraMvPolynomial (σ := Fin m) (R := ℚ) (S := K)
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin m) ℚ) (MvPolynomial (Fin m) K)) =
        (MvPolynomial.aeval x : MvPolynomial (Fin m) ℚ →ₐ[ℚ] SiegelChartAlgebra g).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
      · simp [ψ, φ, IsScalarTower.algebraMap_apply ℚ ℂ (SiegelChartAlgebra g)]
      · simp [ψ]
    have hint : ∀ p : MvPolynomial (Fin m) K, IsIntegral (MvPolynomial (Fin m) ℚ) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map
          (IsScalarTower.toAlgHom ℚ K (MvPolynomial (Fin m) K))
        exact h.tower_top
      | add p q hp hq => exact hp.add hq
      | mul_X p i hp =>
        have hX : IsIntegral (MvPolynomial (Fin m) ℚ) (MvPolynomial.X i : MvPolynomial (Fin m) K) := by
          simpa using isIntegral_algebraMap (R := MvPolynomial (Fin m) ℚ)
            (A := MvPolynomial (Fin m) K) (x := MvPolynomial.X i)
        exact hp.mul hX
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply Ideal.under_ne_bot_of_integral_mem (I := RingHom.ker ψ) hp0 (RingHom.mem_ker.2 hp) (hint p)
    rw [Ideal.under, RingHom.comap_ker, hcomp]
    exact algebraicIndependent_iff_ker_eq_bot.1 hx
  rw [linearIndependent_iff']
  intro s c hc f hf
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  let p : MvPolynomial (Fin m) K := ∑ f ∈ s, MvPolynomial.monomial (e f) (c f)
  have hp : ψ p = 0 := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    change _ = (c f : ℂ) • ∏ i, x i ^ (f i : ℕ)
    rw [Algebra.smul_def]
    simp [e, φ]
  have hp0 : p = 0 := hψ (hp.trans ψ.map_zero.symm)
  have h := congrArg (fun q : MvPolynomial (Fin m) K => q.coeff (e f)) hp0
  simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff, hf] using h

private theorem not_algebraic_independent_of_finrank_growth {M C n : ℕ} (hM : 0 < M)
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (boundedDegreeSpan2 g M d) ∧
      Module.finrank ℂ (boundedDegreeSpan2 g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → SiegelChartAlgebra g) (hxR : ∀ i, x i ∈ thetaJacobianAlgebra g M) :
    ¬ AlgebraicIndependent ℚ x := by
  intro hx
  choose D hD using fun i => exists_filtered_degree_of_jacobian (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → SiegelChartAlgebra g := fun f => ∏ i, x i ^ (f i : ℕ)
  have hVMem : ∀ f, v f ∈ thetaJacobianAlgebra g M := fun f => prod_mem fun i _ => pow_mem (hxR i) _
  have hMem : ∀ f, v f ∈ filteredThetaSpace g M N := by
    intro f
    have hxMem : ∀ i, x i ∈ filteredThetaSpace g M D' := fun i =>
      filteredThetaSpace_mono (hD'.symm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)) (hD i)
    have h1 := prod_mem_filteredThetaSpace Finset.univ (fun i => x i ^ (f i : ℕ)) (fun i => D' * (f i : ℕ) + 1)
      (fun i _ => pow_mem_filteredThetaSpace (hxMem i) _)
    refine filteredThetaSpace_mono ?_ h1
    have hf : ∀ i, D' * (f i : ℕ) + 1 ≤ D' * k + 1 := fun i => by
      have := (f i).is_lt
      gcongr
      omega
    calc ∑ i, (D' * (f i : ℕ) + 1) + 1 ≤ ∑ _i : Fin (n + 2), (D' * k + 1) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hf i) 1
      _ = N := by simp [hN]
  have hK := linear_independent_bounded_monomials hM k hx
  have hBound2 := level_structure_scalar_descent (g := g) hM _ v hVMem hK
  obtain ⟨hfin, hle⟩ := filteredThetaSpace_finrank_bound hC N
  have hw : LinearIndependent ℂ (fun f => (⟨v f, hMem f⟩ : filteredThetaSpace g M N)) :=
    LinearIndependent.of_comp (filteredThetaSpace g M N).subtype hBound2
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have hNLe : N ≤ A * (k + 1) := by
    rw [hN, hA]
    have : D' * k + 1 ≤ (D' + 1) * (k + 1) := by nlinarith
    nlinarith
  have h2 : N * (C * N ^ n) ≤ A * (k + 1) * (C * (A * (k + 1)) ^ n) := by gcongr
  have h3 : A * (k + 1) * (C * (A * (k + 1)) ^ n) = k * (k + 1) ^ (n + 1) := by
    calc A * (k + 1) * (C * (A * (k + 1)) ^ n) = C * A ^ (n + 1) * (k + 1) ^ (n + 1) := by
          rw [mul_pow]
          ring
      _ = k * (k + 1) ^ (n + 1) := by rw [← hk]
  have hP : 0 < (k + 1) ^ (n + 1) := by positivity
  have h4 : k * (k + 1) ^ (n + 1) < (k + 1) ^ (n + 2) := by
    rw [pow_succ (k + 1) (n + 1)]
    nlinarith
  omega

theorem theta_jacobian_trdeg_le_of_admissible {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    thetaJacobianTrdegBound g M := by
  obtain ⟨C, hC⟩ := finrank_homogeneous_le_poly hL
  unfold thetaJacobianTrdegBound Algebra.trdeg
  rw [Fintype.card_option]
  refine ciSup_le' fun s => ?_
  by_contra hs
  push Not at hs
  have hle : ((Fintype.card (SymmetricIndex g) + 2 : ℕ) : Cardinal) ≤ Cardinal.mk s.1 := by
    have := Order.succ_le_of_lt hs
    rw [Cardinal.succ_natCast] at this
    exact_mod_cast this
  rw [← Cardinal.mk_fin, Cardinal.le_def] at hle
  obtain ⟨e⟩ := hle
  have hx : AlgebraicIndependent ℚ (fun i => ((e i : thetaJacobianAlgebra g M) : SiegelChartAlgebra g)) :=
    (s.2.comp e e.injective).map' (f := (thetaJacobianAlgebra g M).val) Subtype.val_injective
  exact not_algebraic_independent_of_finrank_growth hL.scaled_adjoint_product_nonneg hC _ (fun i => (e i : thetaJacobianAlgebra g M).2) hx

theorem eventually_theta_jacobian_trdeg_le (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    thetaJacobianTrdegBound g M := by
  obtain ⟨c, M₀, hEventual⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMDvd h4 => theta_jacobian_trdeg_le_of_admissible (hEventual M hM hMDvd h4)⟩

end ArithmeticCore.AbelianHeights2
