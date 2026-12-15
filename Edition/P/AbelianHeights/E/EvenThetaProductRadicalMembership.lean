/- Reading edition
Defines products of theta constants over characteristic lifts reducing to each mod 2 class
and shows, via exponential decay on reduced domains, that these products lie in radicals
of frame and gradient ideals.
-/

module
public import P.AbelianHeights.T.ThetaCharacteristicParityEstimates
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def IsParityLift {M : ℕ} (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) : Prop :=
  ∀ s j, ((σ s).1 j : ℕ) % 2 = s.1 j ∧ ((σ s).2 j : ℕ) % 2 = s.2 j

def selectedThetaProduct (M : ℕ) (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) : thetaJacobianAlgebra g M :=
  ∏ s, ⟨thetaGenerator M (σ s), theta_constant_mem_jacobian_algebra M (σ s)⟩

private theorem isParityLift_iff_reduce {M : ℕ} (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) :
    IsParityLift σ ↔ ∀ s, reduceCharModTwo (σ s) = s := by
  simp [IsParityLift, reduceCharModTwo, Prod.ext_iff, funext_iff, Fin.ext_iff, forall_and]

theorem ThetaChartTransformation.exists_perm_preserving_parity_lift {M : ℕ} (h2 : 2 ∣ M) (Γ : ThetaChartTransformation g M) :
    ∃ e : Equiv.Perm (ThetaCharacteristic g 2), ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M,
      (IsParityLift σ ↔ IsParityLift (Γ.perm ∘ σ ∘ e)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, fun σ => ⟨fun _ s j => ((σ s).1 j).elim0, fun _ s j => ((σ s).1 j).elim0⟩⟩
  have hTwoLe17 : 2 ≤ M := Nat.le_of_dvd hM h2
  set p : ThetaCharacteristic g 2 → ThetaCharacteristic g 2 := fun t => reduceCharModTwo (Γ.perm (liftCharFromTwo hTwoLe17 t)) with hp
  have hcomm : ∀ a, reduceCharModTwo (Γ.perm a) = p (reduceCharModTwo a) := fun a => by
    have h : sameCharacteristicParity a (liftCharFromTwo hTwoLe17 (reduceCharModTwo a)) :=
      (sameParity_iff_reduce_eq _ _).2 (reduceCharModTwo_liftChar hTwoLe17 _).symm
    exact (sameParity_iff_reduce_eq _ _).1 (Γ.preservesRelation _ _ h)
  have hsurj : Function.Surjective p := fun t => ⟨reduceCharModTwo (Γ.perm.symm (liftCharFromTwo hTwoLe17 t)), by
    rw [← hcomm, Equiv.apply_symm_apply, reduceCharModTwo_liftChar]⟩
  have hinj : Function.Injective p := Finite.injective_iff_surjective.2 hsurj
  refine ⟨(Equiv.ofBijective p ⟨hinj, hsurj⟩).symm, fun σ => ?_⟩
  have hpe : ∀ s, p ((Equiv.ofBijective p ⟨hinj, hsurj⟩).symm s) = s :=
    (Equiv.ofBijective p ⟨hinj, hsurj⟩).apply_symm_apply
  simp only [isParityLift_iff_reduce, Function.comp_apply, hcomm]
  constructor
  · intro h s
    rw [h, hpe]
  · intro h s
    obtain ⟨t, rfl⟩ := (Equiv.ofBijective p ⟨hinj, hsurj⟩).symm.surjective s
    exact hinj ((h t).trans (hpe t).symm)
theorem selected_product_exp_decay (g : ℕ) {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {c : ℝ}
    (hc : 0 < c) : ∃ C c' : ℝ, 0 < c' ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
      ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsParityLift σ →
        ‖selectedThetaConstantProduct M τ σ‖ ≤ C * Real.exp (-c' * imaginaryTrace2 τ) := by
  obtain ⟨C₀, hC₀⟩ := thetaConstant_norm_bounded g hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K := max C₀ 1
  set B : ThetaCharacteristic g M → ℝ := fun x => ∑' n : Fin g → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + ((x.1 j : ℕ) : ℝ) / M) ^ 2) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => tsum_nonneg fun n => (Real.exp_pos _).le
  refine ⟨(∑ x, B x) * K ^ Fintype.card (ThetaCharacteristic g 2), Real.pi * c * (1 / M) ^ 2 / 2, by positivity,
    fun τ hτ σ hσ => ?_⟩
  set s₀ : ThetaCharacteristic g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖thetaConstant M τ (σ s₀)‖ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * imaginaryTrace2 τ) * ∑ x, B x := by
    have hθ : thetaConstant M τ (σ s₀) = weightedShiftedThetaSum 0 τ (fun j => (((σ s₀).1 j : ℕ) : ℝ) / M)
        fun j => ((((((σ s₀).2 j : ℕ) : ℝ) / M : ℝ)) : ℂ) := by
      rw [thetaConstant, theta_eq_weightedTheta_zero, weightedThetaSeries2]
      congr 1
      funext j
      simp
    rw [hθ]
    refine (norm_shiftedThetaSum_le_of_gap hc (by positivity) hτ _ _ fun j n =>
      inv_le_abs_add_odd_div hM h2 (hσ s₀ j).1 n).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun x _ => hB0 x) (Finset.mem_univ (σ s₀)))
      (Real.exp_pos _).le
  have h₁ : ∀ s, ‖thetaConstant M τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (thetaConstant M τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have hErasedThetaProdLe : ∏ s ∈ Finset.univ.erase s₀, ‖thetaConstant M τ (σ s)‖ ≤
      K ^ Fintype.card (ThetaCharacteristic g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (ThetaCharacteristic g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [selectedThetaConstantProduct, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * imaginaryTrace2 τ) * (∑ x, B x) *
        K ^ Fintype.card (ThetaCharacteristic g 2) :=
        mul_le_mul h₀ hErasedThetaProdLe (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

def ThetaProductRadicalMembership (g M : ℕ) : Prop :=
  (∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsParityLift σ →
    selectedThetaProduct M σ ∈ (Ideal.span (Set.range fun f : Frame g M =>
      (⟨frameJacobianForm M f, frame_jacobian_form_mem_algebra M f⟩ : thetaJacobianAlgebra g M))).radical ∧
    selectedThetaProduct M σ ∈ (Ideal.span (Set.range fun E : Fin g → ThetaCharacteristic g M =>
      (⟨scaledGradientDet M E, scaled_gradient_mem_jacobian_algebra M E⟩ : thetaJacobianAlgebra g M))).radical) ∧
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∃ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsParityLift σ ∧ selectedThetaConstantProduct M τ σ ≠ 0

private theorem selectedProduct_chart_eval (M : ℕ) (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M)
    (x : siegelChartOpen g) :
    (selectedThetaProduct M σ).1.1 x = x.1 none ^ 4 ^ g * selectedThetaConstantProduct M (symmetricMatrixOfCoordinates x.1) σ := by
  have h : (selectedThetaProduct M σ).1 = ∏ s, thetaGenerator M (σ s) := by
    simp [selectedThetaProduct]
  change holomorphicAlgebra.value2 x (selectedThetaProduct M σ).1 = _
  rw [h, map_prod]
  change ∏ s, (thetaGenerator M (σ s)).1 x = _
  simp only [scaledThetaConstant_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    card_contact_derivation_frame_two, selectedThetaConstantProduct]

private theorem mem_radical_of_growth_bound {M : ℕ} (hB : thetaJacobianIntegralityOfGrowth g M) {ι : Type}
    [Fintype ι] {N : ℕ} (hN : 0 < N) (G : ι → SiegelChartAlgebra g) (hG : ∀ i, G i ∈ thetaJacobianAlgebra g M)
    (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hGf : ∀ i (x : siegelChartOpen g), (G i).1 x = x.1 none ^ (N * 4 ^ g) * f (symmetricMatrixOfCoordinates x.1) i)
    (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ‖selectedThetaConstantProduct M τ σ‖ ^ N ≤ C * ‖f τ‖) :
    selectedThetaProduct M σ ∈ (Ideal.span (Set.range fun i => (⟨G i, hG i⟩ : thetaJacobianAlgebra g M))).radical := by
  have hχ : ∀ x : siegelChartOpen g, ((selectedThetaProduct M σ).1 ^ N).1 x =
      x.1 none ^ (N * 4 ^ g * 1) * selectedThetaConstantProduct M (symmetricMatrixOfCoordinates x.1) σ ^ N := fun x => by
    change holomorphicAlgebra.value2 x ((selectedThetaProduct M σ).1 ^ N) = _
    rw [map_pow]
    change ((selectedThetaProduct M σ).1.1 x) ^ N = _
    rw [selectedProduct_chart_eval, mul_pow, ← pow_mul, mul_one, mul_comm (4 ^ g) N]
  have hbound : ∀ x : siegelChartOpen g, ‖((selectedThetaProduct M σ).1 ^ N).1 x‖ ≤
      C * ‖fun i => (G i).1 x‖ ^ 1 := fun x => by
    have hGEvalEqSmul : (fun i => (G i).1 x) = x.1 none ^ (N * 4 ^ g) • f (symmetricMatrixOfCoordinates x.1) :=
      funext fun i => by rw [hGf, Pi.smul_apply, smul_eq_mul]
    rw [hχ, hGEvalEqSmul, pow_one]
    simp only [norm_smul, norm_mul, norm_pow, mul_one]
    calc ‖x.1 none‖ ^ (N * 4 ^ g) * ‖selectedThetaConstantProduct M (symmetricMatrixOfCoordinates x.1) σ‖ ^ N
        ≤ ‖x.1 none‖ ^ (N * 4 ^ g) * (C * ‖f (symmetricMatrixOfCoordinates x.1)‖) :=
          mul_le_mul_of_nonneg_left (hC _ x.2) (by positivity)
      _ = C * (‖x.1 none‖ ^ (N * 4 ^ g) * ‖f (symmetricMatrixOfCoordinates x.1)‖) := by ring
  obtain ⟨m, Q, hQ, heq⟩ := hB ι (N * 4 ^ g) 1 G ((selectedThetaProduct M σ).1 ^ N)
    (fun i => ⟨hG i, fun τ => f τ i, hGf i⟩) (by positivity)
    ((thetaJacobianAlgebra g M).pow_mem (selectedThetaProduct M σ).2 N)
    ⟨fun τ => selectedThetaConstantProduct M τ σ ^ N, hχ⟩ ⟨C, hbound⟩
  set G' : ι → thetaJacobianAlgebra g M := fun i => ⟨G i, hG i⟩ with hG'
  have hValAeval : ∀ R : MvPolynomial ι ℚ, (thetaJacobianAlgebra g M).val (MvPolynomial.aeval G' R) =
      MvPolynomial.aeval G R := fun R =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ) (f := G') (thetaJacobianAlgebra g M).val) R
  have heq' : (selectedThetaProduct M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval G' (Q (m - j)) * (selectedThetaProduct M σ ^ N) ^ j = 0 := by
    have hc : ∀ R : MvPolynomial ι ℚ, ((MvPolynomial.aeval G' R : thetaJacobianAlgebra g M) : SiegelChartAlgebra g) =
        MvPolynomial.aeval G R := hValAeval
    have key : (((selectedThetaProduct M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
        MvPolynomial.aeval G' (Q (m - j)) * (selectedThetaProduct M σ ^ N) ^ j : thetaJacobianAlgebra g M) : SiegelChartAlgebra g) =
          ((0 : thetaJacobianAlgebra g M) : SiegelChartAlgebra g) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero,
        AddSubmonoidClass.coe_finsetSum, hc]
      exact heq
    exact Subtype.val_injective key
  have hmem : ∀ j ∈ Finset.range m, MvPolynomial.aeval G' (Q (m - j)) * (selectedThetaProduct M σ ^ N) ^ j ∈
      Ideal.span (Set.range G') := fun j hj =>
    Ideal.mul_mem_right _ _ (aeval_homogeneous_mem_span G' (hQ (m - j))
      (by have := Finset.mem_range.1 hj; rw [mul_one]; omega))
  refine ⟨N * m, ?_⟩
  rw [pow_mul, eq_neg_of_add_eq_zero_left heq']
  exact neg_mem (Ideal.sum_mem _ hmem)

private theorem mem_radical_of_reduced_bounds {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (hB : thetaJacobianIntegralityOfGrowth g M)
    {c : ℝ} (hc : 0 < c) (hClosedReduced : hasReducedChartRepresentative g M c) {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 0 < k)
    (F : ι → SiegelChartAlgebra g) (hF : ∀ i, F i ∈ thetaJacobianAlgebra g M) (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hFf : ∀ i (x : siegelChartOpen g), (F i).1 x = x.1 none ^ k * f (symmetricMatrixOfCoordinates x.1) i)
    (hf : ∀ (Γ : ThetaChartTransformation g M) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∀ i', ∃ i,
      ‖f τ i‖ = ‖Γ.factor τ‖ ^ k * ‖f (Γ.act τ) i'‖)
    {C₃ K : ℝ} (hCPos7 : 0 < C₃)
    (affine_height_le_projection_add_const : ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → C₃ * Real.exp (-K * imaginaryTrace2 τ / M ^ 2) ≤ ‖f τ‖)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → 1 / 2 ≤ ‖thetaConstant M τ‖)
    {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M} (hσ : IsParityLift σ) :
    selectedThetaProduct M σ ∈ (Ideal.span (Set.range fun i => (⟨F i, hF i⟩ : thetaJacobianAlgebra g M))).radical := by
  have : Nonempty (ThetaCharacteristic g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  obtain ⟨C₁, c', hc', hχ₁⟩ := selected_product_exp_decay g hM h2 hc
  obtain ⟨D, hD0, hχ⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M,
      IsParityLift σ → ‖selectedThetaConstantProduct M τ σ‖ ≤ D * Real.exp (-c' * imaginaryTrace2 τ) :=
    ⟨max C₁ 0, le_max_right _ _, fun τ hτ σ hσ =>
      (hχ₁ τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  obtain ⟨N, hKLeNFourPow, hDivLeNC⟩ : ∃ N : ℕ, k ≤ N * 4 ^ g ∧ K / M ^ 2 ≤ N * c' := by
    refine ⟨k + ⌈K / M ^ 2 / c'⌉₊, (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
    have h1 := Nat.le_ceil (K / M ^ 2 / c')
    rw [div_le_iff₀ hc'] at h1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hc'.le]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hKLeNFourPow
      omega
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, k + r = N * 4 ^ g := ⟨N * 4 ^ g - k, by omega⟩
  let G : ι × ThetaCharacteristic g M → SiegelChartAlgebra g := fun p => F p.1 * thetaGenerator M p.2 ^ r
  have hG : ∀ p, G p ∈ thetaJacobianAlgebra g M := fun p =>
    (thetaJacobianAlgebra g M).mul_mem (hF p.1) ((thetaJacobianAlgebra g M).pow_mem (theta_constant_mem_jacobian_algebra M p.2) r)
  let thetaFamily : Matrix (Fin g) (Fin g) ℂ → ι × ThetaCharacteristic g M → ℂ := fun τ p =>
    f τ p.1 * thetaConstant M τ p.2 ^ r
  have hGf : ∀ p (x : siegelChartOpen g), (G p).1 x = x.1 none ^ (N * 4 ^ g) * thetaFamily (symmetricMatrixOfCoordinates x.1) p := by
    intro p x
    change holomorphicAlgebra.value2 x (F p.1 * thetaGenerator M p.2 ^ r) = _
    rw [map_mul, map_pow]
    change (F p.1).1 x * ((thetaGenerator M p.2).1 x) ^ r = _
    rw [hFf, scaledThetaConstant_apply, ← hr]
    ring
  have hbound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ‖selectedThetaConstantProduct M τ σ‖ ^ N ≤ D ^ N / C₃ * 2 ^ r * ‖thetaFamily τ‖ := by
    intro τ hτ
    obtain ⟨Γ, hΓ⟩ := hClosedReduced τ hτ
    obtain ⟨e, he⟩ := Γ.exists_perm_preserving_parity_lift h2
    have hμ : 0 < ‖Γ.factor τ‖ := norm_pos_iff.2 (Γ.hNeZero40 τ hτ)
    have hThetaNormTransform : ∀ a, ‖thetaConstant M τ a‖ = ‖Γ.factor τ‖ * ‖thetaConstant M (Γ.act τ) (Γ.perm a)‖ := fun a => by
      rw [Γ.hPerm3 τ hτ a, norm_mul, norm_mul, norm_pow, norm_discriminantTwistRoot, one_pow, one_mul]
    have hPermReindex := theta_product_norm_rescale Γ.perm e.symm hThetaNormTransform σ
    rw [Equiv.symm_symm] at hPermReindex
    have hσ' : IsParityLift fun s => Γ.perm (σ (e s)) := (he σ).1 hσ
    have ht : 0 ≤ imaginaryTrace2 (Γ.act τ) := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
    have h1 : ‖selectedThetaConstantProduct M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N ≤
        D ^ N * Real.exp (-K * imaginaryTrace2 (Γ.act τ) / M ^ 2) := by
      calc _ ≤ (D * Real.exp (-c' * imaginaryTrace2 (Γ.act τ))) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) (hχ _ hΓ _ hσ') N
        _ = D ^ N * Real.exp (-c' * imaginaryTrace2 (Γ.act τ)) ^ N := mul_pow _ _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : -K * imaginaryTrace2 (Γ.act τ) / M ^ 2 = -(K / M ^ 2) * imaginaryTrace2 (Γ.act τ) := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_right hDivLeNC ht]
    have h2' : C₃ * Real.exp (-K * imaginaryTrace2 (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ := affine_height_le_projection_add_const _ hΓ
    have h3 : 1 ≤ (2 * ‖thetaConstant M (Γ.act τ)‖) ^ r := one_le_pow₀ (by linarith [hθ _ hΓ])
    obtain ⟨i', hi'⟩ := exists_coord_norm_ge (f (Γ.act τ))
    obtain ⟨a', ha'⟩ := exists_coord_norm_ge (thetaConstant M (Γ.act τ))
    obtain ⟨i, hi⟩ := hf Γ τ hτ i'
    have hg : ‖thetaFamily τ (i, Γ.perm.symm a')‖ ≤ ‖thetaFamily τ‖ := norm_le_pi_norm _ _
    have hFamilyNormTransform : ‖thetaFamily τ (i, Γ.perm.symm a')‖ = ‖Γ.factor τ‖ ^ (N * 4 ^ g) *
        (‖f (Γ.act τ) i'‖ * ‖thetaConstant M (Γ.act τ) a'‖ ^ r) := by
      change ‖f τ i * thetaConstant M τ (Γ.perm.symm a') ^ r‖ = _
      rw [norm_mul, norm_pow, hi, hThetaNormTransform, Equiv.apply_symm_apply, ← hr]
      ring
    have hE : Real.exp (-K * imaginaryTrace2 (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ / C₃ := by
      rw [le_div_iff₀ hCPos7]
      linarith
    rw [hPermReindex, mul_pow, ← pow_mul]
    calc ‖Γ.factor τ‖ ^ (4 ^ g * N) * ‖selectedThetaConstantProduct M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N
        ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * Real.exp (-K * imaginaryTrace2 (Γ.act τ) / M ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (pow_nonneg hD0 _)) (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) *
            (2 * ‖thetaConstant M (Γ.act τ)‖) ^ r :=
          le_mul_of_one_le_right (mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg hD0 _) (div_nonneg (norm_nonneg _) hCPos7.le))) h3
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ) i'‖ / C₃)) *
            (2 * ‖thetaConstant M (Γ.act τ) a'‖) ^ r := by
          gcongr
      _ = D ^ N / C₃ * 2 ^ r * (‖Γ.factor τ‖ ^ (N * 4 ^ g) *
            (‖f (Γ.act τ) i'‖ * ‖thetaConstant M (Γ.act τ) a'‖ ^ r)) := by
          rw [mul_comm (4 ^ g) N]
          ring
      _ ≤ D ^ N / C₃ * 2 ^ r * ‖thetaFamily τ‖ := by
          rw [← hFamilyNormTransform]
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg (div_nonneg (pow_nonneg hD0 _) hCPos7.le) (by positivity))
  refine Ideal.radical_mono ?_ (mem_radical_of_growth_bound hB hN G hG thetaFamily hGf σ hbound)
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  have hp : (⟨G p, hG p⟩ : thetaJacobianAlgebra g M) =
      ⟨F p.1, hF p.1⟩ * ⟨thetaGenerator M p.2, theta_constant_mem_jacobian_algebra M p.2⟩ ^ r :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow])
  exact Set.mem_of_eq_of_mem hp (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p.1, rfl⟩))

theorem radical_membership_of_admissible_level {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M)
    (hF : ∀ g' ≤ g, thetaJacobianProperties g' M) : ThetaProductRadicalMembership g M := by
  have hc := hL.pos3
  have hM := hL.scaled_adjoint_product_nonneg
  have h4 := hL.four_dvd
  have hA := hL.theta_estimates
  have hLevelProp : hasReducedChartRepresentative g M c := hL.reduction_of_genus_le le_rfl
  obtain ⟨K₁, -, hW⟩ := theta_lower_bound_exp g hc
  obtain ⟨K₂, -, hD⟩ := theta_frame_lower_bound g hc
  obtain ⟨K₃, -, hP⟩ := theta_constant_lower_bound g hc
  have hHalfCondition : WeightedThetaTailBound g c (1 / 2) M :=
    (hA g le_rfl).1.mono (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two_le_theta_error_denominator g))
  have h2 : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have hTwoLe17 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hB := (hF g le_rfl).2.2.2.1
  have : Nonempty (ThetaCharacteristic g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → 1 / 2 ≤ ‖thetaConstant M τ‖ := fun τ hτ => by
    obtain ⟨l, hEllCondition, hl⟩ := exists_bounded_theta_combination (g := g) hM 0
    have h := hHalfCondition τ hτ 0 (fun j => by simp) 0 (by simp)
    rw [hl 0 τ hτ.1 0] at h
    have ht : thetaExpTerm τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by simp [thetaExpTerm]
    have hw : multisetMonomial (0 : Multiset (Fin g)) (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
      simp [multisetMonomial]
    rw [ht, hw, norm_one] at h
    simp only [mul_one] at h
    have hZeroEqTheta : ∀ a, weightedThetaSeries2 0 M τ 0 a = thetaConstant M τ a := fun a => by
      rw [thetaConstant, theta_eq_weightedTheta_zero]
    simp only [hZeroEqTheta] at h
    have hS : ‖∑ a, l a * thetaConstant M τ a‖ ≤ ‖thetaConstant M τ‖ :=
      calc ‖∑ a, l a * thetaConstant M τ a‖ ≤ ∑ a, ‖l a * thetaConstant M τ a‖ := norm_sum_le _ _
        _ ≤ ∑ a, ‖l a‖ * ‖thetaConstant M τ‖ := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
        _ = (∑ a, ‖l a‖) * ‖thetaConstant M τ‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ‖thetaConstant M τ‖ := mul_le_mul_of_nonneg_right hEllCondition (norm_nonneg _)
        _ = ‖thetaConstant M τ‖ := one_mul _
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsq : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * thetaConstant M τ a)
    rw [norm_sub_rev, norm_one] at h1
    linarith
  obtain ⟨C₃, hCPos7, hWeightEstimate⟩ := hW M hM hA
  obtain ⟨C₄, hDerivConstantPos, hDerivEstimate⟩ := hD M hM hA
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · exact mem_radical_of_reduced_bounds hM h2 hB hc (hLevelProp) (k := thetaFrameExponent g)
      (by unfold thetaFrameExponent; positivity) (frameJacobianForm M) (frame_jacobian_form_mem_algebra M) (thetaFrameDeterminant M)
      (frameJacobianForm_apply M) (fun Γ τ hτ f' => ⟨Γ.perm.symm ∘ f', by
        rw [Γ.theta_frame_transformation hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_discriminantTwistRoot, one_pow, one_mul,
          show Γ.perm ∘ (Γ.perm.symm ∘ f') = f' from funext fun x => Γ.perm.apply_symm_apply (f' x)]⟩)
      hCPos7 hWeightEstimate hθ hσ
  · exact mem_radical_of_reduced_bounds hM h2 hB hc (hLevelProp) (k := g + 2) (by omega) (scaledGradientDet M)
      (scaled_gradient_mem_jacobian_algebra M) (gradientThetaDet M) (scaledGradientDet_apply M) (fun Γ τ hτ E => ⟨Γ.perm.symm ∘ E, by
        rw [Γ.gradientDet_eq_det_mul τ hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_discriminantTwistRoot, one_pow,
          one_mul, show Γ.perm ∘ (Γ.perm.symm ∘ E) = E from funext fun x => Γ.perm.apply_symm_apply (E x)]⟩)
      hDerivConstantPos hDerivEstimate hθ hσ
  · obtain ⟨Γ, hΓ⟩ := hLevelProp τ hτ
    obtain ⟨e, he⟩ := Γ.exists_perm_preserving_parity_lift h2
    obtain ⟨C₅, hProductConstantPos, hProductWitness⟩ := hP M hM hL.half_level_theta_estimates h2
    choose σ' hSizeEstimate3 hNormBound15 using fun t : ThetaCharacteristic g 2 => hProductWitness (Γ.act τ) hΓ (liftCharFromTwo hTwoLe17 t)
    have hσ' : IsParityLift σ' := (isParityLift_iff_reduce σ').2 fun t =>
      ((sameParity_iff_reduce_eq _ _).1 (hSizeEstimate3 t)).trans (reduceCharModTwo_liftChar hTwoLe17 t)
    refine ⟨fun s => Γ.perm.symm (σ' (e.symm s)), (he _).2 ?_, ?_⟩
    · have hcomp : (Γ.perm ∘ (fun s => Γ.perm.symm (σ' (e.symm s))) ∘ e) = σ' := funext fun s => by simp
      rw [hcomp]
      exact hσ'
    · rw [selectedThetaConstantProduct, Finset.prod_ne_zero_iff]
      intro s _
      rw [Γ.hPerm3 τ hτ, Equiv.apply_symm_apply]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ fun h0 => ?_) (Γ.hNeZero40 τ hτ)) fun h0 => ?_
      · have h1 := norm_discriminantTwistRoot M
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · have h1 := hNormBound15 (e.symm s)
        rw [h0, norm_zero] at h1
        exact absurd h1 (not_le.2 (mul_pos hProductConstantPos (Real.exp_pos _)))

theorem radical_membership_eventually (hr : UniformThetaChartReduction) (hf : eventualThetaJacobianProperties) (g : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ThetaProductRadicalMembership g M := by
  obtain ⟨c, M₀, hL⟩ := exists_eventually_admissible_level hr g
  choose M₁ hM₁ using hf
  refine ⟨M₀ + ∑ g' ∈ Finset.range (g + 1), M₁ g', fun M hM hMExtra h4 => ?_⟩
  refine radical_membership_of_admissible_level (hL M (by omega) hM h4) fun g' hg' => ?_
  have hle : M₁ g' ≤ ∑ g' ∈ Finset.range (g + 1), M₁ g' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))
  exact hM₁ g' M hM (by omega) h4

end ArithmeticCore.AbelianHeights2
