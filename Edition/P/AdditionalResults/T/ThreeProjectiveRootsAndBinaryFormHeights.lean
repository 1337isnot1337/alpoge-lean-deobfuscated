/- Reading edition
Constructs a bounded extension containing three distinct projective roots and applies a
height–radical inequality to bound the coordinate ratio in a binary form equation.
-/

module
public import P.Consequences.U.UniformAbcDiophantineConsequences
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.Consequences.L.LogarithmicRadicalValuationBounds
public import P.Consequences.H.HeightInvarianceAndRootBound
public import P.Consequences.P.PrimeSupportUnderFieldExtension
public import P.Consequences.B.BoundedDegreeRootExtension
public import P.Consequences.L.LinearFractionalHeightRecovery
public import P.Consequences.H.HomogenizedPolynomialValuationUnits
public import P.Consequences.D.DiscriminantBoundViaGenerator

@[expose] public section

namespace ReciprocalBoundConsequences

open NumberField IsDedekindDomain Module Polynomial StatementData ArithmeticResults IntermediateField

private noncomputable def rootExtensionDiscriminantFactor (d n : ℕ) : ℝ :=
  2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)

private theorem root_extension_factor_nonneg (d n : ℕ) : 0 ≤ rootExtensionDiscriminantFactor d n := by
  unfold rootExtensionDiscriminantFactor
  positivity

private theorem log_abs_discr_nonneg8 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem height_root_le_of_embedding {F K Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field Ω] [Algebra F Ω] (φ : F →+* K) (ι : K →+* Ω) (hι : ι.comp φ = algebraMap F Ω)
    {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hDegLe113 : f.natDegree ≤ n) {x : K} (hx : aeval (ι x) f = 0) :
    ht x ≤ (n + 2) * (1 + coefficientHeightSum f) := by
  let : Algebra F K := φ.toAlgebra
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hxf : aeval x f = 0 := by
    apply ι.injective
    rw [map_zero, aeval_def, hom_eval₂, RingHom.algebraMap_toAlgebra, hι, ← aeval_def, hx]
  have hxg : aeval x (f * C f.leadingCoeff⁻¹) = 0 := by
    rw [map_mul, hxf, zero_mul]
  have h1 := height_root_le_poly_height_add_log_two (monic_mul_leadingCoeff_inv hf) hxg
  have hCoeffHtNonneg : ∀ i, 0 ≤ ht (f.coeff i) := fun i => ht_nonneg _
  have hS0 : 0 ≤ coefficientHeightSum f := Finset.sum_nonneg fun i _ => hCoeffHtNonneg i
  have hlead : ht f.leadingCoeff ≤ coefficientHeightSum f :=
    Finset.single_le_sum (fun i _ => hCoeffHtNonneg i) (Finset.self_mem_range_succ _)
  have h2 : coefficientHeightSum (f * C f.leadingCoeff⁻¹) ≤
      coefficientHeightSum f + (f.natDegree + 1) * ht f.leadingCoeff := by
    unfold coefficientHeightSum
    rw [natDegree_mul_C (inv_ne_zero hlc)]
    calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f * C f.leadingCoeff⁻¹).coeff i)
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (ht (f.coeff i) + ht f.leadingCoeff) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [coeff_mul_C]
          calc ht (f.coeff i * f.leadingCoeff⁻¹) ≤ ht (f.coeff i) + ht f.leadingCoeff⁻¹ :=
                ht_mul_le _ _
            _ = ht (f.coeff i) + ht f.leadingCoeff := by rw [ht_inv]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hDegSucc : (f.natDegree : ℝ) + 1 ≤ n + 1 := by
    have : (f.natDegree : ℝ) ≤ n := by exact_mod_cast hDegLe113
    linarith
  have hLeadHtNonneg : 0 ≤ ht f.leadingCoeff := ht_nonneg _
  have h3 : (f.natDegree + 1 : ℝ) * ht f.leadingCoeff ≤ (n + 1) * coefficientHeightSum f :=
    mul_le_mul hDegSucc hlead hLeadHtNonneg (by positivity)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hnNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private theorem number_field_adjoin_of_integral {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {α : Ω} (hα : IsIntegral K α) : NumberField K⟮α⟯ := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have : CharZero K⟮α⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮α⟯).injective
  have : FiniteDimensional ℚ K⟮α⟯ := Module.Finite.trans K K⟮α⟯
  exact ⟨⟩

private theorem adjoin_simple_gen_eq_top {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (α : Ω) :
    adjoin K ({AdjoinSimple.gen K α} : Set K⟮α⟯) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen]

private theorem root_extension_degree_and_discr_le (hD : SimpleExtensionDiscriminantBound) {K Ω : Type} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] {d n : ℕ} {S : ℝ} (hS : 0 ≤ S) {g : K[X]} (hg : g ≠ 0) (hgn : g.natDegree ≤ n)
    {α : Ω} (hα : aeval α g = 0) [NumberField K⟮α⟯] (hDegLe112 : finrank ℚ K ≤ d * n ^ 2)
    (hHeightBound68 : ht (AdjoinSimple.gen K α) ≤ (n + 2) * (1 + S)) :
    finrank K K⟮α⟯ ≤ n ∧
      Real.log |(discr K⟮α⟯ : ℝ)| ≤ n * Real.log |(discr K : ℝ)| + rootExtensionDiscriminantFactor d n * (1 + S) := by
  have hint : IsIntegral K α := (show IsAlgebraic K α from ⟨g, hg, hα⟩).isIntegral
  have hm : finrank K K⟮α⟯ ≤ n := by
    rw [adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd K α hα) hg).trans hgn
  refine ⟨hm, ?_⟩
  have h := hD K K⟮α⟯ (AdjoinSimple.gen K α) (adjoin_simple_gen_eq_top α)
  have hD0 := log_abs_discr_nonneg8 K
  have hGenHtNonneg : 0 ≤ ht (AdjoinSimple.gen K α) := ht_nonneg _
  have hFinrankLe : (finrank K K⟮α⟯ : ℝ) ≤ n := by exact_mod_cast hm
  have hdR : (finrank ℚ K : ℝ) ≤ d * n ^ 2 := by exact_mod_cast hDegLe112
  have hnNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  have hdNonneg : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 : (1 : ℝ) ≤ 1 + S := by linarith
  have key : (d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1 ≤
      ((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S) := by
    have e : (d * (n : ℝ) ^ 2 * n + 1) * ((n + 2) * (1 + S)) =
        (d * n ^ 3 + 1) * ((n : ℝ) + 2) * (1 + S) := by ring
    rw [e]
    nlinarith
  calc Real.log |(discr K⟮α⟯ : ℝ)|
      ≤ finrank K K⟮α⟯ * Real.log |(discr K : ℝ)| +
          2 * finrank ℚ K * (finrank K K⟮α⟯ : ℝ) ^ 2 *
            ((finrank ℚ K * finrank K K⟮α⟯ + 1) * ht (AdjoinSimple.gen K α) + 1) := h
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * ((d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1) := by
        gcongr
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * (((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S)) := by
        gcongr
    _ = n * Real.log |(discr K : ℝ)| + rootExtensionDiscriminantFactor d n * (1 + S) := by
        unfold rootExtensionDiscriminantFactor
        ring

private theorem exists_three_roots_of_discr_bound (hD : SimpleExtensionDiscriminantBound) (d n : ℕ) : ∃ C : ℝ,
    C = (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * rootExtensionDiscriminantFactor d n + (n + 2) ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ projectiveRootCount (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤ C * (1 + coefficientHeightSum f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ C * (1 + coefficientHeightSum f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  classical
  refine ⟨(n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * rootExtensionDiscriminantFactor d n + (n + 2), rfl,
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (root_extension_factor_nonneg d n)))
      (by positivity), ?_⟩
  intro F _ _ hd f hDegLe113 hfCoeff _
  have hf : f ≠ 0 := by
    rintro rfl
    unfold projectiveRootCount at hfCoeff
    rw [rootSet_zero, Set.ncard_empty, natDegree_zero] at hfCoeff
    split_ifs at hfCoeff <;> omega
  have hS : 0 ≤ coefficientHeightSum f := Finset.sum_nonneg fun i _ => ht_nonneg _
  obtain ⟨a, ha, P, Q, hPQ, hdist⟩ : ∃ a : Fin 3 → AlgebraicClosure F, (∀ i, aeval (a i) f = 0) ∧
      ∃ P Q : Fin 3 → AlgebraicClosure F,
        (∀ i, (Q i = 1 ∧ P i = a i) ∨ (P i = 1 ∧ Q i = 0 ∧ f.natDegree < n)) ∧
        ∀ i j, i ≠ j → P i * Q j - P j * Q i ≠ 0 := by
    have hfin : (f.rootSet (AlgebraicClosure F)).Finite := rootSet_finite f _
    have hmem : ∀ x ∈ f.rootSet (AlgebraicClosure F), aeval x f = 0 :=
      fun x hx => (mem_rootSet.1 hx).2
    unfold projectiveRootCount at hfCoeff
    by_cases h3 : 2 < (f.rootSet (AlgebraicClosure F)).ncard
    · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).1 h3
      refine ⟨![x, y, z], ?_, ![x, y, z], fun _ => 1, fun i => Or.inl ⟨rfl, rfl⟩, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy, hmem z hz]
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [sub_eq_zero, hxy.symm, hxz.symm, hyz.symm]
    · have hlt : f.natDegree < n := by
        by_contra h
        simp only [h, ↓reduceIte, add_zero] at hfCoeff
        omega
      have h2 : 1 < (f.rootSet (AlgebraicClosure F)).ncard := by
        simp only [hlt, ↓reduceIte] at hfCoeff
        omega
      obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).1 h2
      refine ⟨![x, y, x], ?_, ![x, y, 1], ![1, 1, 0], ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy]
      · intro i
        fin_cases i <;> simp [hlt]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [sub_eq_zero, hxy.symm]
  have hn : 1 ≤ n := (natDegree_pos_of_aeval_root hf (ha 0)
    (fun x hx => (algebraMap F (AlgebraicClosure F)).injective (by rw [hx, map_zero]))).trans_le hDegLe113
  have hint : ∀ i, IsIntegral F (a i) :=
    fun i => (show IsAlgebraic F (a i) from ⟨f, hf, ha i⟩).isIntegral
  have hdn : ∀ k : ℕ, k ≤ 2 → d * n ^ k ≤ d * n ^ 2 := fun k hk =>
    Nat.mul_le_mul_left d (Nat.pow_le_pow_right hn hk)
  set K₁ : IntermediateField F (AlgebraicClosure F) := F⟮a 0⟯
  have : NumberField K₁ := number_field_adjoin_of_integral (hint 0)
  set g₁ : K₁[X] := f.map (algebraMap F K₁) with hg₁
  have hG1Ne : g₁ ≠ 0 := Polynomial.map_ne_zero hf
  have hG1Deg : g₁.natDegree ≤ n := by rw [hg₁, natDegree_map]; exact hDegLe113
  have hG1Root : ∀ i, aeval (a i) g₁ = 0 := fun i => by rw [hg₁, aeval_map_algebraMap]; exact ha i
  set K₂ : IntermediateField K₁ (AlgebraicClosure F) := adjoin K₁ {a 1}
  have : NumberField K₂ := number_field_adjoin_of_integral (IsIntegral.tower_top (A := K₁) (hint 1))
  set g₂ : K₂[X] := g₁.map (algebraMap K₁ K₂) with hg₂
  have hG2Ne : g₂ ≠ 0 := Polynomial.map_ne_zero hG1Ne
  have hG2Deg : g₂.natDegree ≤ n := by rw [hg₂, natDegree_map]; exact hG1Deg
  have hG2Root : ∀ i, aeval (a i) g₂ = 0 := fun i => by rw [hg₂, aeval_map_algebraMap]; exact hG1Root i
  set K₃ : IntermediateField K₂ (AlgebraicClosure F) := adjoin K₂ {a 2}
  have : NumberField K₃ :=
    number_field_adjoin_of_integral (IsIntegral.tower_top (A := K₂) (IsIntegral.tower_top (A := K₁) (hint 2)))
  let φ₁ : F →+* K₁ := algebraMap F K₁
  let φ₂ : F →+* K₂ := (algebraMap K₁ K₂).comp φ₁
  let φ₃ : F →+* K₃ := (algebraMap K₂ K₃).comp φ₂
  have hφ₁ : (algebraMap K₁ (AlgebraicClosure F)).comp φ₁ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hφ₂ : (algebraMap K₂ (AlgebraicClosure F)).comp φ₂ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hCompEq15 : (algebraMap K₃ (AlgebraicClosure F)).comp φ₃ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hHeightBound68 : ∀ {K : Type} [Field K] [NumberField K] (φ : F →+* K) (ι : K →+* AlgebraicClosure F),
      ι.comp φ = algebraMap F (AlgebraicClosure F) → ∀ x : K, (∃ i, ι x = a i) →
        ht x ≤ (n + 2) * (1 + coefficientHeightSum f) := by
    rintro K _ _ φ ι hι x ⟨i, hx⟩
    exact height_root_le_of_embedding φ ι hι hf hDegLe113 (by rw [hx]; exact ha i)
  obtain ⟨hm₁, hDiscrOne⟩ := root_extension_degree_and_discr_le (d := d) hD hS hf hDegLe113 (ha 0) (by rw [hd]; simpa using hdn 0 (by norm_num))
    (hHeightBound68 φ₁ _ hφ₁ _ ⟨0, AdjoinSimple.algebraMap_gen F (a 0)⟩)
  have hd₁ : finrank ℚ K₁ ≤ d * n := by
    rw [← Module.finrank_mul_finrank ℚ F K₁, hd]
    exact Nat.mul_le_mul_left d hm₁
  obtain ⟨hm₂, hDiscrTwo⟩ := root_extension_degree_and_discr_le (d := d) hD hS hG1Ne hG1Deg (hG1Root 1)
    (hd₁.trans (by simpa using hdn 1 (by norm_num)))
    (hHeightBound68 φ₂ _ hφ₂ _ ⟨1, AdjoinSimple.algebraMap_gen K₁ (a 1)⟩)
  have hd₂ : finrank ℚ K₂ ≤ d * n ^ 2 := by
    have : Module.Free K₁ K₂ := Module.Free.of_divisionRing K₁ K₂
    rw [← Module.finrank_mul_finrank ℚ K₁ K₂, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul hd₁ hm₂
  obtain ⟨hDegThree, hDiscrThree⟩ := root_extension_degree_and_discr_le (d := d) hD hS hG2Ne hG2Deg (hG2Root 2) hd₂
    (hHeightBound68 φ₃ _ hCompEq15 _ ⟨2, AdjoinSimple.algebraMap_gen K₂ (a 2)⟩)
  have hd₃ : finrank ℚ K₃ ≤ d * n ^ 3 := by
    have : Module.Free K₂ K₃ := Module.Free.of_divisionRing K₂ K₃
    rw [← Module.finrank_mul_finrank ℚ K₂ K₃, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul hd₂ hDegThree
  have hmem : ∀ i, a i ∈ K₃ := by
    intro i
    fin_cases i
    · exact K₃.algebraMap_mem ⟨a 0, K₂.algebraMap_mem ⟨a 0, mem_adjoin_simple_self F (a 0)⟩⟩
    · exact K₃.algebraMap_mem ⟨a 1, mem_adjoin_simple_self K₁ (a 1)⟩
    · exact mem_adjoin_simple_self K₂ (a 2)
  have hPMem : ∀ i, P i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨-, h⟩ | ⟨h, -, -⟩ <;> rw [h]
    · exact hmem i
    · exact K₃.one_mem
  have hQMem : ∀ i, Q i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    · exact K₃.one_mem
    · exact K₃.zero_mem
  have hE := root_extension_factor_nonneg d n
  have hnNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  have hC : (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * rootExtensionDiscriminantFactor d n + (n + 2) := by
    have : 0 ≤ ((n : ℝ) ^ 2 + n + 1) * rootExtensionDiscriminantFactor d n := mul_nonneg (by positivity) hE
    nlinarith [pow_nonneg hnNonneg 3]
  refine ⟨K₃, inferInstance, inferInstance, φ₃.toAlgebra, fun i => ⟨P i, hPMem i⟩,
    fun i => ⟨Q i, hQMem i⟩, hd₃, ?_, ?_, ?_, ?_⟩
  · have h0 := log_abs_discr_nonneg8 F
    have e₂ := hDiscrTwo.trans (add_le_add (mul_le_mul_of_nonneg_left hDiscrOne hnNonneg) le_rfl)
    have e₃ := hDiscrThree.trans (add_le_add (mul_le_mul_of_nonneg_left e₂ hnNonneg) le_rfl)
    refine e₃.trans (le_of_sub_nonneg ?_)
    have key : ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * rootExtensionDiscriminantFactor d n + (n + 2)) *
          (1 + coefficientHeightSum f + Real.log |(discr F : ℝ)|) -
        (n * (n * (n * Real.log |(discr F : ℝ)| + rootExtensionDiscriminantFactor d n * (1 + coefficientHeightSum f)) +
          rootExtensionDiscriminantFactor d n * (1 + coefficientHeightSum f)) + rootExtensionDiscriminantFactor d n * (1 + coefficientHeightSum f)) =
        (n : ℝ) ^ 3 * (1 + coefficientHeightSum f) +
          ((n : ℝ) ^ 2 + n + 1) * rootExtensionDiscriminantFactor d n * Real.log |(discr F : ℝ)| +
          (n + 2) * (1 + coefficientHeightSum f + Real.log |(discr F : ℝ)|) := by
      ring
    rw [key]
    positivity
  · intro i
    dsimp only
    have hC' : ((n : ℝ) + 2) * (1 + coefficientHeightSum f) ≤
        ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * rootExtensionDiscriminantFactor d n + (n + 2)) * (1 + coefficientHeightSum f) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, -⟩
    · have hq : (⟨Q i, hQMem i⟩ : K₃) = 1 := Subtype.ext hQ
      rw [hq, ht_one, add_zero]
      exact (hHeightBound68 φ₃ _ hCompEq15 _ ⟨i, hP⟩).trans hC'
    · have hp : (⟨P i, hPMem i⟩ : K₃) = 1 := Subtype.ext hP
      have hq : (⟨Q i, hQMem i⟩ : K₃) = 0 := Subtype.ext hQ
      rw [hp, hq, ht_one, ht_zero, add_zero]
      exact (mul_nonneg (by linarith) (by linarith)).trans hC'
  · intro i j hij h
    apply hdist i j hij
    simpa using congrArg Subtype.val h
  · intro i
    dsimp only
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, hlt⟩
    · refine Or.inl ⟨Subtype.ext hQ, ?_⟩
      rw [IsRoot.def]
      apply (algebraMap K₃ (AlgebraicClosure F)).injective
      rw [map_zero, eval_map, hom_eval₂, RingHom.algebraMap_toAlgebra, hCompEq15, ← aeval_def]
      change aeval (P i) f = 0
      rw [hP]
      exact ha i
    · exact Or.inr ⟨Subtype.ext hP, Subtype.ext hQ, hlt⟩

def threeRootExtensionBound (d n : ℕ) : ℕ :=
  n ^ 3 + (n ^ 2 + n + 1) * (2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)) + (n + 2)

theorem exists_three_bounded_projective_roots (d n : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (f : F[X]) (hDegLe113 : f.natDegree ≤ n)
    (hroots : 3 ≤ projectiveRootCount (AlgebraicClosure F) n f) (hIntegral100 : ∀ i, IsIntegral ℤ (f.coeff i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤
        threeRootExtensionBound d n * (1 + coefficientHeightSum f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ threeRootExtensionBound d n * (1 + coefficientHeightSum f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  obtain ⟨C, hCe, -, hC⟩ := exists_three_roots_of_discr_bound simple_extension_discriminant_bound d n
  have e : (threeRootExtensionBound d n : ℝ) = C := by
    rw [hCe, threeRootExtensionBound, rootExtensionDiscriminantFactor]
    push_cast
    ring
  rw [e]
  exact hC F hd f hDegLe113 hroots hIntegral100

private theorem le_exp_neg_one_of_lt_one {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1) := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

private theorem valuation_homogenization_le_one {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) (n : ℕ) {g : L[X]} (hg : ∀ i, v.valuation L (g.coeff i) ≤ 1)
    {x z : L} (hx : v.valuation L x ≤ 1) (hz : v.valuation L z ≤ 1) :
    v.valuation L (homogeneousEval2 n g x z) ≤ 1 := by
  unfold homogeneousEval2
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_one' (mul_le_one' (hg i) (pow_le_one' hx _)) (pow_le_one' hz _)

open Classical in
theorem height_ratio_le_of_three_roots {L : Type} [Field L] [NumberField L] {ε A : ℝ}
    (hA : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε) * logarithmicRadical2 y + A * (1 + Real.log |(discr L : ℝ)|))
    (hε : 0 ≤ ε) {n : ℕ} {g : L[X]} (hg : g.natDegree ≤ n)
    (hIntegral100 : ∀ i, IsIntegral ℤ (g.coeff i)) (p q : Fin 3 → L)
    (hD : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0)
    (hCases20 : ∀ i, (q i = 1 ∧ g.IsRoot (p i)) ∨ (p i = 1 ∧ q i = 0 ∧ g.natDegree < n))
    (S : Finset (HeightOneSpectrum (𝓞 L))) (μ w x z : L) (hμ : μ ≠ 0) (hw : IsSUnit S w)
    (hz : z ≠ 0) (hx : IsSIntegral S x) (hIntegralZ : IsSIntegral S z)
    (hF : homogeneousEval2 n g x z = μ * w) :
    ht (x / z) ≤ (1 + ε) * (normalizedLogNormSum S + ht μ) +
      (1 + ε) * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) +
      A * (1 + Real.log |(discr L : ℝ)|) + 5 * ∑ i, (ht (p i) + ht (q i)) + 5 := by
  obtain ⟨D, hDDef⟩ : ∃ D : Fin 3 → Fin 3 → L, D = fun i j => p i * q j - p j * q i := ⟨_, rfl⟩
  obtain ⟨ℓ, hEllDef⟩ : ∃ ℓ : Fin 3 → L, ℓ = fun i => q i * x - p i * z := ⟨_, rfl⟩
  have hDNe : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j h => by simpa [hDDef] using hD i j h
  have hwNe : w ≠ 0 := hw.1
  have hEllNe : ∀ i, ℓ i ≠ 0 := by
    intro i
    rcases hCases20 i with ⟨hq, hr⟩ | ⟨hp, hq, -⟩
    · intro h0
      have hxz : x / z = p i := by
        have : x = p i * z := by simpa [hEllDef, hq, sub_eq_zero] using h0
        rw [this, mul_div_cancel_right₀ _ hz]
      have := homogenized_eval_eq_pow_mul_eval hg x hz
      rw [hxz, hr.eq_zero, mul_zero, hF] at this
      exact mul_ne_zero hμ hwNe this
    · simpa [hEllDef, hp, hq] using hz
  set extraPlaces := (valuationSupport μ).filter (· ∉ S) with hTμ
  set B := valuationSupport (p 0) ∪ valuationSupport (p 1) ∪ valuationSupport (p 2) ∪
    valuationSupport (D 1 2) ∪ valuationSupport (D 2 0) ∪ valuationSupport (D 0 1) with hB
  set T := S ∪ extraPlaces ∪ B with hT
  have hint : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (g.coeff i) ≤ 1 :=
    fun v i => valuation_le_one_of_is_integral5 v (hIntegral100 i)
  have hunit : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), y ≠ 0 → v ∉ valuationSupport y →
      v.valuation L y = 1 := fun {y} v hy hWitness => by
    by_contra h
    exact hWitness ((mem_valuationSupport_iff hy).2 h)
  have hle : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), v ∉ valuationSupport y →
      v.valuation L y ≤ 1 := fun {y} v hWitness => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (hunit v hy hWitness).le
  have hEllUnit : ∀ v ∉ T, ∀ i, v.valuation L (ℓ i) = 1 := by
    intro v hWitness i
    have hvNotS : v ∉ S := fun h => hWitness (by simp [hT, h])
    have hvNotRestricted : v ∉ extraPlaces := fun h => hWitness (by simp [hT, h])
    have hp0 : v ∉ valuationSupport (p 0) := fun h => hWitness (by simp [hT, hB, h])
    have hp1 : v ∉ valuationSupport (p 1) := fun h => hWitness (by simp [hT, hB, h])
    have hp2 : v ∉ valuationSupport (p 2) := fun h => hWitness (by simp [hT, hB, h])
    have hMuUnit : v.valuation L μ = 1 := by
      refine hunit v hμ fun h => hvNotRestricted ?_
      simp [hTμ, h, hvNotS]
    have hFUnit : v.valuation L (homogeneousEval2 n g x z) = 1 := by
      rw [hF, map_mul, hMuUnit, hw.2 v hvNotS, one_mul]
    have hpValLe : ∀ j, v.valuation L (p j) ≤ 1 := by
      intro j
      fin_cases j
      · exact hle v hp0
      · exact hle v hp1
      · exact hle v hp2
    rcases hCases20 i with ⟨hq, hr⟩ | ⟨hp, hq, hlt⟩
    · simpa [hEllDef, hq] using
        root_factor_valuation_eq_one v hg (hint v) hr (hpValLe i) (hx v hvNotS) (hIntegralZ v hvNotS) hFUnit
    · simpa [hEllDef, hp, hq] using
        homogenizing_valuation_eq_one v hlt (hint v) (hx v hvNotS) (hIntegralZ v hvNotS) hFUnit
  have hDUnit : ∀ v ∉ T, v.valuation L (D 1 2) = 1 ∧ v.valuation L (D 2 0) = 1 ∧
      v.valuation L (D 0 1) = 1 := by
    intro v hWitness
    have h12 : v ∉ valuationSupport (D 1 2) := fun h => hWitness (by simp [hT, hB, h])
    have hvNotSuppD20 : v ∉ valuationSupport (D 2 0) := fun h => hWitness (by simp [hT, hB, h])
    have hvNotSuppD01 : v ∉ valuationSupport (D 0 1) := fun h => hWitness (by simp [hT, hB, h])
    exact ⟨hunit v (hDNe 1 2 (by decide)) h12, hunit v (hDNe 2 0 (by decide)) hvNotSuppD20,
      hunit v (hDNe 0 1 (by decide)) hvNotSuppD01⟩
  have hN : -(D 1 2 * ℓ 0) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (hDNe 1 2 (by decide)) (hEllNe 0))
  have hDenomNe : D 2 0 * ℓ 1 ≠ 0 := mul_ne_zero (hDNe 2 0 (by decide)) (hEllNe 1)
  have hdiff : -(D 1 2 * ℓ 0) - D 2 0 * ℓ 1 = D 0 1 * ℓ 2 := by
    simp only [hDDef, hEllDef]
    ring
  have hRatioNe : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 0 := div_ne_zero hN hDenomNe
  have hRatioNeOne : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hDenomNe]
    intro h
    rw [h, sub_self] at hdiff
    exact mul_ne_zero (hDNe 0 1 (by decide)) (hEllNe 2) hdiff.symm
  have hSubOneEq : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) - 1 = D 0 1 * ℓ 2 / (D 2 0 * ℓ 1) := by
    rw [div_sub_one hDenomNe, hdiff]
  have hRadicalLe : logarithmicRadical2 (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ normalizedLogNormSum T := by
    refine radical_le_of_units_outside T fun v hWitness => ⟨?_, ?_⟩
    · rw [map_div₀, Valuation.map_neg, map_mul, map_mul, (hDUnit v hWitness).1, (hDUnit v hWitness).2.1,
        hEllUnit v hWitness 0, hEllUnit v hWitness 1]
      simp
    · rw [hSubOneEq, map_div₀, map_mul, map_mul, (hDUnit v hWitness).2.1, (hDUnit v hWitness).2.2, hEllUnit v hWitness 1,
        hEllUnit v hWitness 2]
      simp
  have hNormSumLe2 : normalizedLogNormSum extraPlaces ≤ ht μ := by
    have h := mul_normalized_log_norm_le_ht hμ extraPlaces 1 fun v hWitness => by
      rw [hTμ, Finset.mem_filter] at hWitness
      have hMuNotUnit : v.valuation L μ ≠ 1 := (mem_valuationSupport_iff hμ).1 hWitness.1
      have hLocal := valuation_homogenization_le_one v n (hint v) (hx v hWitness.2) (hIntegralZ v hWitness.2)
      rw [hF, map_mul, hw.2 v hWitness.2, mul_one] at hLocal
      simpa using le_exp_neg_one_of_lt_one (lt_of_le_of_ne hLocal hMuNotUnit)
    simpa using h
  have hBBound : normalizedLogNormSum B ≤ 2 * (ht (p 0) + ht (p 1) + ht (p 2) + ht (D 1 2) + ht (D 2 0) +
      ht (D 0 1)) := by
    have u1 := normalized_log_norm_union_le (valuationSupport (p 0) ∪ valuationSupport (p 1) ∪ valuationSupport (p 2) ∪
      valuationSupport (D 1 2) ∪ valuationSupport (D 2 0)) (valuationSupport (D 0 1))
    have hUnion4 := normalized_log_norm_union_le (valuationSupport (p 0) ∪ valuationSupport (p 1) ∪ valuationSupport (p 2) ∪
      valuationSupport (D 1 2)) (valuationSupport (D 2 0))
    have hUnionBound := normalized_log_norm_union_le (valuationSupport (p 0) ∪ valuationSupport (p 1) ∪
      valuationSupport (p 2)) (valuationSupport (D 1 2))
    have u4 := normalized_log_norm_union_le (valuationSupport (p 0) ∪ valuationSupport (p 1)) (valuationSupport (p 2))
    have hUnionPair := normalized_log_norm_union_le (valuationSupport (p 0)) (valuationSupport (p 1))
    have s0 := support_log_norm_le_twice_ht (p 0)
    have s1 := support_log_norm_le_twice_ht (p 1)
    have s2 := support_log_norm_le_twice_ht (p 2)
    have hSuppD12 := support_log_norm_le_twice_ht (D 1 2)
    have hSuppD20 := support_log_norm_le_twice_ht (D 2 0)
    have hSuppD01 := support_log_norm_le_twice_ht (D 0 1)
    rw [hB]
    linarith
  have hTBound : normalizedLogNormSum T ≤ normalizedLogNormSum S + ht μ + normalizedLogNormSum B := by
    have u1 := normalized_log_norm_union_le (S ∪ extraPlaces) B
    have hUnion4 := normalized_log_norm_union_le S extraPlaces
    rw [hT]
    linarith
  have hDHt : ∀ i j, ht (D i j) ≤ ht (p i) + ht (q j) + ht (p j) + ht (q i) + Real.log 2 := by
    intro i j
    have h1 := ht_sub_le (p i * q j) (p j * q i)
    have h2 := ht_mul_le (p i) (q j)
    have h3 := ht_mul_le (p j) (q i)
    rw [hDDef]
    linarith
  have hLogTwoLe : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hDetNe : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) ≠ 0 := by
    have h : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) =
        D 1 2 * D 2 0 * D 1 0 := by
      simp only [hDDef]
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (hDNe 1 2 (by decide)) (hDNe 2 0 (by decide)))
      (hDNe 1 0 (by decide))
  have hAuxIdentity := ht_le_linear_fractional_ht (-(D 1 2 * q 0)) (D 1 2 * p 0) (D 2 0 * q 1)
    (-(D 2 0 * p 1)) x z hDetNe
  have hRatioEq12 : (-(D 1 2 * q 0) * x + D 1 2 * p 0 * z) / (D 2 0 * q 1 * x + -(D 2 0 * p 1) * z) =
      -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) := by
    congr 1 <;> (simp only [hEllDef]; ring)
  rw [hRatioEq12, ht_neg, ht_neg] at hAuxIdentity
  have m1 := ht_mul_le (D 1 2) (q 0)
  have hHtD12p0 := ht_mul_le (D 1 2) (p 0)
  have hHtD20q1 := ht_mul_le (D 2 0) (q 1)
  have hHtD20p1 := ht_mul_le (D 2 0) (p 1)
  have habc := hA _ hRatioNe hRatioNeOne
  have hD12Est := hDHt 1 2
  have hD20Est := hDHt 2 0
  have hD01Est := hDHt 0 1
  have hp0 := ht_nonneg (p 0)
  have hp1 := ht_nonneg (p 1)
  have hp2 := ht_nonneg (p 2)
  have hq0Nonneg := ht_nonneg (q 0)
  have hq1Nonneg := ht_nonneg (q 1)
  have hq2Nonneg := ht_nonneg (q 2)
  simp only [Fin.sum_univ_three]
  have hRadicalBound : logarithmicRadical2 (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ normalizedLogNormSum S + ht μ +
      (8 * (ht (p 0) + ht (q 0) + (ht (p 1) + ht (q 1)) + (ht (p 2) + ht (q 2))) + 6) := by
    linarith
  have := mul_le_mul_of_nonneg_left hRadicalBound (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end ReciprocalBoundConsequences
