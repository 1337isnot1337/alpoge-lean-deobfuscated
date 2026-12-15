/- Reading edition
Combines bounded rational representations, denominator nonvanishing, and estimates for
finite unions of exceptional points to transfer covering bounds to a larger growth
function.
-/

module
public import P.Consequences.H.HeightRatioFromLocalBounds
public import P.Consequences.D.DerivationNonvanishingOnTranscendentals

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData Finset

section RelativeExtension
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_nonpos_of_zero_or_one {x : F} (h : x = 0 ∨ x = 1) : ht x ≤ 0 := by
  rcases h with rfl | rfl <;> simp [ht]

private theorem degree_compatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hDegLe103, hCoeffHt4, hBBound10, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hDegLe103.trans hg,
    fun i j => (hCoeffHt4 i j).trans hH, fun j => (hBBound10 j).trans hH, he⟩

private theorem height_bound_nonneg_of_compatible {t y f : K} {g : ℕ} {H : ℝ} (h : DegreeCompatible F t y g H f) : 0 ≤ H := by
  obtain ⟨A, -, -, -, -, hCoeffHt4, -, -⟩ := h
  have := hCoeffHt4 (A.natDegree + 1) 0
  rwa [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), coeff_zero, ht, Height.logHeight₁_zero,
    zero_div] at this

private theorem degree_compatible_parameter2 (t y : K) : DegreeCompatible F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => height_nonpos_of_zero_or_one ?_,
    fun j => height_nonpos_of_zero_or_one ?_, by simp⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_X]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem degree_compatible_generator (t y : K) : DegreeCompatible F t y 1 0 y := by
  refine ⟨X, 1, one_ne_zero, ⟨natDegree_X_le, fun i => ?_⟩, by simp, fun i j => height_nonpos_of_zero_or_one ?_,
    fun j => height_nonpos_of_zero_or_one ?_, by simp⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_X]; split_ifs
    · rw [coeff_one]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem degree_compatible_parameter_pow_mul {t y f : K} {g j : ℕ} {H : ℝ} (h : DegreeCompatible F t y g H f) (hj : j ≤ g) :
    DegreeCompatible F t y (2 * g) H (t ^ j * f) := by
  have hH : 0 ≤ H := height_bound_nonneg_of_compatible h
  obtain ⟨A, B, hB, hA, hDegLe103, hCoeffHt4, hBBound10, he⟩ := h
  refine ⟨C (X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, hDegLe103.trans (by omega), fun i l => ?_, hBBound10, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := hA.2 i
    omega
  · rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · exact hCoeffHt4 _ _
    · rw [ht, Height.logHeight₁_zero, zero_div]; exact hH
  · rw [eval₂_mul, eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
    ring

omit [NumberField F] in
private theorem aeval_mem (O : points2 F K) {t : K} (htMem26 : t ∈ O.1) (p : F[X]) : aeval t p ∈ O.1 :=
    by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (O.2.1 c) (O.1.pow_mem htMem26 n)

omit [NumberField F] in
private theorem eval₂_mem (O : points2 F K) {t y : K} (htMem26 : t ∈ O.1) (hyMem55 : y ∈ O.1) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n c => rw [eval₂_monomial]; exact mul_mem (aeval_mem O htMem26 c) (O.1.pow_mem hyMem55 n)

private theorem exists_bounded_regularizing_denom (hV : PlaceResidueProperties) {t y f : K} {g : ℕ} {H : ℝ} (h : DegreeCompatible F t y g H f)
    (ht : Transcendental F t) : ∃ b : K, b ≠ 0 ∧ DegreeCompatible F t y g H b ∧
      ∀ O : points2 F K, t ∈ O.1 → y ∈ O.1 → residueValue O b ≠ 0 → f ∈ O.1 := by
  have hH : 0 ≤ H := height_bound_nonneg_of_compatible h
  obtain ⟨A, B, hB, hA, hDegLe103, hCoeffHt4, hBBound10, he⟩ := h
  have hAevalNe : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
  refine ⟨aeval t B, hAevalNe, ⟨C B, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i l => ?_,
    fun l => ?_, by simp⟩, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp [hDegLe103]
  · rw [coeff_C]; split_ifs
    · exact hBBound10 l
    · rw [coeff_zero, StatementData.ht, Height.logHeight₁_zero, zero_div]; exact hH
  · exact (height_nonpos_of_zero_or_one (by rw [coeff_one]; split_ifs <;> simp)).trans hH
  · intro O htMem26 hyMem55 hb
    obtain ⟨-, -, -, hinv⟩ := (hV F K).1 O
    have hf : f = (aeval t B)⁻¹ * A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← he, inv_mul_cancel_left₀ hAevalNe]
    rw [hf]
    exact mul_mem (hinv _ hb) (eval₂_mem O htMem26 hyMem55 A)

end RelativeExtension

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem value_mul_of_mem (hV : PlaceResidueProperties) (O : points2 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    :
    residueValue O (a * b) = residueValue O a * residueValue O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨a, ha⟩ ⟨b, hb⟩
  rw [hφ, hφ, hφ] at h
  exact h

private theorem inv_mem_and_value_div (hV : PlaceResidueProperties) (O : points2 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    (hValNe21 : residueValue O b ≠ 0) : b⁻¹ ∈ O.1 ∧ residueValue O (a / b) = residueValue O a / residueValue O b := by
  obtain ⟨-, -, hc, hinv⟩ := (hV F K).1 O
  have hbInvMem : b⁻¹ ∈ O.1 := hinv b hValNe21
  refine ⟨hbInvMem, ?_⟩
  have hb' : b ≠ 0 := by
    rintro rfl
    apply hValNe21
    simpa using hc 0
  have hv1 : residueValue O (1 : K) = 1 := by simpa using hc 1
  have h1 := value_mul_of_mem hV O hb hbInvMem
  rw [mul_inv_cancel₀ hb', hv1] at h1
  rw [div_eq_mul_inv, value_mul_of_mem hV O ha hbInvMem, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1.symm]

end Values

section Counting

private theorem encard_biunion_le_card_mul {ι α : Type} (T : Finset ι) (s : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ T, (s i).encard ≤ c) : (⋃ i ∈ T, s i).encard ≤ T.card * c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc (s a ∪ ⋃ i ∈ T, s i).encard
        ≤ (s a).encard + (⋃ i ∈ T, s i).encard := Set.encard_union_le _ _
      _ ≤ c + T.card * c := add_le_add (h a (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      _ = ((T.card + 1 : ℕ) : ℕ∞) * c := by push_cast; ring

private theorem natDegree_det_le2 {F n : Type} [Field F] [Fintype n] [DecidableEq n] (M : Matrix n n
    F[X]) (e : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ Fintype.card n * e := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : n, e := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * e := by simp

end Counting


section Bounds

private theorem growth_iterate_bound_rules (hClosure34 : GrowthClosureProperties) {G : ℕ → ℕ} (hG : Good G) (b : ℕ) :
    (∀ i j x, i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b) ∧
    (∀ i x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧
      x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ 4 ≤ G^[1] b := by
  obtain ⟨-, -, -, hmono, hGrowth, -⟩ := hClosure34 G hG
  refine ⟨fun i j x hij hx => hx.trans (hmono i j b b hij le_rfl), fun i x y hx hy => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -, hOrderMem⟩ := hGrowth i b x y hx hy
    exact ⟨h1, h2, h3, hOrderMem⟩
  · rw [Function.iterate_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b

private theorem growth_sum_le_lift (hClosure34 : GrowthClosureProperties) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) + G (G (G (2 *
        g))) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := growth_iterate_bound_rules hClosure34 hG g
  have hStepAux5 : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) hStepAux5
  have a1 : G g ≤ G^[1] g := (cl 0 g g hStepAux5 hStepAux5).2.2.2
  have hTwoLe4 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have a2 : g * G g ≤ G^[2] g := (cl 1 g (G g) g1 a1).2.1
  have hTwoMulLe : 2 * g ≤ G^[2] g := (cl 1 2 g hTwoLe4 g1).2.1
  have hSqMulLe : 2 * g * g ≤ G^[3] g := (cl 2 (2 * g) g hTwoMulLe (up 0 2 g (by norm_num) hStepAux5)).2.1
  have hStepFour : 2 * g * g * (2 * g) ≤ G^[4] g := (cl 3 _ _ hSqMulLe (up 2 3 _ (by norm_num) hTwoMulLe)).2.1
  have hIterThree2 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ hTwoMulLe hTwoMulLe).2.2.2
  have hIterFour2 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ hIterThree2 hIterThree2).2.2.2
  have hIterFive2 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ hIterFour2 hIterFour2).2.2.2
  have s1 : G g + g * G g ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) a1) (up 2 5 _ (by norm_num)
      a2)).1
  have s2 : G g + g * G g + g * G g ≤ G^[7] g := (cl 6 _ _ s1 (up 2 6 _ (by norm_num) a2)).1
  have hStepEight : G g + g * G g + g * G g + 2 * g * g * (2 * g) ≤ G^[8] g :=
    (cl 7 _ _ s2 (up 4 7 _ (by norm_num) hStepFour)).1
  have hStepNine : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) ≤ G^[9] g :=
    (cl 8 _ _ hStepEight (up 3 8 _ (by norm_num) hIterThree2)).1
  have hStepTen : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) ≤ G^[10] g
      :=
    (cl 9 _ _ hStepNine (up 5 9 _ (by norm_num) hIterFive2)).1
  have hClTen := (cl 10 _ _ hStepTen (up 5 10 _ (by norm_num) hIterFive2)).1
  exact (up 11 99 _ (by norm_num) hClTen).trans (hG' g)

private theorem nested_growth_le_lift (hClosure34 : GrowthClosureProperties) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    2 * G (G (G (2 * g))) * (2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := growth_iterate_bound_rules hClosure34 hG g
  have hStepAux5 : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) hStepAux5
  have a1 : G g ≤ G^[1] g := (cl 0 g g hStepAux5 hStepAux5).2.2.2
  have hTwoLe4 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have hOneLeG2 : 1 ≤ G^[1] g := le_trans (by norm_num) h4
  have exists_const_of_eighth_power_relations : 3 ≤ G^[1] g := le_trans (by norm_num) h4
  have hTwoMulLe : 2 * g ≤ G^[2] g := (cl 1 2 g hTwoLe4 g1).2.1
  have hIterThree2 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ hTwoMulLe hTwoMulLe).2.2.2
  have hIterFour2 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ hIterThree2 hIterThree2).2.2.2
  have hIterFive2 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ hIterFour2 hIterFour2).2.2.2
  have c1 : 2 * G (G (G (2 * g))) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) hTwoLe4) hIterFive2).2.1
  have c2 : 1 + G (2 * g) ≤ G^[4] g := (cl 3 _ _ (up 1 3 _ (by norm_num) hOneLeG2) hIterThree2).1
  have hStepFive : G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[5] g := (cl 4 _ _ hIterFour2 c2).2.1
  have hStepSix : 2 + G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) hTwoLe4)
      hStepFive).1
  have hStepSeven : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g ≤ G^[7] g :=
    (cl 6 _ _ hStepSix (up 1 6 _ (by norm_num) a1)).1
  have hCubeLe : G g ^ 3 ≤ G^[2] g := (cl 1 _ _ a1 exists_const_of_eighth_power_relations).2.2.1
  have hStepEightAlt : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3 ≤ G^[8] g :=
    (cl 7 _ _ hStepSeven (up 2 7 _ (by norm_num) hCubeLe)).1
  have hClEight := (cl 8 _ _ (up 6 8 _ (by norm_num) c1) hStepEightAlt).2.1
  exact (up 9 99 _ (by norm_num) hClEight).trans (hG' g)

private theorem growth_le_lift (hClosure34 : GrowthClosureProperties) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) : G g ≤ G' g :=
    by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, -, -⟩ := growth_iterate_bound_rules hClosure34 hG g
  have a1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
  exact (up 1 99 _ (by norm_num) a1).trans (hG' g)

end Bounds


section FieldPair
variable {L F : Type} [Field L] [Field F]

private theorem val_one2 (z : RationalPoint2 L F) : z.val 1 = 1 := by
  simp only [RationalPoint2.val, z.A.one_mem, dite_true]
  exact map_one z.φ

private theorem val_mul11 (z : RationalPoint2 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [RationalPoint2.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private theorem val_inv8 (z : RationalPoint2 L F) {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ = (z.val x)⁻¹ := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← val_mul11 z hx hx', mul_inv_cancel₀ h0, val_one2]
  exact eq_inv_of_mul_eq_one_right h

private theorem val_div2 (z : RationalPoint2 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, val_mul11 z hx hy', val_inv8 z hy hy' h0, div_eq_mul_inv]

end FieldPair

theorem lift_bounds_of_representation_cover : PointHeightSmallnessReduction := by
  classical
  intro hClosure34 hV hBaseSpec G G' hlift hrep hcov F K _ _ _ _ 𝓑 P₀ y g H₀ hS hgen
  have hK := hS.saturated_of_lift_base
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hHZeroNonneg : 0 ≤ H₀ := by
    have h0 : 0 ≤ height2 P₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg _
    exact h0.trans hS.height_le
  obtain ⟨hlt, -, -, -, -⟩ := hClosure34 G hlift.1
  obtain ⟨hli, -, hCardBound, -, -⟩ := hBaseSpec F K 𝓑
  have hOneLtCard : 1 < Fintype.card 𝓑.Index2 := lt_of_lt_of_le (by norm_num) (hgen.trans hCardBound)
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card hOneLtCard
  have hsNe : 𝓑.s a₀ ≠ 0 := hli.ne_zero a₀
  have hr : Transcendental F (𝓑.s a₁ * (𝓑.s a₀)⁻¹) := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 _ halg
    have h2 : LinearIndependent F ![𝓑.s a₀, 𝓑.s a₁] := by
      have := hli.comp ![a₀, a₁] (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
          [eq_comm])
      convert this using 1
      ext i; fin_cases i <;> rfl
    have := (LinearIndependent.pair_iff.1 h2 c (-1) (by
      rw [Algebra.smul_def, hc, inv_mul_cancel_right₀ hsNe, neg_one_smul, add_neg_cancel])).2
    norm_num at this
  have hDNe : 𝓑.D (𝓑.s a₁ * (𝓑.s a₀)⁻¹) ≠ 0 := derivation_ne_zero_of_transcendental2 hK 𝓑.D 𝓑.hTrans4 hr
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hg2 : 2 ≤ g := (hgen.trans hCardBound).trans hS.card_le
  have hSCompat : ∀ a, DegreeCompatible F 𝓑.t y (2 * g) H₀ (𝓑.s a) := fun a =>
    degree_compatible_parameter_pow_mul (hS.basis a.1).2 (by have := a.2.isLt; have := hS.hSuccDegreeLePow a.1; omega)
  have hTCompat : DegreeCompatible F 𝓑.t y (2 * g) H₀ 𝓑.t := degree_compatible_mono (degree_compatible_parameter2 _ _) (by omega) hHZeroNonneg
  have hDegCompat : DegreeCompatible F 𝓑.t y (2 * g) H₀ y := degree_compatible_mono (degree_compatible_generator _ _) (by omega) hHZeroNonneg
  have hEventually : ∀ n, g ≤ n → DegreeLe2 P₀ n := fun n hn =>
    ⟨hS.degree.1.trans hn, fun i => (hS.degree.2 i).trans hn⟩
  have hR := fun (n : ℕ) (H : ℝ) (hn : g ≤ n) (hH : H₀ ≤ H) =>
    hrep F K P₀ 𝓑.t y 𝓑.D n H hS.model 𝓑.hTrans4 (hEventually n hn) (hS.height_le.trans hH)
  have hg₂ : 2 * g ≤ G (2 * g) := (hlt _).le
  have hg₃ : G (2 * g) ≤ G (G (2 * g)) := (hlt _).le
  have hG₂ : (1 : ℝ) ≤ G (2 * g) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt (2 * g)))
  have hOneLeGG : (1 : ℝ) ≤ G (G (2 * g)) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt _))
  have hH₂ : H₀ ≤ G (2 * g) * (1 + H₀) := by nlinarith
  have hProdLe : G (2 * g) * (1 + H₀) ≤ G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) := by nlinarith
  have hinv : DegreeCompatible F 𝓑.t y (G (2 * g)) (G (2 * g) * (1 + H₀)) (𝓑.s a₀)⁻¹ :=
    ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (hSCompat a₀) (hSCompat a₀)).1 _ (Or.inr (Or.inr (Or.inl
        rfl)))
  have hCompatLarge : DegreeCompatible F 𝓑.t y (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)))
      (𝓑.s a₁ * (𝓑.s a₀)⁻¹) :=
    ((hR (G (2 * g)) (G (2 * g) * (1 + H₀)) (by omega) hH₂).2 _ _
      (degree_compatible_mono (hSCompat a₁) hg₂ hH₂) hinv).1 _ (Or.inr (Or.inl rfl))
  have hRApp := hR (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀))) (by omega) (hH₂.trans
      hProdLe)
  have hApplied := (hRApp.2 _ _ hCompatLarge (degree_compatible_mono hTCompat (hg₂.trans hg₃) (hH₂.trans hProdLe))).2.2 hDNe
  have hAppliedAlt := (hRApp.2 _ _ hCompatLarge (degree_compatible_mono hDegCompat (hg₂.trans hg₃) (hH₂.trans hProdLe))).2.2 hDNe
  have hBaseApp := ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (hSCompat a₀) (hSCompat a₀)).2.1 hsNe
  have hR₁ := hR g H₀ le_rfl le_rfl
  choose hMono10 hRootNe hRootMem5 hOmegaInt using fun l => exists_bounded_regularizing_denom hV (hS.basis l).1 𝓑.transcendental
  choose rowSchedule hValNonzero hDualMem hDualInt using fun l => exists_bounded_regularizing_denom hV (hS.basis l).2 𝓑.transcendental
  obtain ⟨Ξ, S, hcard, hSMem, hSc, hcov'⟩ := hcov F K 𝓑 P₀ y g H₀ hS
  set Δ := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hΔ
  set r' := 𝓑.s a₁ * (𝓑.s a₀)⁻¹ with hr'
  set g₃ := G (G (2 * g)) with hgThreeDef
  set H₃ : ℝ := G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) with hKeyEq4
  let B₁ : Set (points2 F K) := {O | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  let B₂ : Set (points2 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | residueValue O (hMono10 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (residueValue O 𝓑.t) + ht (residueValue O y)) < ht (residueValue O (hMono10 l))}
  let B₃ : Set (points2 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | residueValue O (rowSchedule l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (residueValue O 𝓑.t) + ht (residueValue O y)) < ht (residueValue O (rowSchedule l))}
  let B₄ : Set (points2 F K) := {O | Δ.eval (residueValue O 𝓑.t) = 0}
  let badSet2 : Set (points2 F K) := {O | residueValue O (𝓑.s a₀) = 0 ∨
    (G (2 * g) : ℝ) * (1 + H₀ + ht (residueValue O 𝓑.t) + ht (residueValue O y)) < ht (residueValue O (𝓑.s a₀))}
  let tBadSet : Set (points2 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (residueValue O r')) < ht (residueValue O 𝓑.t)}
  let yBadSet : Set (points2 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (residueValue O r')) < ht (residueValue O y)}
  have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hc₁ : B₁.encard ≤ G g := hR₁.1
  have hc₂ : B₂.encard ≤ (g : ℕ∞) * G g := by
    refine (encard_biunion_le_card_mul _ _ _ fun l _ => (hR₁.2 _ _ (hRootMem5 l) (hRootMem5 l)).2.1 (hRootNe l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₃ : B₃.encard ≤ (g : ℕ∞) * G g := by
    refine (encard_biunion_le_card_mul _ _ _ fun l _ => (hR₁.2 _ _ (hDualMem l) (hDualMem l)).2.1 (hValNonzero l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₄ : B₄.encard ≤ ((2 * g * g * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : B₄ ⊆ ⋃ c ∈ Δ.roots.toFinset, {O : points2 F K | residueValue O 𝓑.t = c} := by
      intro O hO
      have hDeltaRoot : Δ.eval (residueValue O 𝓑.t) = 0 := hO
      exact Set.mem_biUnion (Multiset.mem_toFinset.2 ((mem_roots (IntegralBasisData.det_table_ne_zero 𝓑)).2
          hDeltaRoot)) rfl
    have hDeltaDeg3 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * g) := by
      have := natDegree_det_le2 (Matrix.of fun l l' => 𝓑.table l l' 0) (2 * g) (by
        intro l l'
        by_cases h0 : 𝓑.table l l' 0 = 0
        · simp [h0]
        · have h1 := 𝓑.tableIntegral l l' 0 h0
          have h2 := hS.hSuccDegreeLePow l
          have h3 := hS.hSuccDegreeLePow l'
          simp only [Matrix.of_apply]
          omega)
      rwa [Fintype.card_fin] at this
    have hroots : Δ.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hDeltaDeg3)
    refine (Set.encard_le_encard hsub).trans ((encard_biunion_le_card_mul _ _ _ fun c _ => (hV F K).2 _
      𝓑.transcendental hfin c).trans ?_)
    rw [hrank]
    have : Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ 2 * g * g * (2 * g) := by
      calc Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ ((𝓑.m + 1) * (2 * g)) * (2 * (𝓑.m + 1)) :=
            Nat.mul_le_mul_right _ hroots
        _ ≤ (g * (2 * g)) * (2 * g) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (by omega)
        _ = 2 * g * g * (2 * g) := by ring
    exact_mod_cast this
  have hFirstEncard : badSet2.encard ≤ G (2 * g) := hBaseApp
  have hSecondEncard : tBadSet.encard ≤ G g₃ := hApplied
  have hThirdEncard : yBadSet.encard ≤ G g₃ := hAppliedAlt
  have hLiftBound := growth_le_lift hClosure34 hlift g
  have hN1 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.zero_lt_of_lt (hlt g))
  refine ⟨Ξ, S, B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ badSet2 ∪ tBadSet ∪ yBadSet, hcard.trans hLiftBound, fun u hu => ⟨(hSMem u hu).1,
    degree_compatible_mono (hSMem u hu).2 hLiftBound (mul_le_mul_of_nonneg_right (by exact_mod_cast hLiftBound) (by
        linarith))⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hLiftBound) (by linarith))⟩, ?_, ?_⟩
  · have hu : ∀ (s t : Set (points2 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤
      a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    refine le_trans ?_ (Nat.cast_le.2 (growth_sum_le_lift hClosure34 hlift g))
    push_cast
    push_cast at hc₄
    exact hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ hc₁ hc₂) hc₃) hc₄)
        hFirstEncard) hSecondEncard) hThirdEncard
  · intro L _ _ D ι z O S' E hO hEvalMem hInput hD hInvBound hValNe hS' hE hUpper
    simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hOrderMem⟩, h7⟩ := hO
    obtain ⟨htMem26, hyMem55, hDMem⟩ : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := not_not.1 h1
    have hOmegaMem : ∀ l, 𝓑.ω l ∈ O.1 := fun l =>
      hOmegaInt l O htMem26 hyMem55 fun hz => h2 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have hDualMem2 : ∀ l, 𝓑.dual l ∈ O.1 := fun l =>
      hDualInt l O htMem26 hyMem55 fun hz => h3 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have hDeltaNe : Δ.eval (residueValue O 𝓑.t) ≠ 0 := h4
    have hS0Ne : residueValue O (𝓑.s a₀) ≠ 0 := fun hz => h5 (Or.inl hz)
    have hTHtLe : ht (residueValue O 𝓑.t) ≤ G g₃ * (1 + H₃ + ht (residueValue O r')) := not_lt.1 hOrderMem
    have hYHtLe : ht (residueValue O y) ≤ G g₃ * (1 + H₃ + ht (residueValue O r')) := not_lt.1 h7
    have hBasisMem : ∀ a, 𝓑.s a ∈ O.1 := fun a => show 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1 ∈ O.1 from
      O.1.toSubring.mul_mem (O.1.toSubring.pow_mem htMem26 _) (hDualMem2 _)
    have hHeightBound : IsGoodPoint 𝓑 y (ht (residueValue O 𝓑.t) + ht (residueValue O y) + ∑ l, ht (residueValue O (𝓑.ω l)) +
        ∑ l, ht (residueValue O (𝓑.dual l))) O := by
      have hOmegaHtNonneg : 0 ≤ ∑ l, ht (residueValue O (𝓑.ω l)) := Finset.sum_nonneg fun _ _ => ht_nonneg _
      have hDualHtNonneg : 0 ≤ ∑ l, ht (residueValue O (𝓑.dual l)) := Finset.sum_nonneg fun _ _ => ht_nonneg _
      have htNonneg := ht_nonneg (residueValue O 𝓑.t)
      have hy0 := ht_nonneg (residueValue O y)
      refine ⟨hDMem, hDeltaNe, ?_⟩
      rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨htMem26, by linarith⟩
      · exact ⟨hyMem55, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (residueValue O (𝓑.ω l))) (fun _ _ => ht_nonneg _)
          (Finset.mem_univ l)
        exact ⟨hOmegaMem l, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (residueValue O (𝓑.dual l))) (fun _ _ => ht_nonneg
          _)
          (Finset.mem_univ l)
        exact ⟨hDualMem2 l, by linarith⟩
    have hq : ∀ u ∈ Ξ, residueValue O (𝓑.D u / u) = residueValue O (𝓑.D u) / residueValue O u := fun u hu =>
      (inv_mem_and_value_div hV O (hValNe u hu).2.1 (hValNe u hu).1 (hValNe u hu).2.2).2
    have hValZero : residueValue O (0 : K) = 0 := by
      obtain ⟨-, -, hc0, -⟩ := (hV F K).1 O
      have := hc0 0
      rwa [map_zero] at this
    have hc := hcov' O _ hHeightBound fun u hu => (hValNe u hu).2.2
    have hXiApp := log_height_ratio_le_of_local_bounds Ξ (fun u => residueValue O (𝓑.D u) / residueValue O u) (fun u w => w
        (residueValue O u) = 1)
      (x₁ := residueValue O (𝓑.s a₁)) hS0Ne S (N := G g) (Nat.zero_lt_of_lt (hlt g)) E
      (fun w ν hν hNuCond => by
        obtain ⟨u, hu, hb⟩ := (hc w).1 ν hν hNuCond
        refine ⟨u, hu, ?_, ?_⟩ <;> rw [← hq u hu] <;> exact hb _)
      (fun w hw hS1 => by
        obtain ⟨u, hu, hu1, hb⟩ := (hc w).2 hw hS1
        refine ⟨u, hu, ?_, ?_, hu1⟩ <;> rw [map_div₀, hu1, div_one] <;> exact (hb _ a₀).1)
      (fun a b ha hb hU => by
        have hValRatio : ∀ u ∈ Ξ, z.val (D (ι u) / ι u) = residueValue O (𝓑.D u) / residueValue O u := by
          intro u hu
          obtain ⟨huMem, huAux, hu0⟩ := hValNe u hu
          have e1 := hEvalMem u huMem
          have e2 := hEvalMem _ huAux
          have huNe : u ≠ 0 := fun h => hu0 (by rw [h, hValZero])
          have hIotaNe : ι u ≠ 0 := (map_ne_zero ι).2 huNe
          rw [hD u, val_div2 z e2.1 e1.1 (hInvBound _ e1.1 (by rw [e1.2]; exact hu0)) hIotaNe, e1.2, e2.2]
        have hUpperApp := hUpper (fun _ v => ι (a v)) (fun _ w => ι (b w))
          (fun _ v => Finset.mem_map_of_mem _ (ha v)) (fun _ w => Finset.mem_map_of_mem _ (hb w))
              (by
            intro w hw _
            have hu := hU w fun c hc => by
              have := hw _ (hS' c hc)
              rw [(hInput c).2] at this
              exact this.le
            rw [(hEvalMem _ (hValNe _ (hb w)).1).2]
            exact hu)
        simp only [Finset.univ_unique, Finset.sum_singleton] at hUpperApp
        convert hUpperApp using 2 <;> funext v
        · exact (hValRatio _ (ha v)).symm
        · exact (hValRatio _ (hb v)).symm)
    have hrv : residueValue O r' = residueValue O (𝓑.s a₁) / residueValue O (𝓑.s a₀) := by
      rw [hr', ← div_eq_mul_inv]
      exact (inv_mem_and_value_div hV O (hBasisMem a₁) (hBasisMem a₀) hS0Ne).2
    have hGgNonneg : (0 : ℝ) ≤ G g := by positivity
    have hSumHtLe : ∑ c ∈ S, ht c ≤ G g * (G g * (1 + H₀)) := by
      calc ∑ c ∈ S, ht c ≤ ∑ c ∈ S, ((G g : ℝ) * (1 + H₀)) := Finset.sum_le_sum fun c hc => (hSc c
          hc).2
        _ = S.card * (G g * (1 + H₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ G g * (G g * (1 + H₀)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.le_add_left S.card Ξ.card).trans hcard) (mul_nonneg hGgNonneg (by
                linarith))
    have hLogLe : Real.log (G g) ≤ G g := (Real.log_le_sub_one_of_pos (by linarith)).trans (by
        linarith)
    have hHtRLe : ht (residueValue O r') ≤ G g + G g * (G g * (G g * (1 + H₀))) + E := by
      rw [hrv]
      nlinarith [mul_le_mul_of_nonneg_left hSumHtLe hGgNonneg]
    have hconst' : (2 : ℝ) * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
      exact_mod_cast nested_growth_le_lift hClosure34 hlift g
    have hG3Nonneg : (0 : ℝ) ≤ g₃ := by positivity
    have hGTwoNonneg : (0 : ℝ) ≤ G (2 * g) := by positivity
    have hGThreeNonneg : (0 : ℝ) ≤ G g₃ := by positivity
    have key : 1 + H₃ + ht (residueValue O r') ≤ (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)
        := by
      rw [hKeyEq4]
      nlinarith [mul_nonneg hG3Nonneg hHZeroNonneg, mul_nonneg hG3Nonneg hE, mul_nonneg (mul_nonneg hG3Nonneg hGTwoNonneg) hE,
        mul_nonneg hGgNonneg hHZeroNonneg, mul_nonneg hGgNonneg hE, mul_nonneg (pow_nonneg hGgNonneg 3) hE]
    calc ht (residueValue O 𝓑.t) + ht (residueValue O y) ≤ 2 * G g₃ * (1 + H₃ + ht (residueValue O r')) := by linarith
      _ ≤ 2 * G g₃ * ((2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2 * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E) := by ring
      _ ≤ G' g * (1 + H₀ + E) := mul_le_mul_of_nonneg_right hconst' (by linarith)

end ArithmeticResults.Curves2
