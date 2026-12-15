/- Reading edition
Establishes a specialization height bound for logarithmic frames and proves transitivity
of algebraicity across intermediate fields with possibly different base fields.
-/

import P.Arithmetic.H.HeightBoundStatements
import P.Arithmetic.H.HeightAndFinitenessConclusions

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height
open ArithmeticCore.ImportedLogarithmicSpecialAck.LocalHeightBound ArithmeticCore.ImportedLogarithmicSpecialAck.PartialSpecialization

namespace ArithmeticCore.PluriformRegularity

theorem isAlgebraic_of_isAlgebraic_over {k k' K : Type} [Field k] [Field k'] [Field K] [Algebra k K] [Algebra k' K]
    (A : IntermediateField k K) (B : IntermediateField k' K) (h : ∀ y ∈ A, IsAlgebraic B y) {a : K}
    (ha : IsAlgebraic A a) : IsAlgebraic B a := by
  let φ : A →+* algebraicClosure B K := A.val.toRingHom.codRestrict _ fun y => mem_algebraicClosure_iff.2 (h y y.2)
  have h₁ : IsAlgebraic (algebraicClosure B K) a :=
    ha.ringHom_of_comp_eq φ (RingHom.id K) φ.injective (by ext; rfl)
  exact h₁.restrictScalars B

theorem specialization_height_bound3 : SpecializationHeightBound3 := by
  classical
  intro k K _ _ _ _ p m r r' τ f t D u S T₀ hk ht hτ hSpec hg hFinBound2 hD hu' hT₀
  have frames := ImportedLogarithmicSpecialAck.frames_of_log_jacobian_bounds
  have hTail := ImportedLogarithmicSpecialAck.algebraic_specialization_height_bound
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨coeffSet, hu, hCoeffSet⟩ : ∃ coeffSet : Finset K, (∀ β, ImportedLogarithmicSpecialAck.logJacobian4 D (u β) ≠ 0 ∧ ∀ i, u β i ∈ coeffSet) ∧
      ∀ a ∈ coeffSet, a ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) :=
    ⟨Finset.univ.image fun βi : Fin r' × Fin p => u βi.1 βi.2,
      fun β => ⟨(hu' β).1, fun i => Finset.mem_image.2 ⟨(β, i), Finset.mem_univ _, rfl⟩⟩, fun a ha => by
        obtain ⟨βi, -, rfl⟩ := Finset.mem_image.1 ha
        exact (hu' _).2 _⟩
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  set infinityParam : Fin r → K := fun l => algebraMap k K (t l) with weightedDegreeBudget
  set gt : Fin p ⊕ Fin r → K :=
    Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)
  have hfE : ∀ i, f i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have hAlgebraMapMem : ∀ a : k, algebraMap k K a ∈ E := fun a => E.algebraMap_mem a
  have hParamNeZero : ∀ l, infinityParam l ≠ 0 := fun l => (map_ne_zero _).mpr (ht.1.ne_zero l)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases hSpec (fun l hl => ?_) i
    exact hg.ne_zero l (by simp [hl])
  obtain ⟨P, ι, t₀, ext, hSurj, hSpec2, ht₀, hRepr⟩ := exists_jointly_surjective_system hk t ht τ f hτ hFinBound2 hfne D hD
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => (hu β).1 (by
    unfold ImportedLogarithmicSpecialAck.logJacobian4
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])
  have hmem : ∀ β i, ∃ y, ι y = u β i :=
    fun β i => RingHom.mem_range.mp (hSurj _ (hCoeffSet _ ((hu β).2 i)))
  choose hRep11 hEval60 using hmem
  have hJacEq : ∀ β, ι (P.logJacobian2 (ext (hRep11 β))) * ∏ l, infinityParam l = ImportedLogarithmicSpecialAck.logJacobian4 D (u β) := fun β => by
    have e : (fun i => ι (hRep11 β i)) = u β := funext (hEval60 β)
    have := (hRepr (hRep11 β)).2.2
    rwa [e] at this
  have hExtNeZero : ∀ β j, ext (hRep11 β) j ≠ 0 := by
    intro β j h
    rcases (hRepr (hRep11 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
    · exact hu0 β i (by rw [← hEval60, hi, h, map_zero])
    · exact hParamNeZero l (by rw [weightedDegreeBudget]; dsimp only; rw [← ht₀, hl, h, map_zero])
  have hJacNeZero : ∀ β, P.logJacobian2 (ext (hRep11 β)) ≠ 0 :=
    fun β h => (hu β).1 (by rw [← hJacEq β, h, map_zero, zero_mul])
  obtain ⟨h₁, hParamHeight, -, hS⟩ := hTail K (Fin r) infinityParam (S.image (algebraMap k K)) (by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    exact is_algebraic_map_of_trans_basis t ht c)
  have halg : ∀ y ∈ E, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range gt)) y :=
    fun y hy => is_algebraic_over_ratios_and_base_basis t ht τ f hτ hFinBound2 hg hy
  obtain ⟨h₂, hGtHeight, -, hX⟩ :=
    hTail K (Fin p ⊕ Fin r) gt (Finset.univ.image fun i => ι (P.x i)) (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact halg _ (hSpec2 _))
  set ε : ℝ := 1 / (2 * (m * (P.M + 1) * |hGtHeight| * p + 1)) with hEpsEq3
  have hε : 0 < ε := by positivity
  have hκ : m * ε * (P.M + 1) * |hGtHeight| * p ≤ 1 / 2 := by
    have e : m * ε * (P.M + 1) * |hGtHeight| * p =
        (m * (P.M + 1) * |hGtHeight| * p) / (2 * (m * (P.M + 1) * |hGtHeight| * p + 1)) := by
      rw [hEpsEq3]
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r') (fun β => ext (hRep11 β)) hExtNeZero hJacNeZero ε hε
  have hGtMem : ∀ i, gt i ∈ E := by
    rintro (l | l)
    · exact E.div_mem (hfE _) (hfE _)
    · exact hAlgebraMapMem _
  obtain ⟨baseFinset, hGE, m₁, m₂, m₃, m₄, hMapMem, hCompare, hSubringMem, hJacobianMem, hGenMem, hNonzero, hAuxSpec, m₁₂, hMaxBound, hImageMem⟩ :
      ∃ G : Finset K, (∀ a ∈ G, a ∈ E) ∧ (∀ i, f i / f 0 ∈ G) ∧ (∀ i, f i ∈ G) ∧ (f 0)⁻¹ ∈ G ∧
        coeffSet ⊆ G ∧ (∀ β i, (u β i)⁻¹ ∈ G) ∧ (∀ β, ImportedLogarithmicSpecialAck.logJacobian4 D (u β) ∈ G) ∧
        (∀ β, (ImportedLogarithmicSpecialAck.logJacobian4 D (u β))⁻¹ ∈ G) ∧ (∀ β, ι (P.logJacobian2 (ext (hRep11 β))) ∈ G) ∧
        (∀ l, infinityParam l ∈ G) ∧ (∀ l, (infinityParam l)⁻¹ ∈ G) ∧ (∀ c ∈ S, algebraMap k K c ∈ G) ∧
        ((aeval infinityParam h₁)⁻¹ ∈ G ∧ (aeval gt h₂)⁻¹ ∈ G) ∧ (∀ i, ι (P.x i) ∈ G) ∧
        ∀ g ∈ G₂, ι g ∈ G := by
    let U : Finset K := Finset.univ.image (fun i => f i / f 0) ∪ Finset.univ.image f ∪
      {(f 0)⁻¹} ∪ coeffSet ∪ (Finset.univ.image fun βi : Fin r' × Fin p => (u βi.1 βi.2)⁻¹) ∪
      (Finset.univ.image fun β => ImportedLogarithmicSpecialAck.logJacobian4 D (u β)) ∪
      (Finset.univ.image fun β => (ImportedLogarithmicSpecialAck.logJacobian4 D (u β))⁻¹) ∪
      (Finset.univ.image fun β => ι (P.logJacobian2 (ext (hRep11 β)))) ∪ Finset.univ.image infinityParam ∪
      (Finset.univ.image fun l => (infinityParam l)⁻¹) ∪ S.image (algebraMap k K) ∪
      {(aeval infinityParam h₁)⁻¹, (aeval gt h₂)⁻¹} ∪ (Finset.univ.image fun i => ι (P.x i)) ∪ G₂.image ι
    refine ⟨U, ?_⟩
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun i => by simp, fun i => by simp, by simp, fun x hx => by simp [hx],
      fun β i => ?_, fun β => by simp, fun β => by simp, fun β => by simp, fun l => by simp,
      fun l => by simp, fun c hc => ?_, by simp, fun i => by simp, fun g hg => ?_⟩
    rotate_left
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inr ⟨(β, i), rfl⟩
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨c, hc, rfl⟩
    · exact Or.inr ⟨g, hg, rfl⟩
    intro a ha
    simp only [or_assoc] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | ha | ⟨βi, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ |
      ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, -, rfl⟩ | rfl | rfl | ⟨i, rfl⟩ | ⟨y, -, rfl⟩
    · exact E.div_mem (hfE _) (hfE _)
    · exact hfE _
    · exact E.inv_mem (hfE _)
    · exact hCoeffSet _ ha
    · exact E.inv_mem (hCoeffSet _ ((hu _).2 _))
    · rw [← hJacEq]; exact E.mul_mem (hSpec2 _) (E.prod_mem fun l _ => hAlgebraMapMem _)
    · rw [← hJacEq]; exact E.inv_mem (E.mul_mem (hSpec2 _) (E.prod_mem fun l _ => hAlgebraMapMem _))
    · exact hSpec2 _
    · exact hAlgebraMapMem _
    · exact E.inv_mem (hAlgebraMapMem _)
    · exact hAlgebraMapMem _
    · exact E.inv_mem (aeval_mem E infinityParam (fun l => hAlgebraMapMem _) h₁)
    · exact E.inv_mem (aeval_mem E gt hGtMem h₂)
    · exact hSpec2 _
    · exact hSpec2 _
  have hAdjoinLe7 : IntermediateField.adjoin k (Set.range τ) ≤ E := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  obtain ⟨h₃, C₃, -, hfin⟩ := hTail K (Fin p ⊕ Fin r) gt (baseFinset ∪ T₀) fun a ha =>
    (Finset.mem_union.1 ha).elim (fun h => halg a (hGE a h)) fun h =>
      isAlgebraic_of_isAlgebraic_over _ _ (fun y hy => halg y (hAdjoinLe7 hy)) (hT₀ a h)
  refine ⟨insert (aeval gt h₃)⁻¹ (baseFinset ∪ T₀), fun a ha => Finset.mem_insert_of_mem (Finset.mem_union_right _ ha),
    fun a ha => ?_, fun C₁ d => ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact Or.inr (E.inv_mem (aeval_mem E gt hGtMem h₃))
    · exact (Finset.mem_union.1 ha).elim (fun h => Or.inr (hGE a h)) Or.inl
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨|C₃| * (d + 2 * p * (m * ε * (P.M + 1) * |hGtHeight| * (d + 1) + m * |C₂| + 2 * m +
    |C₁| * (d + S.card * |hParamHeight| * (d + 1) + 1)) + 1), fun F _ _ z B hd hB hG₀ hq hBound a ha => ?_⟩
  have hA : ∀ a ∈ baseFinset, a ∈ z.A := fun a h => hG₀ a (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hInvMem : (aeval gt h₃)⁻¹ ∈ z.A := hG₀ _ (Finset.mem_insert_self _ _)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA _ (m₂ i)
  have hInvF0Mem : (f 0)⁻¹ ∈ z.A := hA _ m₃
  have htA : ∀ l, infinityParam l ∈ z.A := fun l => hA _ (hGenMem l)
  have hInvParamMem : ∀ l, (infinityParam l)⁻¹ ∈ z.A := fun l => hA _ (hNonzero l)
  have hGtMemA : ∀ i, gt i ∈ z.A := by
    rintro (l | l)
    · exact hA _ (m₁ l.succ)
    · exact htA l
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  obtain ⟨a', b', hH⟩ := hBound
  have hJacMemA : ∀ β, ι (P.logJacobian2 (ext (hRep11 β))) ∈ z.A := fun β => hA _ (hJacobianMem β)
  have hHeightBound := place_log_jacobian_sum_le_add_heights (fun β => z.val (ImportedLogarithmicSpecialAck.logJacobian4 D (u β)))
    (fun β => z.val (ι (P.logJacobian2 (ext (hRep11 β))))) (fun β i => z.val (u β i))
    (fun β j => z.val (ι (ext (hRep11 β) j))) (fun l => z.val (infinityParam l))
    (fun l => val_ne_zero_of_inv_mem z (hParamNeZero l) (htA l) (hInvParamMem l))
    (fun β => val_ne_zero_of_inv_mem z (hu β).1 (hA _ (hCompare β)) (hA _ (hSubringMem β)))
    (fun β i => val_ne_zero_of_inv_mem z (hu0 β i) (hA _ (m₄ ((hu β).2 i))) (hA _ (hMapMem β i)))
    (fun β => by
      rw [← hJacEq β, mem_and_val_mul z (hJacMemA β) (val_prod_of_mem3 z Finset.univ infinityParam htA).1,
        (val_prod_of_mem3 z Finset.univ infinityParam htA).2])
    (fun β j => by
      rcases (hRepr (hRep11 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨i, by rw [← hEval60, hi]⟩
      · exact Or.inr ⟨l, by rw [← hl, ht₀]⟩) a' b'
  have hHeightBound2 := hC₂ F hd (pull ι z) (fun g hg => show ι g ∈ z.A from hA _ (hImageMem g hg))
    (fun q => by change ι (q : P.K) ∈ z.A; rw [map_ratCast]; exact hq q) a' b'
  simp only [pull_val] at hHeightBound2
  have hMulInv : z.val (f 0) * z.val (f 0)⁻¹ = 1 := by
    rw [← mem_and_val_mul z (hfA 0) hInvF0Mem, mul_inv_cancel₀ hSpec, val_one2]
  set H := logHeight fun i => z.val (f i)
  have hgh : ∀ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ H := fun l => by
    have hDivEq : z.val (f l.succ / f 0) = z.val (f l.succ) / z.val (f 0) := by
      rw [div_eq_mul_inv, mem_and_val_mul z (hfA _) hInvF0Mem, eq_div_iff (left_ne_zero_of_mul_eq_one hMulInv),
        mul_assoc, mul_comm (z.val (f 0)⁻¹), hMulInv, mul_one]
    rw [hDivEq, logHeight₁_div_eq_logHeight]
    have : ![z.val (f l.succ), z.val (f 0)] = (fun i => z.val (f i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  set tailSum := ∑ l, logHeight₁ (z.val (infinityParam l))
  have hY : ∑ i, logHeight₁ (z.val (gt i)) ≤ p * H + tailSum := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ ∑ _l : Fin p, H :=
      Finset.sum_le_sum fun l _ => hgh l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact add_le_add h1 le_rfl
  have hSumNonneg : 0 ≤ ∑ i, logHeight₁ (z.val (gt i)) :=
    Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hTailNonneg : 0 ≤ tailSum := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hLogHeightLe : logHeight (fun i => z.val (ι (P.x i))) ≤ (P.M + 1) * |hGtHeight| * (d + p * H + tailSum) := by
    refine (log_height_le_sum_log_height_one3 _).trans ?_
    have hi : ∀ i, logHeight₁ (z.val (ι (P.x i))) ≤ |hGtHeight| * (d + p * H + tailSum) := fun i => by
      have := hX F z hGtMemA (hA _ m₁₂.2) (ι (P.x i))
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        (hA _ (hMaxBound i))
      rw [hdR] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hSumHeightLe : ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ S.card * |hParamHeight| * (d + tailSum) := by
    have hi : ∀ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ |hParamHeight| * (d + tailSum) := fun c hc => by
      have := hS F z htA (hA _ m₁₂.1) (algebraMap k K c)
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc)))
        (hA _ (hAuxSpec c hc))
      rw [hdR] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hLogDiscNonneg : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  rw [hdR] at hH
  have habs := height_le_of_absorption (logHeight_nonneg _) (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) hTailNonneg
    hB hLogDiscNonneg hε.le (Nat.cast_nonneg m)
    (by positivity) (abs_nonneg hGtHeight) (abs_nonneg hParamHeight) (Nat.cast_nonneg _) (Nat.cast_nonneg d) hH hHeightBound
    hHeightBound2 hLogHeightLe hSumHeightLe hκ
  have hFinBound2 := hfin F z hGtMemA hInvMem a (by simpa using ha) (hG₀ a ha)
  rw [hdR] at hFinBound2
  have := height_le_of_composed_bounds hY habs hFinBound2 hSumNonneg (Nat.cast_nonneg p) (Nat.cast_nonneg d) hTailNonneg hB hLogDiscNonneg
  convert this using 1

end ArithmeticCore.PluriformRegularity
