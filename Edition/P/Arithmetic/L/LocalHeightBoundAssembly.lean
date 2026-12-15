/- Reading edition
Combines specialization product identities, polynomial closure in intermediate fields, and
self-referential linear inequality absorptions to assemble the main local height bound
statement for imported models.
-/

import P.Arithmetic.S.SpecializationHeightControl
import P.Arithmetic.D.DerivationTransferAndBlockDet
import P.Arithmetic.P.PlaceLogJacobianSumBounds
import P.Arithmetic.T.TranscendenceBaseAlgebraicity

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.LocalHeightBound

open PartialSpecialization

theorem val_prod_of_mem3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {ι : Type} (s : Finset ι)
    (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    (∏ i ∈ s, x i) ∈ z.A ∧ z.val (∏ i ∈ s, x i) = ∏ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [z.A.one_mem], by simp [val_one2 z]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨z.A.mul_mem (hx i) ih.1, by rw [mem_and_val_mul z (hx i) ih.1, ih.2]⟩

theorem aeval_mem {k K ι : Type} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    (g : ι → K) (hg : ∀ i, g i ∈ E) (h : MvPolynomial ι ℤ) : aeval g h ∈ E := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact E.intCast_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hg i)

theorem height_le_of_absorption {H FS scaleFactor10 X Sc heightSum3 logHeightSum L ε m M₁ hcLe2 C₁ C₂ cs s p d : ℝ} (hH : 0 ≤ H) (hSc : 0 ≤ Sc)
    (hLogSumNonneg9 : 0 ≤ heightSum3) (hSumNonneg36 : 0 ≤ logHeightSum) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hM : 0 ≤ M₁)
    (hcx : 0 ≤ hcLe2) (hcs : 0 ≤ cs) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h1 : H ≤ m * FS + C₁ * (d + Sc + logHeightSum)) (h2 : FS ≤ scaleFactor10 + 2 * heightSum3)
    (h3 : scaleFactor10 ≤ ε * X + C₂ * (1 + L)) (h4 : X ≤ M₁ * hcLe2 * (d + p * H + heightSum3))
    (h5 : Sc ≤ s * cs * (d + heightSum3)) (hκ : m * ε * M₁ * hcLe2 * p ≤ 1 / 2) :
    H ≤ 2 * (m * ε * M₁ * hcLe2 * (d + 1) + m * |C₂| + 2 * m + |C₁| * (d + s * cs * (d + 1) + 1)) *
      (1 + L + heightSum3 + logHeightSum) := by
  have e1 : C₁ * (d + Sc + logHeightSum) ≤ |C₁| * (d + Sc + logHeightSum) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : C₂ * (1 + L) ≤ |C₂| * (1 + L) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hMulLe70 : ε * X ≤ ε * (M₁ * hcLe2 * (d + p * H + heightSum3)) := mul_le_mul_of_nonneg_left h4 hε
  have hMulBound33 : m * FS ≤ m * (ε * (M₁ * hcLe2 * (d + p * H + heightSum3)) + |C₂| * (1 + L) + 2 * heightSum3) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have hAbsMul2 : |C₁| * Sc ≤ |C₁| * (s * cs * (d + heightSum3)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have hEpsLe : m * ε * M₁ * hcLe2 * p * H ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right hκ hH
  have hHLe : H ≤ 2 * (m * ε * M₁ * hcLe2 * (d + heightSum3) + m * |C₂| * (1 + L) + 2 * m * heightSum3 +
      |C₁| * (d + s * cs * (d + heightSum3) + logHeightSum)) := by linarith
  have hQ : 1 ≤ 1 + L + heightSum3 + logHeightSum := by linarith
  have hdLe : d ≤ d * (1 + L + heightSum3 + logHeightSum) := le_mul_of_one_le_right hd hQ
  have hdSumLe : d + heightSum3 ≤ (d + 1) * (1 + L + heightSum3 + logHeightSum) := by linarith
  have f1 : m * ε * M₁ * hcLe2 * (d + heightSum3) ≤ m * ε * M₁ * hcLe2 * ((d + 1) * (1 + L + heightSum3 + logHeightSum)) :=
    mul_le_mul_of_nonneg_left hdSumLe (by positivity)
  have f2 : m * |C₂| * (1 + L) ≤ m * |C₂| * (1 + L + heightSum3 + logHeightSum) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hZeroLe : 2 * m * heightSum3 ≤ 2 * m * (1 + L + heightSum3 + logHeightSum) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hCsLe : s * cs * (d + heightSum3) ≤ s * cs * ((d + 1) * (1 + L + heightSum3 + logHeightSum)) :=
    mul_le_mul_of_nonneg_left hdSumLe (by positivity)
  have hC1Le : |C₁| * (d + s * cs * (d + heightSum3) + logHeightSum) ≤
      |C₁| * ((d + s * cs * (d + 1) + 1) * (1 + L + heightSum3 + logHeightSum)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

theorem height_le_of_composed_bounds {h H Y heightSum3 logHeightSum L A C₃ p d : ℝ} (hY : Y ≤ p * H + heightSum3)
    (hH : H ≤ 2 * A * (1 + L + heightSum3 + logHeightSum)) (hh : h ≤ C₃ * (d + Y)) (hSumHeightNonneg3 : 0 ≤ Y) (hp : 0 ≤ p)
    (hd : 0 ≤ d) (hLogSumNonneg9 : 0 ≤ heightSum3) (hSumNonneg36 : 0 ≤ logHeightSum) (hL : 0 ≤ L) :
    h ≤ |C₃| * (d + 2 * p * A + 1) * (1 + L + heightSum3 + logHeightSum) := by
  have hQ : 1 ≤ 1 + L + heightSum3 + logHeightSum := by linarith
  have e1 : C₃ * (d + Y) ≤ |C₃| * (d + Y) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : p * H ≤ p * (2 * A * (1 + L + heightSum3 + logHeightSum)) := mul_le_mul_of_nonneg_left hH hp
  have hMulLe70 : d ≤ d * (1 + L + heightSum3 + logHeightSum) := le_mul_of_one_le_right hd hQ
  have hMulBound33 : d + Y ≤ (d + 2 * p * A + 1) * (1 + L + heightSum3 + logHeightSum) := by linarith
  have hAbsMul2 : |C₃| * (d + Y) ≤ |C₃| * ((d + 2 * p * A + 1) * (1 + L + heightSum3 + logHeightSum)) :=
    mul_le_mul_of_nonneg_left hMulBound33 (abs_nonneg _)
  linarith

end ArithmeticCore.ImportedLogarithmicSpecialAck.LocalHeightBound

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open LocalHeightBound PartialSpecialization

theorem local_height_bound_statement : SpecializationHeightBoundOfFrames := by
  classical
  intro frames hFrameInput hAuxInput hHeight k K _ _ _ _ Y Δ p m r τ f t hk ht hΔ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨hNonzero, hg⟩ := ne_zero_and_algebraic_independent_ratios Δ hΔ
  obtain ⟨hτ, hFinBound2, -⟩ := hFrameInput k K Y Δ p m τ f hΔ
  obtain ⟨D, r', u, G₁, hJacobianMem2, S, C₁, hD, hu, hGenMem, hRest⟩ := hAuxInput k K Y Δ p m τ f hΔ
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  set infinityParam : Fin r → K := fun l => algebraMap k K (t l) with weightedDegreeBudget
  set gt : Fin p ⊕ Fin r → K :=
    Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)
  have hfE : ∀ i, f i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have hAlgebraMapMem : ∀ a : k, algebraMap k K a ∈ E := fun a => E.algebraMap_mem a
  have hParamNeZero : ∀ l, infinityParam l ≠ 0 := fun l => (map_ne_zero _).mpr (ht.1.ne_zero l)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases hNonzero (fun l hl => ?_) i
    exact hg.ne_zero l (by simp [hl])
  obtain ⟨P, ι, t₀, ext, hSurj, hSpec, ht₀, hRepr⟩ := exists_jointly_surjective_system hk t ht τ f hτ hFinBound2 hfne D hD
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => (hu β).1 (by
    unfold logJacobian4
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])
  have hmem : ∀ β i, ∃ y, ι y = u β i :=
    fun β i => RingHom.mem_range.mp (hSurj _ (hGenMem _ ((hu β).2 i)))
  choose hRep11 hEval60 using hmem
  have hProdEq : ∀ β, ι (P.logJacobian2 (ext (hRep11 β))) * ∏ l, infinityParam l = logJacobian4 D (u β) := fun β => by
    have e : (fun i => ι (hRep11 β i)) = u β := funext (hEval60 β)
    have := (hRepr (hRep11 β)).2.2
    rwa [e] at this
  have hExtNeZero : ∀ β j, ext (hRep11 β) j ≠ 0 := by
    intro β j h
    rcases (hRepr (hRep11 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
    · exact hu0 β i (by rw [← hEval60, hi, h, map_zero])
    · exact hParamNeZero l (by rw [weightedDegreeBudget]; dsimp only; rw [← ht₀, hl, h, map_zero])
  have hJacNeZero : ∀ β, P.logJacobian2 (ext (hRep11 β)) ≠ 0 :=
    fun β h => (hu β).1 (by rw [← hProdEq β, h, map_zero, zero_mul])
  obtain ⟨h₁, hParamHeight, -, hS⟩ := hHeight K (Fin r) infinityParam (S.image (algebraMap k K)) (by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    exact is_algebraic_map_of_trans_basis t ht c)
  have halg : ∀ y ∈ E, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range gt)) y :=
    fun y hy => is_algebraic_over_ratios_and_base_basis t ht τ f hτ hFinBound2 hg hy
  obtain ⟨h₂, hGtHeight, -, hX⟩ :=
    hHeight K (Fin p ⊕ Fin r) gt (Finset.univ.image fun i => ι (P.x i)) (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact halg _ (hSpec _))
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
  obtain ⟨baseFinset, hGE, m₁, m₂, m₃, m₄, hMapMem, hCompare, hSubringMem, hJacobianMem, hGenMem2, hNonzero2, hAuxSpec, m₁₂, hMaxBound, hImageMem⟩ :
      ∃ G : Finset K, (∀ a ∈ G, a ∈ E) ∧ (∀ i, f i / f 0 ∈ G) ∧ (∀ i, f i ∈ G) ∧ (f 0)⁻¹ ∈ G ∧
        hJacobianMem2 ⊆ G ∧ (∀ β i, (u β i)⁻¹ ∈ G) ∧ (∀ β, logJacobian4 D (u β) ∈ G) ∧
        (∀ β, (logJacobian4 D (u β))⁻¹ ∈ G) ∧ (∀ β, ι (P.logJacobian2 (ext (hRep11 β))) ∈ G) ∧
        (∀ l, infinityParam l ∈ G) ∧ (∀ l, (infinityParam l)⁻¹ ∈ G) ∧ (∀ c ∈ S, algebraMap k K c ∈ G) ∧
        ((aeval infinityParam h₁)⁻¹ ∈ G ∧ (aeval gt h₂)⁻¹ ∈ G) ∧ (∀ i, ι (P.x i) ∈ G) ∧
        ∀ g ∈ G₂, ι g ∈ G := by
    let U : Finset K := Finset.univ.image (fun i => f i / f 0) ∪ Finset.univ.image f ∪
      {(f 0)⁻¹} ∪ hJacobianMem2 ∪ (Finset.univ.image fun βi : Fin r' × Fin p => (u βi.1 βi.2)⁻¹) ∪
      (Finset.univ.image fun β => logJacobian4 D (u β)) ∪
      (Finset.univ.image fun β => (logJacobian4 D (u β))⁻¹) ∪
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
    · exact hGenMem _ ha
    · exact E.inv_mem (hGenMem _ ((hu _).2 _))
    · rw [← hProdEq]; exact E.mul_mem (hSpec _) (E.prod_mem fun l _ => hAlgebraMapMem _)
    · rw [← hProdEq]; exact E.inv_mem (E.mul_mem (hSpec _) (E.prod_mem fun l _ => hAlgebraMapMem _))
    · exact hSpec _
    · exact hAlgebraMapMem _
    · exact E.inv_mem (hAlgebraMapMem _)
    · exact hAlgebraMapMem _
    · exact E.inv_mem (aeval_mem E infinityParam (fun l => hAlgebraMapMem _) h₁)
    · exact E.inv_mem (aeval_mem E gt hGtMem h₂)
    · exact hSpec _
    · exact hSpec _
  obtain ⟨h₃, C₃, -, hfin⟩ := hHeight K (Fin p ⊕ Fin r) gt baseFinset fun a ha => halg a (hGE a ha)
  refine ⟨G₁, insert (aeval gt h₃)⁻¹ baseFinset, fun i => Finset.mem_insert_of_mem (m₁ i), fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨|C₃| * (d + 2 * p * (m * ε * (P.M + 1) * |hGtHeight| * (d + 1) + m * |C₂| + 2 * m +
    |C₁| * (d + S.card * |hParamHeight| * (d + 1) + 1)) + 1), fun F _ _ z T hd hdNonneg hG₀ hq hValid a ha => ?_⟩
  have hA : ∀ a ∈ baseFinset, a ∈ z.A := fun a h => hG₀ a (Finset.mem_insert_of_mem h)
  have hInvMem : (aeval gt h₃)⁻¹ ∈ z.A := hG₀ _ (Finset.mem_insert_self _ _)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA _ (m₂ i)
  have hInvF0Mem : (f 0)⁻¹ ∈ z.A := hA _ m₃
  have htA : ∀ l, infinityParam l ∈ z.A := fun l => hA _ (hGenMem2 l)
  have hInvParamMem : ∀ l, (infinityParam l)⁻¹ ∈ z.A := fun l => hA _ (hNonzero2 l)
  have hGtMemA : ∀ i, gt i ∈ z.A := by
    rintro (l | l)
    · exact hA _ (m₁ l.succ)
    · exact htA l
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  obtain ⟨a', b', hH⟩ := hRest F z T hdNonneg (fun a h => hA a (m₄ h)) hValid
  have hJacMemA : ∀ β, ι (P.logJacobian2 (ext (hRep11 β))) ∈ z.A := fun β => hA _ (hJacobianMem β)
  have hEstimate := place_log_jacobian_sum_le_add_heights (fun β => z.val (logJacobian4 D (u β)))
    (fun β => z.val (ι (P.logJacobian2 (ext (hRep11 β))))) (fun β i => z.val (u β i))
    (fun β j => z.val (ι (ext (hRep11 β) j))) (fun l => z.val (infinityParam l))
    (fun l => val_ne_zero_of_inv_mem z (hParamNeZero l) (htA l) (hInvParamMem l))
    (fun β => val_ne_zero_of_inv_mem z (hu β).1 (hA _ (hCompare β)) (hA _ (hSubringMem β)))
    (fun β i => val_ne_zero_of_inv_mem z (hu0 β i) (hA _ (m₄ ((hu β).2 i))) (hA _ (hMapMem β i)))
    (fun β => by
      rw [← hProdEq β, mem_and_val_mul z (hJacMemA β) (val_prod_of_mem3 z Finset.univ infinityParam htA).1,
        (val_prod_of_mem3 z Finset.univ infinityParam htA).2])
    (fun β j => by
      rcases (hRepr (hRep11 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨i, by rw [← hEval60, hi]⟩
      · exact Or.inr ⟨l, by rw [← hl, ht₀]⟩) a' b'
  have hHeightBound := hC₂ F hd (pull ι z) (fun g hg => show ι g ∈ z.A from hA _ (hImageMem g hg))
    (fun q => by change ι (q : P.K) ∈ z.A; rw [map_ratCast]; exact hq q) a' b'
  simp only [pull_val] at hHeightBound
  have hMulInv : z.val (f 0) * z.val (f 0)⁻¹ = 1 := by
    rw [← mem_and_val_mul z (hfA 0) hInvF0Mem, mul_inv_cancel₀ hNonzero, val_one2]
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
  set heightSum3 := ∑ l, logHeight₁ (z.val (infinityParam l))
  have hY : ∑ i, logHeight₁ (z.val (gt i)) ≤ p * H + heightSum3 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ ∑ _l : Fin p, H :=
      Finset.sum_le_sum fun l _ => hgh l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact add_le_add h1 le_rfl
  have hSumHeightNonneg3 : 0 ≤ ∑ i, logHeight₁ (z.val (gt i)) :=
    Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hLogSumNonneg9 : 0 ≤ heightSum3 := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hLogHeightLe : logHeight (fun i => z.val (ι (P.x i))) ≤ (P.M + 1) * |hGtHeight| * (d + p * H + heightSum3) := by
    refine (log_height_le_sum_log_height_one3 _).trans ?_
    have hi : ∀ i, logHeight₁ (z.val (ι (P.x i))) ≤ |hGtHeight| * (d + p * H + heightSum3) := fun i => by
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
  have hSumHeightLe : ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ S.card * |hParamHeight| * (d + heightSum3) := by
    have hi : ∀ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ |hParamHeight| * (d + heightSum3) := fun c hc => by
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
  have habs := height_le_of_absorption (logHeight_nonneg _) (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) hLogSumNonneg9
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) hLogDiscNonneg hε.le (Nat.cast_nonneg m)
    (by positivity) (abs_nonneg hGtHeight) (abs_nonneg hParamHeight) (Nat.cast_nonneg _) (Nat.cast_nonneg d) hH hEstimate
    hHeightBound hLogHeightLe hSumHeightLe hκ
  have hFinBound2 := hfin F z hGtMemA hInvMem a (Finset.mem_insert.mp ha) (hG₀ a ha)
  rw [hdR] at hFinBound2
  have := height_le_of_composed_bounds hY habs hFinBound2 hSumHeightNonneg3 (Nat.cast_nonneg p) (Nat.cast_nonneg d) hLogSumNonneg9
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) hLogDiscNonneg
  convert this using 1

end ArithmeticCore.ImportedLogarithmicSpecialAck
