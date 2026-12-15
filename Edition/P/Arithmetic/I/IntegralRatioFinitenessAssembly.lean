/- Reading edition
Combines nonvanishing of the base coefficient for independent regular powers,
nonnegativity of the logarithmic discriminant, and auxiliary finiteness steps to establish
the integral ratio finiteness step for weighted equation systems.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.S.SpecializationComposition
import P.Arithmetic.V.ValuativeIntegralityTransfer
import P.Arithmetic.F.FinitelyGeneratedTranscendenceBases

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.IntegralRatioFiniteness

theorem head_ne_zero_of_independent_powers {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ImportedModel k K} {Δ : WeightedEquationSystem Y} {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (h : Δ.HasIndependentRegularPowers m τ f) : f 0 ≠ 0 := by
  intro h0
  exact h.2.1.1 (by simp [power2, h0])

theorem log_abs_discr_nonneg50 (E : Type) [Field E] [NumberField E] : 0 ≤ Real.log |(discr E : ℝ)| := by
  apply Real.log_nonneg
  have := discr_ne_zero E
  exact_mod_cast Int.one_le_abs this

end ArithmeticCore.ImportedLogarithmicSpecialAck.IntegralRatioFiniteness

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open IntegralRatioFiniteness FinitePlaceCertificateBound

theorem integral_ratio_finiteness_step : IntegralRatioFinitenessStep := by
  intro hBase hGenerators alg rel bounded_height_finiteness k K _ _ _ _ Y Δ p m e τ f q c hk hFiberSum hc hq
  classical
  have hFZeroNeZero : f 0 ≠ 0 := head_ne_zero_of_independent_powers hFiberSum
  obtain ⟨r, t, ht⟩ := exists_fin_trans_basis_of_fg hk
  obtain ⟨groundRelation, paramSpace, hGNonneg, hrel⟩ := rel k K Y Δ p m r τ f t hk ht hFiberSum
  let testSet : Finset K := groundRelation ∪ groundRelation.image (·⁻¹) ∪ paramSpace ∪ Finset.univ.image (fun i => (Y.x i)⁻¹)
  obtain ⟨specializations, g1, hSpecFinite, hGSpec9, hPoint⟩ := hGenerators k K Y testSet
  refine ⟨specializations * q 0, g1 + e, hSpecFinite.mul (hq 0).1, ?_, ?_⟩
  · rw [map_mul, (hq 0).2]
    exact mul_ne_zero hGSpec9 (mul_ne_zero hc hFZeroNeZero)
  intro F _ _ T hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hKF := fg_over_rat_of_tower hk hF
  obtain ⟨r', t', ht'⟩ := exists_fin_trans_basis_of_fg hKF
  obtain ⟨h, hHSpec, hHBound, hA⟩ := alg F (Fin r') t' (T ∪ Finset.univ.image (fun i => algebraMap k F (t i)))
    (fun a _ => is_algebraic_adjoin_transcendence_basis ht' a)
  choose relConst hRelSpec3 using hrel
  let B : ℕ → ℝ := fun d => max hHSpec 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (relConst d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ paramSpace} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := bounded_height_finiteness F ι r' t' C hKF ht'
  have hRatioMem : ∀ i : Fin p, f i.succ / f 0 ∈ paramSpace := fun i => hGNonneg i.succ
  refine (hfin.image (fun σ i => σ (Sum.inl ⟨f i.succ / f 0, hRatioMem i⟩))).subset ?_
  rintro v ⟨y, hyp, hyEq, hPlacement, hYSpec⟩
  rw [map_mul] at hyEq
  have hAevalNeZero : aeval y specializations ≠ 0 := left_ne_zero_of_mul hyEq
  have hQEvalNeZero : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul hyEq
  obtain ⟨s, hSSpec, hsk, hsx⟩ := hPoint F y hyp hAevalNeZero
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply hyp.1
    funext i
    rw [(hsx i).2, h0, zero_mul, Pi.zero_apply]
  have hGroundUnits : ∀ a ∈ groundRelation, a ∈ s.A ∧ a⁻¹ ∈ s.A := fun a ha =>
    ⟨hSSpec a (by simp [testSet, ha]), hSSpec _ (by
      simp only [testSet, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))⟩
  have hGSubsetA : ∀ a ∈ paramSpace, a ∈ s.A := fun a ha => hSSpec a (by simp [testSet, ha])
  have hInvMem : ∀ i, (Y.x i)⁻¹ ∈ s.A := fun i => hSSpec _ (by simp [testSet])
  have hAevalQ : ∀ j, aeval y (q j) = y 0 ^ e * s.val (c * f j) := fun j => by
    rw [← (hq j).2]
    exact (homogeneous_aeval_mem_and_val s hsk Y.x y hsx (hq j).1).2
  have hCfMem : ∀ j, c * f j ∈ s.A := fun j => by
    rw [← (hq j).2]
    exact (homogeneous_aeval_mem_and_val s hsk Y.x y hsx (hq j).1).1
  let σ : ι → F := fun
    | Sum.inl a => s.val a.1
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => algebraMap k F (t i)
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro E _ _ π hπ hPiSpec hPiMem i
    have hL := log_abs_discr_nonneg50 E
    set L := Real.log |(discr E : ℝ)|
    set d := finrank ℚ E
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := hPiMem (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ hHSpec * (d + H) → X ≤ B d * (1 + L + H) := by
      intro X hX
      have h1 : hHSpec * (d + H) ≤ max hHSpec 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + L + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right hHSpec 0)
      calc X ≤ max hHSpec 0 * (d + H) := hX.trans h1
        _ ≤ max hHSpec 0 * ((d + 1) * (1 + L + H)) := h3
        _ = B d * (1 + L + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image (fun i => algebraMap k F (t i)), a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + L + H) := fun a ha hASpec =>
      hB _ (hA E π hPiSpec hinv a (Set.mem_insert_of_mem _ ha) hASpec)
    have hBC : B d * (1 + L + H) ≤ C d * (1 + L + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have hTMem : ∀ c ∈ T, c ∈ π.A := fun c hc => hPiMem (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := hRelSpec3 d E (comp π s) (T.image π.val) rfl
        (fun a ha => mem_comp_or_inv_mem_zero hπ (hGroundUnits a ha).1 (hGroundUnits a ha).2)
        (fun a ha => mem_comp_iff.2 ⟨hGSubsetA a ha, hPiMem (Sum.inl ⟨a, ha⟩)⟩) (ratCast_mem_comp hπ hsk)
        (fun w hw => place_bound_of_valuatively_integral hBase Δ s hπ y T hsk hsx hy0 hInvMem hTMem hPlacement w
          (fun c hc => hw _ (Finset.mem_image_of_mem _ hc))) a ha
      simp only [comp_val, hsk] at key
      have hS1 : ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) ≤ r * (B d * (1 + L + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (algebraMap k F (t i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (hPiMem (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + L + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (hTMem c hc)
        simpa using this
      have hW : 1 + L ≤ 1 + L + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + L + H) := by nlinarith
      have hS : 0 ≤ 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val a)) ≤ relConst d * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (relConst d) 0 * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (relConst d) 0 * ((1 + (r + T.card) * B d) * (1 + L + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (relConst d) 0 * (1 + (r + T.card) * B d) * (1 + L + H) := by ring
        _ ≤ C d * (1 + L + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (hPiMem (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (hPiMem (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA E π hPiSpec hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · funext i
    have h1 := hYSpec i
    rw [hAevalQ, hAevalQ] at h1
    have hmem : f i.succ / f 0 ∈ s.A := hGSubsetA _ (hRatioMem i)
    have h2 : c * f i.succ = c * f 0 * (f i.succ / f 0) := by field_simp
    rw [h2, mem_and_val_mul s (hCfMem 0) hmem] at h1
    have hProdNeZero : y 0 ^ e * s.val (c * f 0) ≠ 0 := by
      rw [← hAevalQ]
      exact hQEvalNeZero
    exact mul_right_cancel₀ hProdNeZero (by rw [h1]; ring)

end ArithmeticCore.ImportedLogarithmicSpecialAck
