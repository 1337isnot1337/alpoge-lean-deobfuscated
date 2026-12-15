/- Reading edition
Shows certain functionals on finitely supported adeles are computed as sums of local
residue pairings, by testing them on adeles concentrated at a single place.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem mem_adeles_of_finite_support (S : Finset (Place5 k F)) (α : Place5 k F → F)
    (hα : ∀ P ∉ S, α P = 0) : α ∈ repartitionSpace k F := by
  apply Submodule.subset_span
  refine (S.finite_toSet).subset fun P hP => ?_
  by_contra hS
  exact hP (by rw [hα P hS]; exact P.upperTail_zero2 0)

private theorem upperTail_of_mem_adele_space (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    {E : Divisor2 k F} {α : Place5 k F → F} (hα : α ∈ boundedRepartitions E) (P : Place5 k F) :
    P.OrderAtLeast3 (-(E P)) (α P) := by
  induction hα using Submodule.span_induction with
  | mem x hx => exact hx P
  | zero => exact P.upperTail_zero2 _
  | add x y _ _ hx hy => exact hA k F P _ _ _ hx hy
  | smul c x _ hx =>
    have h := P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC c) hx
    rw [zero_add, ← Algebra.smul_def] at h
    exact h

private theorem mem_differential_space_iff (hI : memRRSpaceIff) (Φ : Frame k F) (E : Divisor2 k F) (q : F) :
    q ∈ Φ.R 1 (-E) ↔ ∀ P : Place5 k F, P.OrderAtLeast3 (E P - Φ.K P) q := by
  unfold Frame.R
  rw [hI k F]
  refine forall_congr' fun P => ?_
  have : -(((1 : ℤ) • Φ.K + -E) P) = E P - Φ.K P := by
    simp only [one_smul, Finsupp.add_apply, Finsupp.neg_apply]
    ring
  rw [this]

private theorem exists_uniformizer_deriv_ne_zero (hM : OrderMul) (hA : upperTailAdd) (hP : existsUniformizer)
    (hV : subValUpperTailOne) (Φ : Frame k F) (P : Place5 k F) : ∃ z : F, P.order3 z = 1 ∧ Φ.D z ≠ 0 := by
  by_cases h0 : Φ.D P.uniformizer5 ≠ 0
  · exact ⟨P.uniformizer5, P.order_uniformizer hP, h0⟩
  push Not at h0
  obtain ⟨y, hy1, hDyNe⟩ : ∃ y : F, P.OrderAtLeast3 1 y ∧ Φ.D y ≠ 0 := by
    by_cases hx : P.OrderAtLeast3 0 Φ.x
    · refine ⟨Φ.x - algebraMap k F (P.val Φ.x), P.sub_val_upperTail hV hx, ?_⟩
      rw [map_sub, Derivation.map_algebraMap, Φ.hD, sub_zero]
      exact one_ne_zero
    · have hx0 : Φ.x ≠ 0 := fun h => hx (by rw [h]; exact P.upperTail_zero2 0)
      have hNeg8 : P.order3 Φ.x < 0 := by
        by_contra hle
        exact hx (Or.inr (by omega))
      refine ⟨Φ.x⁻¹, Or.inr (by rw [P.valuation_order_inv hM hx0]; omega), fun hD0 => ?_⟩
      have h1 := Φ.D.leibniz Φ.x Φ.x⁻¹
      rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero, hD0, Φ.hD, smul_zero, zero_add,
        smul_eq_mul, mul_one] at h1
      exact inv_ne_zero hx0 h1.symm
  have hy0 : y ≠ 0 := fun h => hDyNe (by rw [h, map_zero])
  have hyBound8 : 1 ≤ P.order3 y := (P.upperTail_iff_of_ne_zero hy0).mp hy1
  have hu0 : (1 : F) + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    rw [this, P.order_neg_one hM] at hyBound8
    omega
  have hu : P.order3 (1 + y) = 0 := by
    have hTail29 : P.OrderAtLeast3 0 (1 + y) :=
      hA k F P 0 1 y (Or.inr (by rw [P.order_one13 hM])) (P.bounded_mono232 (by norm_num) hy1)
    have hSecondNonneg : 0 ≤ P.order3 (1 + y) := (P.upperTail_iff_of_ne_zero hu0).mp hTail29
    by_contra hNonzero
    have h1 : P.OrderAtLeast3 1 (1 + y) := Or.inr (by omega)
    have h2 := P.bounded_sub8 hM hA h1 hy1
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact one_ne_zero h2
    · rw [P.order_one13 hM] at h2
      omega
  have hNeZero85 : P.uniformizer5 ≠ 0 := P.uniformizer_ne_zero4 hP
  refine ⟨P.uniformizer5 * (1 + y), ?_, ?_⟩
  · rw [hM k F P _ _ hNeZero85 hu0, P.order_uniformizer hP, hu, add_zero]
  · rw [Derivation.leibniz, h0, smul_zero, add_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul]
    exact mul_ne_zero hNeZero85 hDyNe

private theorem residue_ne_zero_of_order_eq_neg_canonical_sub_one (hM : OrderMul) (hA : upperTailAdd) (hP : existsUniformizer) (hV : subValUpperTailOne)
    (hK : canonicalOrderUniformizer) (hS : residueSimplePole) (Φ : Frame k F) (P : Place5 k F) {g : F} (hg : g ≠ 0)
    (hNeg8 : P.order3 g = -(Φ.K P) - 1) : Φ.residue4 P g ≠ 0 := by
  obtain ⟨z, hz, hDz⟩ := exists_uniformizer_deriv_ne_zero hM hA hP hV Φ P
  have hNeZero85 : z ≠ 0 := fun h => hDz (by rw [h, map_zero])
  rw [hS k F Φ P z g hz (Or.inr (by omega))]
  have hKP := hK k F Φ P z hz
  have ha0 : g * z / Φ.D z ≠ 0 := div_ne_zero (mul_ne_zero hg hNeZero85) hDz
  have hQuotientOrderZero : P.order3 (g * z / Φ.D z) = 0 := by
    rw [P.order_div9 hM (mul_ne_zero hg hNeZero85) hDz, hM k F P g z hg hNeZero85, hNeg8, hz]
    omega
  intro hInput
  have h1 := P.sub_val_upperTail hV (Or.inr (by omega) : P.OrderAtLeast3 0 (g * z / Φ.D z))
  rw [hInput, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha0 h1
  · omega

private noncomputable def singlePlaceAdele (P : Place5 k F) (g : F) : Place5 k F → F :=
  fun Q => if Q = P then g else 0

private theorem singlePlaceAdele_mem (P : Place5 k F) (g : F) : singlePlaceAdele P g ∈ repartitionSpace k F :=
  mem_adeles_of_finite_support {P} _ fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp [singlePlaceAdele, hQ]

private theorem functional_singlePlaceAdele (Φ : Frame k F) (lam : (Place5 k F → F) →ₗ[k] k)
    (hDiag8 : ∀ α ∈ repartitionSpace k F, ∀ S : Finset (Place5 k F), (∀ P ∉ S, P.OrderAtLeast3 (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.residue4 P (α P)) (P : Place5 k F) (g : F) :
    lam (singlePlaceAdele P g) = Φ.residue4 P g := by
  rw [hDiag8 _ (singlePlaceAdele_mem P g) {P} fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp only [singlePlaceAdele, hQ, ↓reduceIte]
    exact Q.upperTail_zero2 _]
  simp [singlePlaceAdele]

theorem functional_eq_residue_sum : DualityPairingStep := by
  intro hW hSpanAux _ hSizeAux hRadius hRS hK hI _ _ hM hA hC _ hP hV k F _ _ _ _ Φ E S h
  obtain ⟨lam, hDiag8, hdiag⟩ := hSpanAux k F Φ
  constructor
  · rintro ⟨f, hfMem, hfEq⟩ q hq
    rw [mem_differential_space_iff hI] at hq
    have hfq : ∀ P ∉ S, P.OrderAtLeast3 (-(Φ.K P)) (f * q) := fun P hNotMem75 => by
      have := P.bounded_mul67 hM (hfEq P hNotMem75) (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    have hmem : (fun _ : Place5 k F => f * q) ∈ repartitionSpace k F := by
      apply Submodule.subset_span
      refine ((S ∪ Φ.K.support).finite_toSet).subset fun P hP => ?_
      by_contra hNotMem75
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or,
        Finsupp.mem_support_iff, not_not] at hNotMem75
      have := hfq P hNotMem75.1
      rw [hNotMem75.2, neg_zero] at this
      exact hP this
    have hsum : ∑ P ∈ S, Φ.residue4 P (f * q) = 0 := by
      rw [← hDiag8 _ hmem S hfq]
      exact hdiag _ ⟨f * q, rfl⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun P hNotMem75 => ?_
    have hsplit : h P * q = (h P - f) * q + f * q := by ring
    rw [hsplit, (hSizeAux k F Φ P _ _ 1).1]
    have hreg : P.OrderAtLeast3 (-(Φ.K P)) ((h P - f) * q) := by
      have h1 : P.OrderAtLeast3 (-(E P)) (h P - f) := by
        have := P.bounded_neg7 hM (hfMem P hNotMem75)
        rwa [neg_sub] at this
      have := P.bounded_mul67 hM h1 (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    rw [hRadius k F Φ P _ hreg, zero_add]
  · intro hAssume
    by_contra hno
    set β : Place5 k F → F := fun P => if P ∈ S then h P else 0 with hβ
    set W := boundedRepartitions E ⊔ diagonalSubmodule k F with hCast2
    have hBetaNotMem : β ∉ W := by
      intro hmem
      obtain ⟨a, ha, d, hd, hSumEq⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨g, rfl⟩ := hd
      apply hno
      refine ⟨g, fun P hNotMem75 => ?_, fun P hNotMem75 => ?_⟩
      · have hPa := congrFun hSumEq P
        simp only [hβ, hNotMem75, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g - h P = -(a P) := by rw [← hPa]; ring
        rw [this]
        exact P.bounded_neg7 hM (upperTail_of_mem_adele_space hM hA hC ha P)
      · have hPa := congrFun hSumEq P
        simp only [hβ, hNotMem75, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g = -(a P) := by linear_combination hPa
        rw [this]
        exact P.bounded_neg7 hM (upperTail_of_mem_adele_space hM hA hC ha P)
    obtain ⟨μ, hMuVanish, hμβ⟩ : ∃ μ : (Place5 k F → F) →ₗ[k] k, (∀ α ∈ W, μ α = 0) ∧ μ β ≠ 0 := by
      have hq : W.mkQ β ≠ 0 := by
        rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      have := mt (Module.forall_dual_apply_eq_zero_iff k (W.mkQ β)).mp hq
      push Not at this
      obtain ⟨φ, hφ⟩ := this
      refine ⟨φ ∘ₗ W.mkQ, fun α hα => ?_, hφ⟩
      simp [(Submodule.Quotient.mk_eq_zero W).mpr hα]
    have hBetaNe : β ≠ 0 := fun h0 => hμβ (by rw [h0, map_zero])
    obtain ⟨P0, -⟩ := Function.ne_iff.mp hBetaNe
    have hLamVanish : ∀ α ∈ boundedRepartitions Φ.K ⊔ diagonalSubmodule k F, lam α = 0 := by
      intro α hα
      have hle : boundedRepartitions Φ.K ⊔ diagonalSubmodule k F ≤ LinearMap.ker lam := by
        refine sup_le (Submodule.span_le.mpr fun x hx => ?_) fun x hx => hdiag x hx
        have hxa : x ∈ repartitionSpace k F := by
          apply Submodule.subset_span
          refine (Φ.K.support.finite_toSet).subset fun P hP => ?_
          by_contra hPK
          simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hPK
          have := hx P
          rw [hPK, neg_zero] at this
          exact hP this
        change lam x = 0
        rw [hDiag8 x hxa ∅ fun P _ => hx P, Finset.sum_empty]
      exact hle hα
    have hLamNonzero : ∃ α ∈ repartitionSpace k F, lam α ≠ 0 := by
      obtain ⟨z, hz, hDz⟩ := exists_uniformizer_deriv_ne_zero hM hA hP hV Φ P0
      have hNeZero85 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      refine ⟨singlePlaceAdele P0 (z ^ (-(Φ.K P0) - 1)), singlePlaceAdele_mem _ _, ?_⟩
      rw [functional_singlePlaceAdele Φ lam hDiag8]
      refine residue_ne_zero_of_order_eq_neg_canonical_sub_one hM hA hP hV hK hRS Φ P0 (zpow_ne_zero _ hNeZero85) ?_
      rw [P0.order_zpow2 hM hNeZero85, hz, mul_one]
    obtain ⟨f, hf⟩ := hW k F lam μ Φ.K E hLamVanish hMuVanish hLamNonzero
    have hfR : f ∈ Φ.R 1 (-E) := by
      rw [mem_differential_space_iff hI]
      intro P
      by_contra hTail29
      have hfNe : f ≠ 0 := fun h0 => hTail29 (Or.inl h0)
      have hlt : P.order3 f < E P - Φ.K P := by
        by_contra hle
        exact hTail29 (Or.inr (by omega))
      obtain ⟨z, hz, hDz⟩ := exists_uniformizer_deriv_ne_zero hM hA hP hV Φ P
      have hNeZero85 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      set v : F := z ^ (-(P.order3 f) - Φ.K P - 1) with hWitness
      have hvNe : v ≠ 0 := zpow_ne_zero _ hNeZero85
      have hValV : P.order3 v = -(P.order3 f) - Φ.K P - 1 := by
        rw [hWitness, P.order_zpow2 hM hNeZero85, hz, mul_one]
      have hvMem : singlePlaceAdele P v ∈ boundedRepartitions E := by
        apply Submodule.subset_span
        intro Q
        by_cases hQ : Q = P
        · simp only [singlePlaceAdele, hQ, ↓reduceIte]
          exact Or.inr (by omega)
        · simp only [singlePlaceAdele, hQ, ↓reduceIte]
          exact Q.upperTail_zero2 _
      have h1 : μ (singlePlaceAdele P v) = 0 := hMuVanish _ (Submodule.mem_sup_left hvMem)
      rw [hf _ (singlePlaceAdele_mem P v)] at h1
      have hloc : (fun Q => f * singlePlaceAdele P v Q) = singlePlaceAdele P (f * v) := by
        funext Q
        simp only [singlePlaceAdele]
        split_ifs <;> simp
      rw [hloc, functional_singlePlaceAdele Φ lam hDiag8] at h1
      refine residue_ne_zero_of_order_eq_neg_canonical_sub_one hM hA hP hV hK hRS Φ P (mul_ne_zero hfNe hvNe) ?_ h1
      rw [hM k F P f v hfNe hvNe, hValV]
      ring
    apply hμβ
    have hBetaMem : β ∈ repartitionSpace k F := mem_adeles_of_finite_support S β fun P hP => by simp [hβ, hP]
    have hMulMem14 : (fun P => f * β P) ∈ repartitionSpace k F :=
      mem_adeles_of_finite_support S _ fun P hP => by simp [hβ, hP]
    rw [hf β hBetaMem, hDiag8 _ hMulMem14 S fun P hP => by
      simp only [hβ, hP, ↓reduceIte, mul_zero]
      exact P.upperTail_zero2 _]
    rw [← hAssume f hfR]
    refine Finset.sum_congr rfl fun P hP => ?_
    simp only [hβ, hP, ↓reduceIte, mul_comm]

end ArithmeticCore.ValuedFunctionFields
