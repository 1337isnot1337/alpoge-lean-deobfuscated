/- Reading edition
Characterizes membership in repartition spaces and bounded repartitions, shows places
exist, and combines adelic Riemann–Roch with the residue functional to equate cohomology
dimension with sections of K − E.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem mem_span_iff_of_closed {M : Type} [AddCommGroup M] [Module k M] (s : Set M)
    (h0 : (0 : M) ∈ s) (hAddMem7 : ∀ a b, a ∈ s → b ∈ s → a + b ∈ s)
    (hSmulMem15 : ∀ (c : k) a, a ∈ s → c • a ∈ s) (x : M) : x ∈ Submodule.span k s ↔ x ∈ s := by
  let p : Submodule k M :=
    { carrier := s
      add_mem' := fun ha hb => hAddMem7 _ _ ha hb
      zero_mem' := h0
      smul_mem' := fun c _ hx => hSmulMem15 c _ hx }
  exact ⟨fun hx => (Submodule.span_le (p := p)).mpr subset_rfl hx,
    fun hx => Submodule.subset_span hx⟩

private theorem mem_repartitionSpace_iff (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (α : Place5 k F → F) :
    α ∈ repartitionSpace k F ↔ {P : Place5 k F | ¬ P.OrderAtLeast3 0 (α P)}.Finite := by
  unfold repartitionSpace
  refine mem_span_iff_of_closed _ ?_ ?_ ?_ α
  · exact Set.finite_empty.subset fun P hP => hP (P.upperTail_zero2 0)
  · intro a b ha hb
    refine (Set.Finite.union ha hb).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.add_apply] at hP ⊢
    by_contra h
    push Not at h
    exact hP (hA k F P 0 _ _ h.1 h.2)
  · intro c a ha
    refine Set.Finite.subset ha fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Algebra.smul_def] at hP ⊢
    intro h
    exact hP (by simpa using P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC c) h)

private theorem mem_boundedRepartitions_iff2 (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (E : Divisor2 k F)
    (α : Place5 k F → F) : α ∈ boundedRepartitions E ↔ ∀ P : Place5 k F, P.OrderAtLeast3 (-(E P)) (α P) := by
  unfold boundedRepartitions
  refine mem_span_iff_of_closed _ ?_ ?_ ?_ α
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    exact fun P => P.upperTail_zero2 _
  · intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact fun P => hA k F P _ _ _ (ha P) (hb P)
  · intro c a ha
    simp only [Set.mem_ofPred_eq, Algebra.smul_def] at ha ⊢
    exact fun P => by simpa using P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC c) (ha P)

private theorem bounded_mem_repartitionSpace (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (D : Divisor2 k F)
    {α : Place5 k F → F} (h : ∀ P : Place5 k F, P.OrderAtLeast3 (-(D P)) (α P)) : α ∈ repartitionSpace k F := by
  rw [mem_repartitionSpace_iff hM hA hC]
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hD
  exact hP (by simpa [hD] using h P)

private theorem mul_mem_repartitionSpace (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (D : Divisor2 k F)
    {q : F} (hq : ∀ P : Place5 k F, P.OrderAtLeast3 (-(D P)) q) {α : Place5 k F → F} (hα : α ∈ repartitionSpace k F) :
    (fun P => q * α P) ∈ repartitionSpace k F := by
  rw [mem_repartitionSpace_iff hM hA hC] at hα ⊢
  refine (Set.Finite.union hα D.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
  by_contra h
  push Not at h
  exact hP (by simpa [h.2] using P.bounded_mul67 hM (hq P) h.1)

private theorem val_one2 (hC : orderConstZero) (P : Place5 k F) : P.val (1 : F) = 1 := by
  have h : ∃ c : k, P.OrderAtLeast3 1 (1 - algebraMap k F c) := ⟨1, Or.inl (by simp)⟩
  unfold Place5.val
  split_ifs
  have hc := Classical.choose_spec h
  generalize Classical.choose h = c at hc ⊢
  rw [← map_one (algebraMap k F), ← map_sub] at hc
  exact (sub_eq_zero.mp (P.eq_zero_of_const_upperTail_one hC hc)).symm

private theorem derivation_ne_zero_of_order_one (hK : canonicalOrderUniformizer) (hM : OrderMul) (hA : upperTailAdd) (Φ : Frame k F)
    (P : Place5 k F) {z : F} (hz : P.order3 z = 1) : Φ.D z ≠ 0 := by
  intro hDz
  have hx : Φ.x ≠ 0 := by
    intro h
    have h1 := Φ.hD
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hNonzero57 : z ≠ 0 := by
    intro h
    rw [h, P.valuation_order_zero] at hz
    exact absurd hz (by norm_num)
  obtain ⟨N, hN2, hValTwoLe⟩ : ∃ N : ℕ, 2 ≤ N ∧ 2 ≤ (N : ℤ) + P.order3 Φ.x :=
    ⟨(2 - P.order3 Φ.x).toNat + 2, by omega, by omega⟩
  have hValPowTwoLe : 2 ≤ P.order3 (z ^ N * Φ.x) := by
    rw [hM k F P _ _ (pow_ne_zero _ hNonzero57) hx, P.order_pow18 hM hNonzero57, hz]
    omega
  have hSumNeZero2 : z + z ^ N * Φ.x ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, P.order_neg10 hM] at hz
    omega
  have hzw : P.order3 (z + z ^ N * Φ.x) = 1 := by
    have h1 : P.OrderAtLeast3 1 (z + z ^ N * Φ.x) :=
      hA k F P 1 _ _ (Or.inr hz.ge) (Or.inr (by omega))
    have hIff := (P.upperTail_iff_of_ne_zero hSumNeZero2).mp h1
    by_contra hNonzero
    have h2 : P.OrderAtLeast3 2 (z + z ^ N * Φ.x - z ^ N * Φ.x) :=
      P.bounded_sub8 hM hA (Or.inr (by omega)) (Or.inr hValPowTwoLe)
    rw [add_sub_cancel_right, P.upperTail_iff_of_ne_zero hNonzero57] at h2
    omega
  have hD : Φ.D (z + z ^ N * Φ.x) = z ^ N := by
    rw [map_add, hDz, zero_add, Derivation.leibniz, Derivation.leibniz_pow, hDz, Φ.hD]
    simp
  have e1 := hK k F Φ P z hz
  have e2 := hK k F Φ P _ hzw
  rw [hDz, P.valuation_order_zero] at e1
  rw [hD, P.order_pow18 hM hNonzero57, hz] at e2
  omega

private theorem places_nonempty (hI : memRRSpaceIff) (hFiniteDim3 : rrSpaceFiniteDim) : Nonempty (Place5 k F) := by
  by_contra hNonzero
  rw [not_nonempty_iff] at hNonzero
  have htop : riemannRochSpace2 k (0 : Divisor2 k F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [hI k F]
    intro P
    exact hNonzero.elim P
  have hfin : FiniteDimensional k (⊤ : Submodule k F) := htop ▸ hFiniteDim3 k F 0
  have : FiniteDimensional k F := Module.Finite.equiv Submodule.topEquiv
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := k) (F := F)
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

private theorem cohomologyDim_eq_canonical_sections (hDuality : ResidueCriterionForApproximation) (hAdelicRR : AdelicRiemannRoch) (hResidue16 : ResidueFunctionalExists) (hI : memRRSpaceIff)
    (hFiniteDim3 : rrSpaceFiniteDim) (hRS : residueSimplePole) (hK : canonicalOrderUniformizer) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hP : existsUniformizer) (Φ : Frame k F) (E : Divisor2 k F) :
    cohomologyDim k E = Module.finrank k (riemannRochSpace2 k (Φ.K - E)) := by
  obtain ⟨γ, hγ⟩ := hAdelicRR k F
  have : FiniteDimensional k (closureRing k E) := (hγ E).1
  have : FiniteDimensional k (riemannRochSpace2 k (Φ.K - E)) := hFiniteDim3 k F _
  obtain ⟨lam, hLamSpec, hdiag⟩ := hResidue16 k F Φ
  have hL : ∀ q : F, q ∈ riemannRochSpace2 k (Φ.K - E) → ∀ P : Place5 k F, P.OrderAtLeast3 (-((Φ.K - E) P)) q :=
    fun q hq => (hI k F _ q).mp hq
  have hTailAll : ∀ q : F, q ∈ riemannRochSpace2 k (Φ.K - E) → ∀ a : Place5 k F → F, ∀ P : Place5 k F,
      P.OrderAtLeast3 (-(E P)) (a P) → P.OrderAtLeast3 (-(Φ.K P)) (q * a P) := by
    intro q hq a P ha
    have h := P.bounded_mul67 hM (hL q hq P) ha
    rwa [Finsupp.sub_apply, show -(Φ.K P - E P) + -(E P) = -(Φ.K P) by ring] at h
  let C : riemannRochSpace2 k (Φ.K - E) →ₗ[k] repartitionSpace k F →ₗ[k] k :=
    LinearMap.mk₂ k (fun q α => lam (fun P => (q : F) * (α : Place5 k F → F) P))
      (fun q₁ q₂ α => by rw [← map_add]; congr 1; ext P; simp [add_mul])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_assoc])
      (fun q α₁ α₂ => by rw [← map_add]; congr 1; ext P; simp [mul_add])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_left_comm])
  have hCDef4 : ∀ q α, C q α = lam (fun P => (q : F) * (α : Place5 k F → F) P) := fun _ _ => rfl
  have hComapLeKer : Submodule.comap (repartitionSpace k F).subtype (boundedRepartitions E ⊔ diagonalSubmodule k F) ≤ LinearMap.ker C.flip := by
    intro α hα
    rw [LinearMap.mem_ker]
    ext q
    rw [LinearMap.flip_apply, hCDef4, LinearMap.zero_apply]
    rw [Submodule.mem_comap, Submodule.mem_sup] at hα
    obtain ⟨y, hy, d, hd, hdEq⟩ := hα
    have hsplit : (fun P => (q : F) * (α : Place5 k F → F) P) =
        (fun P => (q : F) * y P) + (fun P => (q : F) * d P) := by
      rw [Submodule.subtype_apply] at hdEq
      ext P
      rw [← hdEq]
      simp [mul_add]
    rw [hsplit, map_add]
    have hy' := (mem_boundedRepartitions_iff2 hM hA hC E y).mp hy
    have h1 : lam (fun P => (q : F) * y P) = 0 := by
      rw [hLamSpec _ (bounded_mem_repartitionSpace hM hA hC Φ.K fun P => hTailAll q q.2 y P (hy' P)) ∅
        (fun P _ => hTailAll q q.2 y P (hy' P)), Finset.sum_empty]
    have h2 : lam (fun P => (q : F) * d P) = 0 := by
      apply hdiag
      obtain ⟨f, rfl⟩ := hd
      exact ⟨(q : F) * f, by ext P; simp⟩
    rw [h1, h2, add_zero]
  have hKerLeComap : LinearMap.ker C.flip ≤ Submodule.comap (repartitionSpace k F).subtype (boundedRepartitions E ⊔ diagonalSubmodule k F) := by
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have hα0 : ∀ q : riemannRochSpace2 k (Φ.K - E), lam (fun P => (q : F) * (α : Place5 k F → F) P) = 0 :=
      fun q => by rw [← hCDef4, ← LinearMap.flip_apply, hα, LinearMap.zero_apply]
    set a : Place5 k F → F := (α : Place5 k F → F) with haDef
    have ha : a ∈ repartitionSpace k F := α.2
    have hT : {P : Place5 k F | ¬ P.OrderAtLeast3 (-(E P)) (a P)}.Finite := by
      refine (Set.Finite.union ((mem_repartitionSpace_iff hM hA hC a).mp ha) E.support.finite_toSet).subset
        fun P hP => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
      by_contra h
      push Not at h
      exact hP (by simpa [h.2] using h.1)
    have hout : ∀ P ∉ hT.toFinset, P.OrderAtLeast3 (-(E P)) (a P) := by
      intro P hP
      by_contra h
      exact hP ((Set.Finite.mem_toFinset hT).mpr h)
    have hRE : Φ.R 1 (-E) = riemannRochSpace2 k (Φ.K - E) := by
      unfold Frame.R
      rw [one_smul, sub_eq_add_neg]
    obtain ⟨f, hfMem, hfEq⟩ := (hDuality k F Φ E hT.toFinset a).mpr (by
      intro q hq
      rw [hRE] at hq
      have h := hLamSpec _ (mul_mem_repartitionSpace hM hA hC _ (hL q hq) ha) hT.toFinset
        (fun P hP => hTailAll q hq a P (hout P hP))
      rw [hα0 ⟨q, hq⟩] at h
      rw [h]
      exact Finset.sum_congr rfl fun P _ => by rw [mul_comm])
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup]
    refine ⟨a - fun _ => f, (mem_boundedRepartitions_iff2 hM hA hC E _).mpr fun P => ?_, fun _ => f, ⟨f, rfl⟩,
      sub_add_cancel _ _⟩
    rw [Pi.sub_apply]
    by_cases hP : P ∈ hT.toFinset
    · have h := P.bounded_neg7 hM (hfMem P hP)
      rwa [neg_sub] at h
    · exact P.bounded_sub8 hM hA (hout P hP) (hfEq P hP)
  let Ψ := (Submodule.comap (repartitionSpace k F).subtype (boundedRepartitions E ⊔ diagonalSubmodule k F)).liftQ C.flip hComapLeKer
  have hPsiMk2 : ∀ α q, Ψ (Submodule.Quotient.mk α) q = C q α := fun _ _ => rfl
  have hΨ : Function.Injective Ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hKerLeComap)
  have hB : Function.Injective Ψ.flip := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra hqNeZero8
    have hqNe : (q : F) ≠ 0 := fun h => hqNeZero8 (Subtype.ext h)
    obtain ⟨P⟩ := places_nonempty (k := k) (F := F) hI hFiniteDim3
    have hz := P.order_uniformizer hP
    have hNonzero57 : P.uniformizer5 ≠ 0 := P.uniformizer_ne_zero4 hP
    have hDz := derivation_ne_zero_of_order_one hK hM hA Φ P hz
    let α₀ : Place5 k F → F := fun Q => if Q = P then Φ.D P.uniformizer5 / (P.uniformizer5 * q) else 0
    have hα₀ : α₀ ∈ repartitionSpace k F := by
      rw [mem_repartitionSpace_iff hM hA hC]
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      by_contra hNonzero
      have hne' : Q ≠ P := Set.mem_singleton_iff.not.mp hNonzero
      simp only [Set.mem_ofPred_eq, α₀, hne', ↓reduceIte] at hQ
      exact hQ (Q.upperTail_zero2 0)
    have hCongr := LinearMap.congr_fun hq (Submodule.Quotient.mk ⟨α₀, hα₀⟩)
    rw [LinearMap.flip_apply, hPsiMk2, hCDef4, LinearMap.zero_apply] at hCongr
    have hsum := hLamSpec _ (mul_mem_repartitionSpace hM hA hC _ (hL q q.2) hα₀) {P} (fun Q hQ => by
      rw [Finset.mem_singleton] at hQ
      simp only [α₀, hQ, ↓reduceIte, mul_zero]
      exact Q.upperTail_zero2 _)
    rw [Finset.sum_singleton] at hsum
    have hqa : (q : F) * α₀ P = Φ.D P.uniformizer5 / P.uniformizer5 := by
      simp only [α₀, ↓reduceIte]
      field_simp
    have hTailLogDeriv : P.OrderAtLeast3 (-(Φ.K P) - 1) (Φ.D P.uniformizer5 / P.uniformizer5) := by
      right
      rw [P.order_div9 hM hDz hNonzero57, hz, hK k F Φ P _ hz]
      omega
    have hDivMulDiv : Φ.D P.uniformizer5 / P.uniformizer5 * P.uniformizer5 / Φ.D P.uniformizer5 = 1 := by
      field_simp
    rw [hqa, hRS k F Φ P _ _ hz hTailLogDeriv, hDivMulDiv, val_one2 hC P] at hsum
    exact one_ne_zero (hsum.symm.trans hCongr)
  have h1 := LinearMap.finrank_le_finrank_of_injective hΨ
  have h2 := LinearMap.finrank_le_finrank_of_injective hB
  have e1 : Module.finrank k (riemannRochSpace2 k (Φ.K - E) →ₗ[k] k) = Module.finrank k (riemannRochSpace2 k (Φ.K - E)) :=
    Subspace.dual_finrank_eq
  have e2 : Module.finrank k (closureRing k E →ₗ[k] k) = Module.finrank k (closureRing k E) :=
    Subspace.dual_finrank_eq
  unfold cohomologyDim
  exact le_antisymm (h1.trans e1.le) (h2.trans e2.le)

theorem serre_duality_dim : SerreDualityStep := by
  intro hDuality hAdelicRR hResidue16 hI hFiniteDim3 hLinearAux6 hSpaceAux2 hRS hK hFieldAux11 hM hA hC hPairAux9 hP k F _ _ _ _ Φ E
  exact cohomologyDim_eq_canonical_sections hDuality hAdelicRR hResidue16 hI hFiniteDim3 hRS hK hM hA hC hP Φ E

end ArithmeticCore.ValuedFunctionFields
