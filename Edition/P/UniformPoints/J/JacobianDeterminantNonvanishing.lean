/- Reading edition
Shows that integral points reduce to algebraic points, constructs ideal elements with
prescribed partial derivatives, and deduces that a derivation determinant is nonzero when
derivations killing given elements kill all generators.
-/

import P.AdditionalResults.L.LaurentMonomialsAndFilteredJacobians
import P.AdditionalResults.M.MultiplicativeGenerationAndJacobianValuations

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.JacobianNonvanishing
open MvPolynomial Set
open DerivationHeights.Frame2.J (map_log_jacobian_det)
variable {k K ι σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {O : ValuationSubring K} {ξ : ι → K}

omit [Fintype ι] in
theorem pm (o : ∀ c, algebraMap k K c ∈ O) (m : ∀ l, ξ l ∈ O) (F : MvPolynomial ι k) : aeval ξ F ∈ O := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact o a
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p i a => rw [map_mul, aeval_X]; exact mul_mem a (m i)

theorem exists_point_vanishing_on_residue_kernel [IsAlgClosed k] (o : ∀ c, algebraMap k K c ∈ O) (m : ∀ l, ξ l ∈ O) :
    ∃ q : ι → k, ∀ F : MvPolynomial ι k, O.valuation (aeval ξ F) < 1 → aeval q F = 0 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPolynomial ι k →+* O, ∀ F, (ψ F : K) = aeval ξ F :=
    ⟨(aeval ξ : MvPolynomial ι k →ₐ[k] K).toRingHom.codRestrict O (pm o m), fun _ => rfl⟩
  obtain ⟨M, hM, le⟩ := ((IsLocalRing.maximalIdeal O).comap ψ).exists_le_maximal (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨q, hq⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  refine ⟨q, fun F h => ?_⟩
  have := le (Ideal.mem_comap.2 ((O.valuation_lt_one_iff (ψ F)).2 (by rwa [hψ])))
  rw [hq] at this
  exact this q rfl

open Classical in
theorem exists_pderiv_delta_of_tangent_injectivity (I : Ideal (MvPolynomial ι k)) (q : ι → k) (S : Set ι)
    (h : ∀ w : ι → k, (∀ F ∈ I, ∑ i, w i * aeval q (pderiv i F) = 0) → (∀ i ∈ S, w i = 0) → w = 0) (i : {i // i ∉ S}) :
    ∃ F ∈ I, ∀ l : {i // i ∉ S}, aeval q (pderiv l.1 F) = if i = l then 1 else 0 := by
  obtain ⟨T, hT⟩ : ∃ T : MvPolynomial ι k →ₗ[k] ({i // i ∉ S} → k), ∀ F l, T F l = aeval q (pderiv l.1 F) :=
    ⟨LinearMap.pi fun l => (aeval q : MvPolynomial ι k →ₐ[k] k).toLinearMap ∘ₗ (pderiv l.1 : Derivation k _ _).toLinearMap, fun _ _ => rfl⟩
  have top : (I.restrictScalars k).map T = ⊤ := by
    by_contra n
    obtain ⟨f, hKerLe, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have z := h (fun i => if h : i ∈ S then 0 else f fun j => if ⟨i, h⟩ = j then 1 else 0) (fun F m => by
      have e : f (T F) = 0 := le ⟨F, m, rfl⟩
      refine Eq.trans ?_ e
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ S), Finset.sum_eq_zero fun i _ => by rw [dif_pos i.2, zero_mul], zero_add,
        LinearMap.pi_apply_eq_sum_univ f (T F)]
      exact Finset.sum_congr rfl fun l _ => by rw [dif_neg l.2, hT, smul_eq_mul, mul_comm]) fun i m => dif_pos m
    refine hKerLe (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_eq_zero fun l _ => ?_
    have := congrFun z l.1
    rw [dif_neg l.2] at this
    exact smul_eq_zero.2 (.inr this)
  obtain ⟨F, m, e⟩ := top.ge (Submodule.mem_top (x := fun l => if i = l then 1 else 0))
  exact ⟨F, m, fun l => (hT F l).symm.trans (congrFun e l)⟩

omit [Fintype ι] in
theorem exists_mem_ideal_pderiv_eq_det (I : Ideal (MvPolynomial ι k)) (hI : ∀ F ∈ I, aeval ξ F = 0) {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ → ι)
    (F : κ → MvPolynomial ι k) (hF : ∀ i, F i ∈ I) (i : κ) : ∃ G ∈ I, ∀ l, aeval ξ (pderiv (e l) G) =
      if i = l then aeval ξ (Matrix.of fun i l => pderiv (e l) (F i)).det else 0 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix κ κ (MvPolynomial ι k), M = Matrix.of fun i l => pderiv (e l) (F i) := ⟨_, rfl⟩
  rw [← hM]
  refine ⟨∑ j, M.adjugate i j * F j, I.sum_mem fun j _ => I.mul_mem_left _ (hF j), fun l => ?_⟩
  have a : aeval ξ ((M.adjugate * M) i l) = if i = l then aeval ξ M.det else 0 := by
    rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [← a, Matrix.mul_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : M j l = pderiv (e l) (F j) := by rw [hM, Matrix.of_apply]
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul _ (F j), hI _ (hF j), zero_mul, add_zero, this]

theorem derivation_eq_zero_of_pderiv_ne_zero (δ : Derivation k K K) {G : MvPolynomial ι k} (h0 : aeval ξ G = 0) (i : ι) (n : aeval ξ (pderiv i G) ≠ 0)
    (h : ∀ l ≠ i, aeval ξ (pderiv l G) = 0 ∨ δ (ξ l) = 0) : δ (ξ i) = 0 := by
  classical
  have e := UniformBounds2.SiegelReductionChartProof.derivation_aeval_chain_rule7 (u := ξ) δ G
  rw [h0, map_zero, Finset.sum_eq_single i (fun l _ q => smul_eq_zero.2 (h l q)) fun q => (q (Finset.mem_univ i)).elim] at e
  exact (smul_eq_zero.1 e.symm).resolve_left n

omit [Fintype ι] in
theorem derivation_det_ne_zero [Fintype σ] [DecidableEq σ] {z u : σ → K} {D : σ → Derivation k K K} (du : ∀ a b, D a (z b) = if a = b then 1 else 0)
    (top : IntermediateField.adjoin k (range ξ) = ⊤) (h : ∀ δ : Derivation k K K, (∀ a, δ (u a) = 0) → ∀ i, δ (ξ i) = 0) :
    map_log_jacobian_det D u ≠ 0 := fun h0 => by
  obtain ⟨c, c0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have e : ∀ (s : Finset σ) y, (∑ a ∈ s, c a • D a) y = ∑ a ∈ s, c a * D a y := fun s y => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]
  have e := e Finset.univ
  generalize ∑ a, c a • D a = δ at e
  have hDeltaApp := h δ fun a => (e _).trans (congrFun hc a)
  have hDeltaAdjoin : ∀ y ∈ IntermediateField.adjoin k (range ξ), δ y = 0 := fun y hy => by
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hDeltaApp i
    | algebraMap x => exact δ.map_algebraMap x
    | add x y _ _ a b => rw [map_add, a, b, add_zero]
    | inv x _ a => rw [Derivation.leibniz_inv, a, smul_zero]
    | mul x y _ _ a b => rw [Derivation.leibniz, a, b, smul_zero, smul_zero, add_zero]
  refine c0 (_root_.funext fun a => ?_)
  have := hDeltaAdjoin (z a) (top.ge trivial)
  rw [e] at this
  simpa [du] using this

end UniformPoints2.JacobianNonvanishing
