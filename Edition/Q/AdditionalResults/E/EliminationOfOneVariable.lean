/- Reading edition
Rewrites a multivariate polynomial as a univariate polynomial in one variable, computes
its coefficients, and transfers weighted degree, weighted order and rank support bounds to
those coefficients.
-/

module
public import Q.AdditionalResults.W.WeightedDegreeAndOrderCalculus

@[expose] public section

noncomputable section
namespace WittAuxiliary
namespace Elimination
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def splitVariableEquiv (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def exceptionRateNNReal (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (splitVariableEquiv y).toRingEquiv.toRingHom

theorem polyInVar_eq_map (y : σ) (P : MvPolynomial σ k) :
    exceptionRateNNReal y P = (splitVariableEquiv y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl

theorem polyInVar_X_self (y : σ) : exceptionRateNNReal y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [polyInVar_eq_map, splitVariableEquiv]

theorem polyInVar_X_of_ne {y u : σ} (h : u ≠ y) : exceptionRateNNReal y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [polyInVar_eq_map, splitVariableEquiv, Equiv.optionSubtypeNe_symm_of_ne h]

theorem polyInVar_C (y : σ) (a : k) : exceptionRateNNReal y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [polyInVar_eq_map, splitVariableEquiv]

theorem polyInVar_coeff_coeff (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((exceptionRateNNReal y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [polyInVar_eq_map, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with hdNonneg
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [splitVariableEquiv, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [hdNonneg, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem mem_support_polyInVar_coeff {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((exceptionRateNNReal y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, polyInVar_coeff_coeff] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem weight_add_single (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem polyInVar_coeff_degree_bound {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedDegeneration w N P) (i : ℕ) :
    WeightedDegeneration w (N - i * w y) ((exceptionRateNNReal y P).coeff i) := by
  intro b hb
  have h1 := h _ (mem_support_polyInVar_coeff hb).2
  rw [weight_add_single] at h1
  omega

theorem polyInVar_coeff_order_bound {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedOrderAtLeast w s P) (i : ℕ) :
    WeightedOrderAtLeast w (s - i * w y) ((exceptionRateNNReal y P).coeff i) := by
  intro b hb
  have h1 := h _ (mem_support_polyInVar_coeff hb).2
  rw [weight_add_single] at h1
  omega

theorem natDegree_polyInVar_mul_le {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedDegeneration w N P) :
    (exceptionRateNNReal y P).natDegree * w y ≤ N := by
  by_cases h0 : exceptionRateNNReal y P = 0
  · simp [h0]
  have hl : (exceptionRateNNReal y P).coeff (exceptionRateNNReal y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (mem_support_polyInVar_coeff hb).2
  rw [weight_add_single] at h1
  omega

theorem polyInVar_coeff_supported_lower_rank {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (exceptionRateNNReal y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, hUpperBound7⟩ := hu
  obtain ⟨hby, hb2⟩ := mem_support_polyInVar_coeff hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp hUpperBound7) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at hUpperBound7 ⊢
    simp [Ne.symm huy, hUpperBound7]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem polyInVar_of_supported {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : exceptionRateNNReal y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (exceptionRateNNReal y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [polyInVar_C]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [polyInVar_X_of_ne hu]
  exact congrArg (fun f => f c') this

theorem natDegree_polyInVar (y : σ) (P : MvPolynomial σ k) :
    (exceptionRateNNReal y P).natDegree = (splitVariableEquiv y P).natDegree := by
  rw [polyInVar_eq_map]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end Elimination
end WittAuxiliary
