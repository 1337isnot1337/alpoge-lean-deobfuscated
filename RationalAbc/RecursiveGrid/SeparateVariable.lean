import RationalAbc.RecursiveGrid.Grading
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Separating the variable of largest rank

Project 11, Q.M11001. Reading of Alpöge–Anonymous–Claude.
View the original polynomial as univariate in y. Embed its
coefficient ring back into the original ring to keep the same weight
function. Extracting the i-th coefficient removes i copies of y from
each surviving monomial.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
namespace EliminateTop
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def separateVariable (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def asUnivariate (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (separateVariable y).toRingEquiv.toRingHom

theorem asUnivariate_eq_map (y : σ) (P : MvPolynomial σ k) :
    asUnivariate y P = (separateVariable y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl

theorem asUnivariate_self (y : σ) : asUnivariate y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [asUnivariate_eq_map, separateVariable]

theorem asUnivariate_other {y u : σ} (h : u ≠ y) : asUnivariate y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [asUnivariate_eq_map, separateVariable, Equiv.optionSubtypeNe_symm_of_ne h]

theorem asUnivariate_constant (y : σ) (a : k) : asUnivariate y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [asUnivariate_eq_map, separateVariable]

theorem coeff_asUnivariate (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((asUnivariate y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [asUnivariate_eq_map, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with hcomap
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [separateVariable, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [hcomap, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem support_of_coeff {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((asUnivariate y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, coeff_asUnivariate] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem weight_add_single (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem coeff_degree_bound {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : UpperWeight w N P) (i : ℕ) :
    UpperWeight w (N - i * w y) ((asUnivariate y P).coeff i) := by
  intro b hb
  have h1 := h _ (support_of_coeff hb).2
  rw [weight_add_single] at h1
  omega

theorem coeff_order_bound {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : LowerOrder w s P) (i : ℕ) :
    LowerOrder w (s - i * w y) ((asUnivariate y P).coeff i) := by
  intro b hb
  have h1 := h _ (support_of_coeff hb).2
  rw [weight_add_single] at h1
  omega

theorem degree_times_weight {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : UpperWeight w N P) :
    (asUnivariate y P).natDegree * w y ≤ N := by
  by_cases h0 : asUnivariate y P = 0
  · simp [h0]
  have hl : (asUnivariate y P).coeff (asUnivariate y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (support_of_coeff hb).2
  rw [weight_add_single] at h1
  omega

theorem coeff_support_below_rank {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (asUnivariate y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, huSupport⟩ := hu
  obtain ⟨hby, hb2⟩ := support_of_coeff hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp huSupport) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at huSupport ⊢
    simp [Ne.symm huy, huSupport]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem asUnivariate_of_omitted {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : asUnivariate y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (asUnivariate y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [asUnivariate_constant]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [asUnivariate_other hu]
  exact congrArg (fun f => f c') this

theorem natDegree_asUnivariate (y : σ) (P : MvPolynomial σ k) :
    (asUnivariate y P).natDegree = (separateVariable y P).natDegree := by
  rw [asUnivariate_eq_map]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end EliminateTop
end RationalAbcReading.Preliminary.GridShift
