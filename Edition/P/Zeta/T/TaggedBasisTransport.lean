/- Reading edition
Builds finitary shear automorphisms of finitely supported sequences. Shears with the
same functionals compose by adding their vectors when the functionals vanish on the
second vector family, and negation gives the inverse. Two such shears realize a matrix
over the integers, read modulo p^(m+1), as a basis change fixing the zero coordinate.
Warning: `shearLinearEquiv` is a linear equivalence, not a matrix.
-/

module

public import P.Zeta.O.OrbitLineAndTaggedTransportStatements
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2

@[expose] public section

open scoped BigOperators
open Filter
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open AuxiliaryTheory.PrimeCoordinates (finitaryLinearGroup Uniform2 SampleDomain LinearGroup basisVector LevelVector)

namespace IntegralMatrixBasisRealization

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def shearLinearMap2 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem shear_linear_map_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    shearLinearMap2 a f x = x + ∑ k, f k x • a k := by
  simp [shearLinearMap2]

theorem shear_linear_map_comp_apply {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)} (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : shearLinearMap2 a f (shearLinearMap2 b f x) = shearLinearMap2 (a + b) f x := by
  simp only [shear_linear_map_apply, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem shear_linear_map_zero_apply (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : shearLinearMap2 0 f x = x := by
  simp [shear_linear_map_apply]

def shearLinearEquiv (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (shearLinearMap2 a f) (shearLinearMap2 (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, shear_linear_map_comp_apply (fun j k => by simp [h]), add_neg_cancel, shear_linear_map_zero_apply]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, shear_linear_map_comp_apply h, neg_add_cancel, shear_linear_map_zero_apply]; rfl)

def finitaryShear (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : finitaryLinearGroup R :=
  ⟨shearLinearEquiv a f h, hf.mono fun n hn => by simp [shearLinearEquiv, shear_linear_map_apply, hn]⟩

theorem finitary_shear_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (finitaryShear a f h hf).1 x = x + ∑ k, f k x • a k :=
  shear_linear_map_apply a f x

theorem finitary_shear_apply_zero (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (finitaryShear a f h hf).1 x 0 = x 0 := by
  rw [finitary_shear_apply]
  simp [ha]

theorem exists_disjoint_uniform_copy [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (hNz2 : ∀ k, v k 0 = 0)
    (hPsiZeroAtZero : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (hPsiZeroAtCopy : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : finitaryLinearGroup R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [hPsiZeroAtCopy]
  let E₁ := finitaryShear v f h1 hf1
  let E₂ := finitaryShear (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, finitary_shear_apply_zero _ _ _ _ (fun k => by simp [hc0 k]),
      finitary_shear_apply_zero _ _ _ _ hNz2]
  · rw [hmul, finitary_shear_apply, finitary_shear_apply]
    simp [f, hPsiZeroAtZero, hc0]
  · rw [hmul, finitary_shear_apply, finitary_shear_apply]
    simp [f, Finsupp.single_apply, hc.eq_iff, hPsiZeroAtCopy, hd]

theorem exists_eq_of_nondegenerate {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) (c : Γ) : ∃ ω, E ω = c := by
  by_contra hNonzero
  push Not at hNonzero
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => hNonzero ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [AuxiliaryTheory.PrimeCoordinates.prob, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem tag_node_pos_and_le_card (A : Type) [Fintype A] (k : A) : 0 < positiveIndexEmbedding A k ∧ positiveIndexEmbedding A k ≤ Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem mem_hyp_one_zero_iff {p m : ℕ} (x : LevelVector p m) : x ∈ AuxiliaryTheory.CoordinateModels.hyp (1 : LinearGroup p m) 0 ↔ x 0 = 0 := by
  have : AuxiliaryTheory.CoordinateModels.hyp (1 : LinearGroup p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hEqZero => hl (hEqZero ▸ h0)⟩

end IntegralMatrixBasisRealization

theorem exists_integral_matrix_basis_realization : IntegralMatrixBasisRealization := by
  intro p _ m A A' _ _ _ _ Z L _ hUniformLZ
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := IntegralMatrixBasisRealization.exists_eq_of_nondegenerate hUniformLZ (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => positiveIndexEmbedding A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (positiveIndexEmbedding A).injective (by simpa [c] using h)
  have hA := IntegralMatrixBasisRealization.tag_node_pos_and_le_card A
  have hA' := IntegralMatrixBasisRealization.tag_node_pos_and_le_card A'
  have hTagNeCopy : ∀ j k, positiveIndexEmbedding A j ≠ c k := fun j k => by obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have hOtherTagNeCopy : ∀ β k, positiveIndexEmbedding A' β ≠ c k := fun β k => by obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, hSFixesZeroSingle, hS⟩ := IntegralMatrixBasisRealization.exists_disjoint_uniform_copy (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (positiveIndexEmbedding A k) 1) (fun j => Finsupp.lapply (positiveIndexEmbedding A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hTagNeCopy j k]) (fun j k => by simp [Ne.symm (hTagNeCopy j k)])
    (fun j k => by simp [Finsupp.single_apply, (positiveIndexEmbedding A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (positiveIndexEmbedding A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (positiveIndexEmbedding A' β)
  have hVZeroOffTags : ∀ k l, (∀ β, positiveIndexEmbedding A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (positiveIndexEmbedding A' β) := fun j x => by simp [ψ]
  have hVAtTag : ∀ k β, v k (positiveIndexEmbedding A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (positiveIndexEmbedding A').injective.eq_iff]
  have hOtherTagNeZero : ∀ β, positiveIndexEmbedding A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, hTFixesZero, hTFixesZeroSingle, hT⟩ := IntegralMatrixBasisRealization.exists_disjoint_uniform_copy v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => hVZeroOffTags k 0 hOtherTagNeZero)
    (fun j => by simp [hψ, hOtherTagNeZero])
    (fun j k => hVZeroOffTags j _ fun β => hOtherTagNeCopy β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (hOtherTagNeCopy β k)])
    (fun j k => by
      rw [hψ]
      simp only [hVAtTag, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ positiveIndexEmbedding A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have hSymmSingle : ∀ k, S.1.symm (Finsupp.single (positiveIndexEmbedding A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have hSymmAtZero : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, hTFixesZero, hSymmAtZero]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 hSFixesZeroSingle.symm, hTFixesZeroSingle]
  · ext x
    simp only [AuxiliaryTheory.CoordinateModels.modularAction, Submodule.mem_map, IntegralMatrixBasisRealization.mem_hyp_one_zero_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [hSymmSingle, hT]

end ZetaTheory.WittFrameConstruction.WittCoordinates2
