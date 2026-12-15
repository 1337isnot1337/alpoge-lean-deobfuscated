/- Reading edition
Builds a projective limit from steps indexed by distinct point classes and bounds how far
it moves when one index is removed, plus a norm bound by cardinality.
-/

module
public import P.AuxiliaryBounds.C.ClippedRampsAndIntegerDigitPair
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {indexType2 : Type}

open Classical in
def stepByClass {ι : Type} (cls : indexType2 → OnePoint K) (component2 : indexType2 → TriBits M) (y : ι → indexType2) (v : OnePoint K) : TriBits M :=
  if h : ∃ i, cls (y i) = v then component2 (y h.choose) else 0

open Classical in
def familyLimit {ι : Type} [Fintype ι] (cls : indexType2 → OnePoint K) (component2 : indexType2 → TriBits M) (y : ι → indexType2) : FrobeniusProjectiveFiltration p M :=
  projectiveLimit p (Finset.univ.image (cls ∘ y)) (stepByClass cls component2 y)

variable {p}

theorem stepByClass_apply {ι : Type} {cls : indexType2 → OnePoint K} (component2 : indexType2 → TriBits M) {y : ι → indexType2}
    (hy : Function.Injective (cls ∘ y)) (i : ι) : stepByClass cls component2 y (cls (y i)) = component2 (y i) := by
  classical
  have h : ∃ i', cls (y i') = cls (y i) := ⟨i, rfl⟩
  unfold stepByClass
  rw [dif_pos h]
  have hi : h.choose = i := hy h.choose_spec
  rw [hi]

open Classical in
theorem sum_image_stepByClass {ι : Type} [Fintype ι] {cls : indexType2 → OnePoint K} (component2 : indexType2 → TriBits M) {y : ι → indexType2}
    (hy : Function.Injective (cls ∘ y)) (f : OnePoint K → TriBits M → ℝ) :
    ∑ v ∈ Finset.univ.image (cls ∘ y), f v (stepByClass cls component2 y v) = ∑ i, f (cls (y i)) (component2 (y i)) := by
  classical
  rw [Finset.sum_image (fun a _ b _ h => hy h)]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, stepByClass_apply component2 hy i]

open Classical in
theorem dist_familyLimit_erase_le {ι : Type} [Fintype ι] [DecidableEq ι] {cls : indexType2 → OnePoint K} (component2 : indexType2 → TriBits M) {y : ι → indexType2}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (familyLimit p cls component2 y) (familyLimit p cls component2 fun i : {i // i ≠ i₀} => y i) ≤ norm2 (component2 (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → indexType2 := fun i => y i with hy'
  have hInj : Function.Injective (cls ∘ y') := fun a b h => Subtype.ext (hy h)
  set N := Finset.univ.image (cls ∘ y) with hN
  set N' := Finset.univ.image (cls ∘ y') with hN'
  set z' : OnePoint K → TriBits M := fun v => if v = cls (y i₀) then 0 else stepByClass cls component2 y v with hz'
  have hnot : cls (y i₀) ∉ N' := by
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp, not_exists]
    intro i hi
    exact i.2 (hy hi)
  have hNInsert : N = insert (cls (y i₀)) N' := by
    ext v
    simp only [N, N', Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i = i₀
      · left; rw [h]
      · right; exact ⟨⟨i, h⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨i₀, rfl⟩
      · exact ⟨i, rfl⟩
  have hZEq : ∀ v ∈ N', z' v = stepByClass cls component2 y' v := by
    intro v hWitness
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp] at hWitness
    obtain ⟨i, rfl⟩ := hWitness
    have hNonzero : cls (y' i) ≠ cls (y i₀) := fun h => i.2 (hy h)
    simp only [z', if_neg hNonzero]
    rw [stepByClass_apply component2 hInj i]
    exact stepByClass_apply component2 hy (i : ι)
  have h0 : z' (cls (y i₀)) = 0 := by simp [z']
  have hEval : ∀ ξ : FrobeniusProjectiveFiltration p M, ProjectiveFiltration.filtrationScore N z' ξ = ProjectiveFiltration.filtrationScore N' (stepByClass cls component2 y') ξ := by
    intro ξ
    unfold ProjectiveFiltration.filtrationScore
    rw [hNInsert, Finset.sum_insert hnot, h0, ProjectiveFiltration.local_pairing_zero_left, zero_add,
      Finset.sum_congr rfl fun v hWitness => by rw [hZEq v hWitness]]
  have H := projective_limit_condition p N (stepByClass cls component2 y)
  have H' := projective_limit_condition p N' (stepByClass cls component2 y')
  have H'' : ProjectiveFiltration.IsSupportingFiltration N z' (projectiveLimit p N' (stepByClass cls component2 y')) :=
    ⟨H'.fin, fun ξ hξ => (hEval ξ).le.trans (H'.le ξ hξ), (hEval _).trans H'.eq⟩
  refine (H.dist_le2 H'').trans (le_of_eq ?_)
  rw [hNInsert, Finset.sum_insert hnot, h0]
  rw [Finset.sum_eq_zero (fun v hWitness => ?_), add_zero]
  · rw [stepByClass_apply component2 hy i₀]
    rfl
  · have hNonzero : v ≠ cls (y i₀) := fun h => hnot (h ▸ hWitness)
    simp [z', if_neg hNonzero]

open Classical in
theorem norm_familyLimit_le_card_mul {ι : Type} [Fintype ι] (cls : indexType2 → OnePoint K) {component2 : indexType2 → TriBits M} (y : ι → indexType2) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hCover18 : ∀ θ, norm2 (component2 θ) ≤ ℓ) : norm2 (familyLimit p cls component2 y) ≤ Fintype.card ι * ℓ := by
  classical
  unfold familyLimit
  rw [norm_projective_limit_eq_fiber p _ _ OnePoint.infty]
  refine (norm_supportFiberLimit_le p _ _ _).trans ?_
  have h1 : ∀ v ∈ Finset.univ.image (cls ∘ y), norm2 (stepByClass cls component2 y v) ≤ ℓ := by
    intro v _
    unfold stepByClass
    split_ifs
    · exact hCover18 _
    · simpa using hℓ
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((Finset.univ.image (cls ∘ y)).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  exact mul_le_mul_of_nonneg_right hc hℓ

theorem expect_update_expect_eq {Θ : Type} [Fintype Θ] [Nonempty Θ] {k : ℕ} (j : Fin k) (F : (Fin k → Θ) → ℝ) :
    (𝔼 x : Fin k → Θ, 𝔼 θ : Θ, F (Function.update x j θ)) = 𝔼 x : Fin k → Θ, F x := by
  classical
  let e : (Fin k → Θ) × Θ ≃ (Fin k → Θ) × Θ :=
    { toFun := fun q => (Function.update q.1 j q.2, q.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : (∑ q : (Fin k → Θ) × Θ, F (Function.update q.1 j q.2)) = ∑ q : (Fin k → Θ) × Θ, F q.1 :=
    Equiv.sum_comp e (fun q => F q.1)
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hΘ : (Fintype.card Θ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, h1]
  rw [← Finset.mul_sum]
  field_simp

end ZeroEstimates
