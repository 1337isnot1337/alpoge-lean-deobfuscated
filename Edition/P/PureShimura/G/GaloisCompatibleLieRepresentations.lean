/- Reading edition
Defines Galois-compatible traceless representations of a structure-constant Lie algebra
with Hermitian-form and sign conditions, proves conjugation identities for coordinate
maps, and assembles generator data into such a representation.
-/

import P.PureShimura.M.MinusculeWeightOrbitBounds
import P.PureShimura.S.StarStructureOnChevalleyGenerators
import P.PureShimura.C.CayleyChartComplexProjectors
import P.PureShimura.G.GaloisConjugateFrameTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.M
open Matrix Complex PureShimura2.Lie PureShimura2.L PureShimura2.Top PureShimura2.Top.U
open scoped ComplexOrder
variable {n r : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : TriBits} {A : Matrix (Fin r) (Fin r) ℤ}

structure DegreeCompatible (L : LieLattice2 n) (J : Vec2 n ℝ) (E : TriBits) (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ
  h : ι → ℂ
  lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  tr : ∀ x, (ρ x).trace = 0
  partitionEntropy : ∀ k p q, ρ (Pi.single k 1) p q ∈ E
  hm : ∀ p, h p ∈ E ∧ star (h p) = h p
  fiberPerm : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x : Vec2 n ℂ, (∀ σ : ℂ ≃+* ℂ, ρ (σ ∘ x) = 0) → x = 0
  third_joint_of_generation_and_bounds : ∀ σ : ℂ ≃+* ℂ, ∃ (a η : ℝ) (ε : ι → ℝ), η ≠ 0 ∧ (∀ p, (ε p = 1 ∨ ε p = -1) ∧ 0 < η * ε p * (σ (h p)).re) ∧
    (2 : ℂ) • (ρ (σ.symm ∘ permutationTags J)).map σ = diagonal fun p => I * (a + ε p)

def G (_ : LieLattice2 n) := Vec2 n ℂ
instance : LieRing (G L) := hModLoc L ℂ
instance : LieAlgebra ℂ (G L) := la L ℂ
instance : FiniteDimensional ℂ (G L) := inferInstanceAs (FiniteDimensional ℂ (Vec2 n ℂ))
variable (L) in
def starConj : G L →ₛₗ[starRingEnd ℂ] G L := (starLinearEquiv ℂ : Vec2 n ℂ ≃ₗ⋆[ℂ] Vec2 n ℂ).toLinearMap
section
variable (σ : ℂ ≃+* ℂ) (x z : Vec2 n ℂ)
theorem comp_ad_mulVec : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem comp_smul2 (c : ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem comp_symm_comp : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem symm_comp_comp : σ.symm ∘ σ ∘ x = x := funext fun _ => σ.symm_apply_apply _
theorem comp_zero2 : σ ∘ (0 : Vec2 n ℂ) = 0 := funext fun _ => map_zero σ
theorem star_ofReal (y : Vec2 n ℝ) : star (permutationTags y) = permutationTags y := funext fun _ => conj_ofReal _
variable {σ x z} in
theorem symm_eigenvector_of_eigenvector {l : ℂ} (h : ad L ℂ x *ᵥ σ ∘ z = l • σ ∘ z) : ad L ℂ (σ.symm ∘ x) *ᵥ z = σ.symm l • z := by
  simpa only [comp_ad_mulVec, comp_smul2, symm_comp_comp] using congrArg (σ.symm ∘ ·) h
end
theorem degree_closure_realization (x y : G L) : starConj L ⁅x, y⁆ = ⁅starConj L x, starConj L y⁆ := comp_ad_mulVec starRingAut x y
theorem starConj_starConj (x : G L) : starConj L (starConj L x) = x := star_star (R := Vec2 n ℂ) x
theorem det_ne_zero_of_cartan (h : eligible A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  obtain ⟨v, a, b⟩ := exists_vecMul_eq_zero_iff.2 z
  have := p.dotProduct_mulVec_pos a
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, b, zero_dotProduct] at this
  exact this.false
theorem exists_two_values_of_diff_le_one {ι : Type} [Finite ι] {ν : ι → ℤ} (h : ∀ p q, ν p - ν q ≤ 1) : ∃ k, ∀ p, ν p = k ∨ ν p = k + 1 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  · obtain ⟨q, a⟩ := Finite.exists_min ν
    exact ⟨ν q, fun p => by have := a p; have := h p q; omega⟩
theorem map_linear_combination (φ : ℂ →ₗ[E] ℂ) {κ : Type} [Fintype κ] {a : κ → ℂ} (h : ∀ k, a k ∈ E) (x : κ → ℂ) :
    φ (∑ k, a k * x k) = ∑ k, a k * φ (x k) :=
  (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => φ.map_smul ⟨_, h k⟩ _)
theorem functional_comp_ad_mulVec (φ : ℂ →ₗ[E] ℂ) {y : Vec2 n ℂ} (h : ∀ k, y k ∈ E) (x : Vec2 n ℂ) : φ ∘ (ad L ℂ y *ᵥ x) = ad L ℂ y *ᵥ φ ∘ x :=
  funext fun i => map_linear_combination φ (fun j => by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)) x
theorem prod_neg_one_pow_eq_pow_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [Finset.prod_insert m, Finset.sum_insert m, ih, zpow_add₀ (by norm_num)]

namespace EndomorphismLevelData
variable (P : RationalSlTwoFrame L J E A ⊤)
include P
theorem gen (W : Submodule ℂ (Vec2 n ℂ)) (a : Lie.Sub L W) (b : ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ P.e i ∈ W) (x) : x ∈ W :=
  P.gen.2 ⟨a, b⟩ (mem_span_iff_functionals.2 fun _ => trivial)
theorem hCompat7 (cm : IsSpecialPoint E) (i) : P.c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (P.mem i).1
  have b : star (P.e i k) = P.c i * P.f i k := congrFun (P.mem i).2.2 k
  rw [eq_div_of_mul_eq (right_ne_zero_of_mul (b ▸ star_ne_zero.2 a)) b.symm]
  exact div_mem (cm.2.2 starRingAut _ ((P.mem i).2.1 k).1).1 ((P.mem i).2.1 k).2
theorem isFormula_set_eq (cm : IsSpecialPoint E) (σ : ℂ ≃+* ℂ) (i) : star (σ ∘ P.e i) = σ (P.c i) • σ ∘ P.f i := by
  rw [← comp_smul2, ← (P.mem i).2.2]
  exact funext fun k => (cm.2.2 σ _ ((P.mem i).2.1 k).1).2.symm
theorem progression2 (cm : IsSpecialPoint E) (σ : ℂ ≃+* ℂ) : (∀ i, σ (P.c i) ≠ 0 ∧ star (σ (P.c i)) = σ (P.c i) ∧
    starConj L (σ ∘ P.f i) = (σ (P.c i))⁻¹ • σ ∘ P.e i) ∧ IsTranslationBound (L := G L) A (fun i => σ ∘ P.e i) fun i => σ ∘ P.f i :=
  real_ceiling_bound (starConj L) degree_closure_realization starConj_starConj (isFormula_set_eq P cm σ) P.isActiveSlot.1.two (U.EndomorphismLevelData.discriminant_ne_zero_of_adjoint P σ) (fun i j => by
    have := congrArg (σ ∘ ·) (P.rel i j).1
    simp only [monoElt, comp_ad_mulVec] at this
    exact this.trans (funext fun k => map_zsmul σ _ _)) fun i j d =>
    (comp_ad_mulVec σ _ _).symm.trans ((congrArg (σ ∘ ·) ((P.rel i j).2 d)).trans (comp_zero2 σ))
theorem basisThreePointLimit (cm : IsSpecialPoint E) (σ : ℂ ≃+* ℂ) (i) : ad L ℂ (permutationTags J) *ᵥ σ ∘ P.f i = -(I * P.μ σ i) • σ ∘ P.f i :=
  bracket_f_of_star_fixed (starConj L) degree_closure_realization (isFormula_set_eq P cm σ) (progression2 P cm σ).1 (star_ofReal J) (by simp) (P.third_joint_of_generation_and_bounds σ i)
variable (hIndexJ : J ∈ periodPoints2 L) (cm : IsSpecialPoint E)
include hIndexJ cm
theorem top (x : G L) : ∃ y ∈ toFamily2 (L := G L) P.e P.f, x - y ∈ matrixCentralizer (L := G L) P.e P.f := by
  have : LieAlgebra.IsKilling ℂ (G L) := isKilling_of_period L ℂ hIndexJ
  have k := P.defectIdeal (toFamily2 (L := G L) P.e P.f).toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) (generators_mem_toFamily2 (L := G L))
  refine eq_top_of_base_and_generator_mem (L := G L) (gen P (toFamily2 (L := G L) P.e P.f).normalizer.toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) fun σ i =>
    norm2 (L := G L) fun j => ⟨k σ i j, ?_⟩) x
  have s := (progression2 P cm (RingEquiv.refl ℂ)).1
  have := star_mem_generated (starConj L) degree_closure_realization (fun i => (P.mem i).2.2) s (k (σ.trans starRingAut) i j)
  replace this : ad L ℂ (star (star (σ ∘ P.e i))) *ᵥ star (P.e j) ∈ (toFamily2 (L := G L) P.e P.f).toSubmodule := (degree_closure_realization _ _ ▸ this :)
  rw [star_star, (P.mem j).2.2, mulVec_smul] at this
  exact (Submodule.smul_mem_iff _ (s j).1).1 this
theorem signMatrix (σ : ℂ ≃+* ℂ) (i) : 0 < (-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i := by
  have q : (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(killingMatrix2 L ℂ * (1 + (2 : ℂ) • ad L ℂ (permutationTags J) ^ 2)) := by
    rw [killing_complexify, ad_complexify, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
    simp only [map_neg, map_mul, map_add, map_one, map_pow]
  have a := signOf (starConj L) degree_closure_realization (isFormula_set_eq P cm σ) (progression2 P cm σ).1 (progression2 P cm σ).2 P.isActiveSlot.1.two (U.EndomorphismLevelData.discriminant_ne_zero_of_adjoint P σ) (star_ofReal J) (killingForm ℂ (G L))
    (LieModule.traceForm_apply_lie_apply ℂ _ _) (fun (y : Vec2 n ℂ) d => by
      have := (q ▸ pos_coeff hIndexJ.2).dotProduct_mulVec_pos d
      rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] at this
      exact this.trans_eq (congrArg _ (killingForm_eq_killingMatrix L ℂ _ _).symm)) (P.third_joint_of_generation_and_bounds σ i)
  have b := congrArg (· *ᵥ σ ∘ P.e i) (ad_complex_cube hIndexJ)
  simp only [pow_three, ← mulVec_mulVec, show ad L ℂ (permutationTags J) *ᵥ _ = _ from P.third_joint_of_generation_and_bounds σ i, mulVec_smul, neg_mulVec, smul_smul,
    ← neg_smul] at b
  have d : ((P.μ σ i * ((P.μ σ i - 1) * (P.μ σ i + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ (U.EndomorphismLevelData.discriminant_ne_zero_of_adjoint P σ i) b - ((P.μ σ i : ℂ) ^ 3 * (I * I - 1) + P.μ σ i) * I_mul_I
  have := (pos_iff.1 a).1
  simp only [Int.cast_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at d
  rcases d with d | d | d <;> rw [d] at this ⊢ <;> norm_num at this ⊢ <;> simpa using this
end EndomorphismLevelData

theorem exists_rep_of_generator_data {κ : Type} [Fintype κ] {e f : Fin r → Vec2 n ℂ} (ρ : Vec2 n ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (m : ∀ i, (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ (∀ p q, ρ (e i) p q ∈ E) ∧ ∀ p q, ρ (f i) p q ∈ E)
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ρ x = 0)
    (top : ∀ x : G L, ∃ y ∈ toFamily2 (L := G L) e f, x - y ∈ matrixCentralizer (L := G L) e f) (l p q) : ρ (Pi.single l 1) p q ∈ E := by
  let W : Submodule ℂ (Vec2 n ℂ) := ⟨⟨⟨{x | ∀ φ : ℂ →ₗ[E] ℂ, ρ (φ ∘ x) = (ρ x).map φ}, fun {x y} u v φ => by
    rw [map_add, Matrix.map_add _ φ.map_add, ← u, ← v, ← map_add]; exact congrArg ρ (funext fun k => φ.map_add _ _)⟩, fun φ => by
    rw [map_zero, Matrix.map_zero _ φ.map_zero, ← ρ.map_zero]; exact congrArg ρ (funext fun k => φ.map_zero)⟩, fun c x u φ => by
    rw [map_smul]; exact u (φ ∘ₗ LinearMap.mul E ℂ c)⟩
  have k : ∀ y : Vec2 n ℂ, (∀ k, y k ∈ E) → (∀ p q, ρ y p q ∈ E) → y ∈ W ∧ ∀ x ∈ W, ad L ℂ y *ᵥ x ∈ W := fun y b c => by
    have u : ∀ φ : ℂ →ₗ[E] ℂ, ∀ v ∈ E, φ v = φ 1 * v := fun φ v m => by
      simpa [mul_comm] using map_linear_combination φ (κ := Unit) (fun _ => m) 1
    refine ⟨fun φ => ((congrArg ρ (funext fun k => u φ _ (b k))).trans (ρ.map_smul (φ 1) y)).trans
      (Matrix.ext fun p q => (u φ _ (c p q)).symm), fun x m φ => ?_⟩
    rw [functional_comp_ad_mulVec φ b, lie, m, lie]
    ext p q
    simp only [Matrix.sub_apply, map_apply, map_sub, mul_apply, mul_comm (ρ x _ _), mul_comm (φ _), map_linear_combination φ (c p),
      map_linear_combination φ fun k => c k q]
  have hFstBound := fun i => k _ (fun l => ((m i).1 l).1) (m i).2.1
  have hSndBound := fun i => k _ (fun l => ((m i).1 l).2) (m i).2.2
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap E ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := all (L := G L) top W (fun (x : Vec2 n ℂ) a φ => by
    have u : ∀ y : Vec2 n ℂ, (∀ k, y k ∈ E) → ad L ℂ x *ᵥ y = 0 → ad L ℂ (φ ∘ x) *ᵥ y = 0 := fun y b c => by
      rw [ad_mul_vec_antisymm, neg_eq_zero] at c ⊢
      rw [← functional_comp_ad_mulVec φ b, c]; exact funext fun _ => φ.map_zero
    rw [z x a, Matrix.map_zero _ φ.map_zero]
    exact z _ fun i => ⟨u _ (fun l => ((m i).1 l).1) (a i).1, u _ (fun l => ((m i).1 l).2) (a i).2⟩)
    (fun i => ⟨(hFstBound i).1, (hSndBound i).1⟩) (fun i x a => ⟨(hFstBound i).2 x a, (hSndBound i).2 x a⟩) (Pi.single l 1 : Vec2 n ℂ) (Algebra.linearMap E ℂ ∘ₗ φ)
  have hSingleId : (Algebra.linearMap E ℂ ∘ₗ φ) ∘ (Pi.single l 1 : Vec2 n ℂ) = (Pi.single l 1 : Vec2 n ℂ) := funext fun j => by
    rw [Function.comp, Pi.single_apply]; split_ifs
    exacts [congrArg Subtype.val (LinearMap.congr_fun hφ 1), map_zero _]
  exact Set.mem_of_eq_of_mem (congrFun₂ ((congrArg ρ hSingleId).symm.trans this) p q) (φ _).2

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem rep (P : RationalSlTwoFrame L J E A ⊤) (hIndexJ : J ∈ periodPoints2 L) (cm : IsSpecialPoint E) (exists_fourth_roots : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ Nonempty (DegreeCompatible L J E s) := by
  have : LieAlgebra.IsKilling ℂ (G L) := isKilling_of_period L ℂ hIndexJ
  obtain ⟨ϖ, ⟨hMem, w⟩, hSpec⟩ := exists_fourth_roots
  have d := det_ne_zero_of_cartan P.isActiveSlot.1
  have t := P.isActiveSlot.1.two
  obtain ⟨s, a, hSpec2, hA⟩ := exists_finite_invariant_family d w
  have r' := raising_satisfies_relations t P.isActiveSlot.1.neg hSpec2 hA
  have top := EndomorphismLevelData.top P hIndexJ cm
  obtain ⟨sf, progression2⟩ : _ ∧ IsTranslationBound (L := G L) A P.e P.f := EndomorphismLevelData.progression2 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := progression2.exists_matrix_rep d t ne r' raising_conjTranspose_eq_transpose top
  have o := (a 0).2 .z
  have ne' : ∀ i, IsRelated s i ≠ 0 := fun i => (P.isActiveSlot.1.con {i | IsRelated s i ≠ 0} ((Function.ne_iff.1 hMem).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (raising_bracket_self_diagonal t hSpec2 hA i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have hBasisEntriesMemE : ∀ i p q, IsRelated s i p q ∈ E := fun i p q => by rw [IsRelated, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, ⟨0, o⟩, ⟨⟨ρ, _, lie, trace_eq_zero (L := G L) top lie val z, exists_rep_of_generator_data ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (hBasisEntriesMemE i p q), fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (hBasisEntriesMemE i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (EndomorphismLevelData.hCompat7 P cm i))) _, ?_⟩, fiberPerm (starConj L) degree_closure_realization starConj_starConj (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => eq_zero_of_ad_eq_zero hIndexJ (ext_of_mulVec_single fun l => (EndomorphismLevelData.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩⟩⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [monoElt, base_scale_input, u, v, ad_zero, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : Vec2 n ℂ) := congrArg (fun w : Vec2 n ℂ => σ ∘ w)
      (nsmul_eq_zero_of_mem_kernel (L := G L) top lie val progression2 r' d t ne ne' (b σ.symm) i).1
    rwa [comp_ad_mulVec, comp_symm_comp, comp_zero2] at this
  obtain ⟨q, hq⟩ := exists_rat_diagonal_rep (L := G L) (x := σ.symm ∘ permutationTags J) lie val z progression2 d (raising_bracket_self_diagonal t hSpec2 hA) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(symm_eigenvector_of_eigenvector (P.third_joint_of_generation_and_bounds σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (symm_eigenvector_of_eigenvector (EndomorphismLevelData.basisThreePointLimit P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := exists_two_values_of_diff_le_one (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (hSpec _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (EndomorphismLevelData.signMatrix P hIndexJ cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((EndomorphismLevelData.progression2 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prod_neg_one_pow_eq_pow_sum, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
end PureShimura2.LT.M
