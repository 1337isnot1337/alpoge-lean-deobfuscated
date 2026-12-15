/- Reading edition
Relates lifted generator actions to residue linear maps, shows they preserve primitivity,
and computes generator actions on tagged rows to prove pullback of orbit frame
combinations along integer matrices.
-/

module

public import P.Zeta.F.FrameCombinationLawStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.L.LevelFunctionsAndMixedDigitLifts
public import P.PrimeCoordinates.W.WeightedCombinationsAndPencilSteps
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def reduceWittVector (v : WittCoordinateVector p) : ℕ →₀ PrimeFieldClosure p := v.mapRange WittVector.constantCoeff (map_zero _)

private def residueHom4 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PrimeFieldClosure p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PrimeFieldClosure p)

private def residueAction (g : LinearGroup p m) : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.linearCombination (PrimeFieldClosure p) fun l => (g.1 (basisVector l)).mapRange (residueHom4 p m) (map_zero _)

private theorem residue_hom_apply (x : ZMod (p ^ (m + 1))) : residueHom4 p m x = (x.val : PrimeFieldClosure p) := by
  rw [residueHom4, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem residue_action_map_range (g : LinearGroup p m) (a : LevelVector p m) :
    residueAction g (a.mapRange (residueHom4 p m) (map_zero _)) = (g.1 a).mapRange (residueHom4 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, residueAction, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : LevelVector p m) = c • basisVector l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem residue_action_inv_apply (g : LinearGroup p m) (x : ℕ →₀ PrimeFieldClosure p) : residueAction g⁻¹ (residueAction g x) = x := by
  have : (residueAction g⁻¹).comp (residueAction g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : residueAction g (Finsupp.single l c) = c • (g.1 (basisVector l)).mapRange (residueHom4 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, residue_action_map_range]
    have : (g⁻¹).1 (g.1 (basisVector l)) = basisVector l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) => f x) this

private theorem reduce_witt_vector_lifted_action (g : LinearGroup p m) (v : WittCoordinateVector p) : reduceWittVector (liftedGeneratorAction g v) = residueAction g (reduceWittVector v) := by
  unfold reduceWittVector
  rw [residueAction, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    liftedGeneratorAction]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, liftLevelVector, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, residue_hom_apply]

private theorem is_primitive_iff_reduction_ne_zero (v : WittCoordinateVector p) : v.IsPrimitive3 ↔ reduceWittVector v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : WittRing2 p →+* PrimeFieldClosure p)).ne_zero
    exact this (by simpa [reduceWittVector] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [reduceWittVector] using hl)⟩

private theorem is_primitive_lifted_generator_action2 (g : LinearGroup p m) {v : WittCoordinateVector p} (hWitness : v.IsPrimitive3) : (liftedGeneratorAction g v).IsPrimitive3 := by
  rw [is_primitive_iff_reduction_ne_zero] at hWitness ⊢
  intro h
  rw [reduce_witt_vector_lifted_action] at h
  exact hWitness (by rw [← residue_action_inv_apply g (reduceWittVector v), h, map_zero])

private theorem positive_index_embedding_ne_zero {A : Type} [Fintype A] (k : A) : positiveIndexEmbedding A k ≠ 0 := Nat.succ_ne_zero _

private theorem embed_witt_row_apply_embedding {A : Type} [Fintype A] (r : A → WittRing2 p) (k : A) : embedWittRow r (positiveIndexEmbedding A k) = r k := by
  classical
  simp [embedWittRow, Finsupp.finsetSum_apply, Finsupp.single_apply, (positiveIndexEmbedding A).injective.eq_iff]

private theorem embed_witt_row_eq_zero_off_range {A : Type} [Fintype A] (r : A → WittRing2 p) {l : ℕ} (hl : ∀ k, positiveIndexEmbedding A k ≠ l) :
    embedWittRow r l = 0 := by
  classical
  simp [embedWittRow, Finsupp.finsetSum_apply, hl]

private theorem is_primitive_embed_frame_row {A σ : Type} [Fintype A] {w : Matrix σ A (WittRing2 p)} (hw : HasIndependentResidueRows w) (α : σ) :
    (embedWittRow (w α)).IsPrimitive3 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨positiveIndexEmbedding A k, by rw [embed_witt_row_apply_embedding]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem pow_dvd_val_sub_int_cast (n : ℤ) :
    (p : WittRing2 p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittRing2 p) - (n : WittRing2 p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittRing2 p) = (((n : ZMod (p ^ (m + 1))).val : ℤ) : WittRing2 p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : WittRing2 p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem embedded_basis_sum_apply_embedding {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (basisVector (positiveIndexEmbedding A γ) : LevelVector p m)) (positiveIndexEmbedding A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (positiveIndexEmbedding A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem embedded_basis_sum_apply_of_not_mem_range {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ} (hl : ∀ β, positiveIndexEmbedding A β ≠ l) :
    (∑ γ, c γ • (basisVector (positiveIndexEmbedding A γ) : LevelVector p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem lifted_generator_action_embed_witt_row (g : LinearGroup p m) {A : Type} [Fintype A] (r : A → WittRing2 p) :
    liftedGeneratorAction g (embedWittRow r) = ∑ k, r k • liftLevelVector (g.1 (basisVector (positiveIndexEmbedding A k))) := by
  rw [liftedGeneratorAction, embedWittRow, ← Finsupp.sum_finsetSum_index (h := fun l x => x • liftLevelVector (g.1 (basisVector l))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section PairingTheory
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : LinearGroup p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (basisVector (positiveIndexEmbedding A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (basisVector (positiveIndexEmbedding A' β) : LevelVector p m))
include hg

private theorem lifted_action_embed_row_eq_zero_off_range (r : A → WittRing2 p) {l : ℕ} (hl : ∀ β, positiveIndexEmbedding A' β ≠ l) : liftedGeneratorAction g (embedWittRow r) l = 0 := by
  rw [lifted_generator_action_embed_witt_row, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, liftLevelVector, Finsupp.mapRange_apply, hg, embedded_basis_sum_apply_of_not_mem_range _ hl]
  simp

private theorem lifted_action_embed_row_congr_matrix_mul (w : Matrix σ A (WittRing2 p)) (α : σ) :
    (liftedGeneratorAction g (embedWittRow (w α))).CompatibleOrder (m + 1) (embedWittRow ((w * L.map (Int.cast : ℤ → WittRing2 p)) α)) := by
  intro l
  by_cases hl : ∃ β, positiveIndexEmbedding A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [embed_witt_row_apply_embedding, Matrix.mul_apply, lifted_generator_action_embed_witt_row, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, liftLevelVector, Finsupp.mapRange_apply, hg, embedded_basis_sum_apply_embedding, Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (pow_dvd_val_sub_int_cast _) _
  · simp only [not_exists] at hl
    rw [lifted_action_embed_row_eq_zero_off_range g L hg _ hl, embed_witt_row_eq_zero_off_range _ hl, sub_zero]
    exact dvd_zero _
end PairingTheory

theorem realized_combination_integral_pullback : RealizedCombinationIntegralPullback := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a hZ hLocMap hw
  obtain ⟨g, hGFirst, hGSecond, hg⟩ := names p m Z L hZ hLocMap
  have image : ∀ k, rename2 (coordinateRenaming m Z) (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector (positiveIndexEmbedding A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, coordForm, PrimeCoordinates.MixedLift.direct_sum_transpose_mul_form]
    funext ω
    simp only [rename2, Function.comp_apply, PrimeCoordinates.ratio_scalar_descends]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z hZ β]
    rfl
  unfold realizedCombination
  rw [PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  refine congrArg _ (funext fun α => ?_)
  rw [PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have hMapZero : embedWittRow (w α) 0 = 0 := embed_witt_row_eq_zero_off_range _ positive_index_embedding_ne_zero
  have hvU := is_primitive_embed_frame_row hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, embedWittRow (w α) l ≠ 0 →
      rename2 (coordinateRenaming m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (coordForm (Function.Embedding.refl ℕ) (basisVector l : LevelVector p m)) =
        rename2 (coordinateRenaming m Z) (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, positiveIndexEmbedding A k = l := by
      by_contra hn
      exact hl (embed_witt_row_eq_zero_off_range _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ hLocMap k, image k]
  rw [move p W D S U lam m hU hI ok R (coordinateRenaming m Z) _ g (embedWittRow (w α)) _ hMapZero hvU hj hGFirst hGSecond compat,
    R.Λ.congr _ _ _ (lifted_action_embed_row_eq_zero_off_range g L hg _ positive_index_embedding_ne_zero) (embed_witt_row_eq_zero_off_range _ positive_index_embedding_ne_zero)
      (is_primitive_lifted_generator_action2 g hvU) hj (lifted_action_embed_row_congr_matrix_mul g L hg w α)]

end ZetaTheory.WittFrameConstruction.WittCoordinates2
