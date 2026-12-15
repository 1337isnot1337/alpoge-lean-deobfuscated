/- Reading edition
Splits layered digit sums at a threshold into minimum and excess profiles, proving the
resulting identities for single and vector inputs using shear equivalences and
nondegeneracy.
-/

module
public import P.AuxiliaryBounds.T.TruncatedProfileMeetIdentity
public import P.AuxiliaryBounds.C.CoordinatePairCorrectionModel
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
import P.AuxiliaryBounds.B.BoxSumControlledApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}


private theorem nondegenerate_pair_shears {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 (fun ω => E ω + E' ω) E') ∧ Uniform2 (pair2 E fun ω => -(E ω + E' ω)) := by
  refine ⟨DigitPartitions.nondegenerate_pair_add_left hE, ?_⟩
  have hf : Function.Involutive (fun x : ZMod (p ^ n) × ZMod (p ^ n) => (x.1, -(x.1 + x.2))) := by
    intro x
    ext <;> simp
  have h := DigitPartitions.nondegenerate_comp_bijective hE hf.bijective
  convert h using 1
  funext ω
  rfl

private theorem decreasing_min_const (ha : IsDecreasingProfile n a) (θ : ℝ≥0) : IsDecreasingProfile n (fun i μ => min (a i μ) θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem decreasing_sub_const (ha : IsDecreasingProfile n a) (θ : ℝ≥0) : IsDecreasingProfile n (fun i μ => a i μ - θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem min_add_sub_eq (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    ((fun i μ => min (a i μ) θ) + fun i μ => a i μ - θ) = a := by
  funext i μ
  simp only [Pi.add_apply]
  rcases le_total (a i μ) θ with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem blockMinGram_min_sub (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    blockMinGram p n (fun i μ => min (a i μ) θ) (fun i μ => a i μ - θ) =
      (θ : ℝ) * mass2 p n (fun i μ => a i μ - θ) := by
  simp only [blockMinGram, mass2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [AuxiliaryTheory.CoordinateModels.weightInner, AuxiliaryTheory.CoordinateModels.weightMass]
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [ZeroEstimates.cut2, Set.indicator]
  split_ifs
  · rcases le_total (a i μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · simp [min_eq_right h]
  · simp

omit [W.IsDense] in
private theorem partition_add_neg_eq (E E' : SampleDomain → ZMod (p ^ n)) :
    partitionValue W (fun ω => E ω + -(E ω + E' ω)) = partitionValue W E' := by
  have h : (fun ω => E ω + -(E ω + E' ω)) = fun ω => -E' ω := funext fun ω => by abel
  rw [h]
  exact partitionElement_eq_of_refines (fun ω ω' hω => by simp [hω]) (fun ω ω' hω => by simpa using hω)

private theorem sum_quadratic_terms_le {A B C frame6 gx gy hMax2 my f f' t u : ℝ} (h1 : A + t * (hMax2 + t * f) ≤ B)
    (h2 : gx + t * hMax2 + (u ^ 2 * f' + u * my) + C ≤ A) (h3 : u * my + frame6 ≤ C) (h4 : gy ≤ frame6) :
    gx + t ^ 2 * f + 2 * t * hMax2 + (gy + u ^ 2 * f' + 2 * u * my) ≤ B := by
  nlinarith

private theorem nonpos_of_squeeze {l r d : ℝ} (_hd : 0 ≤ d) (h1 : l ≤ r) (h2 : r ≤ (l + r - d ^ 2) / 2) : d ≤ 0 := by
  nlinarith

private theorem exists_orthogonal_cone_family {τ : Type} [Fintype τ] [DecidableEq τ] {G : SampleDomain → τ → ZMod (p ^ n)} (hG : Uniform2 G) :
    ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧ (∀ α x, Cone (S.generators2 n (fun ω => G ω α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, InFixedPolar x ∧ Invariant2 G x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.generators2 n (fun ω => G ω α)) x → Cone (S.generators2 n (fun ω => G ω α')) x' →
        pairing2 x x' = 0 :=
  S.exists_flat_subcone_orthogonal_cones (E := fun α ω => G ω α) hG

omit [W.IsDense] in
private theorem nondegenerate_coord7 {τ : Type} [Fintype τ] [DecidableEq τ] {G : SampleDomain → τ → ZMod (p ^ n)} (hG : Uniform2 G)
    (α : τ) : Uniform2 fun ω => G ω α :=
  ((nondegenerate_family_iff (E := fun α ω => G ω α)).1 hG).1 α

private def shearPairEquiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def prodArrowEquivSumArrow : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private def pairProdEquiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [W.IsDense] in
private theorem nondegenerate_pair_coord2 {E E' : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 (pair2 E E')) (α : σ) :
    Uniform2 (pair2 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

theorem weighted_sum_add_partition_split (ha : IsDecreasingProfile n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ admissibleInterval p, a 0 μ ≤ T) {E' : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E E')) :
    (layeredDigitSum S n a (fun ω => E ω + E' ω) ⊞₂ θ • partitionValue W E') ⊞₂ T • partitionValue W E =
      (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂
        (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E') := by
  obtain ⟨hpX, hIndepPair⟩ := nondegenerate_pair_shears hE
  have hMinCone := decreasing_min_const ha θ
  have hSubCone := decreasing_sub_const ha θ
  have hENondegenerate : Uniform2 E := hE.of_pair_left
  have hNondegEPrime : Uniform2 E' := hE.snd
  have hNondegX : Uniform2 (fun ω => E ω + E' ω) := hpX.of_pair_left
  have hIndep : Indep E E' := hE.linear_independent_of_cover
  have hSumIndep : Indep (fun ω => E ω + E' ω) E' := hpX.linear_independent_of_cover
  have hPolarE : InFixedPolar (partitionValue W E) := polar_partitionElement hENondegenerate.1
  have hFixE : Invariant2 E (partitionValue W E) := partitionElement_fixedByStabilizer hENondegenerate.1
  have hPolarEPrime : InFixedPolar (partitionValue W E') := polar_partitionElement hNondegEPrime.1
  have hFixEPrime : Invariant2 E' (partitionValue W E') := partitionElement_fixedByStabilizer hNondegEPrime.1
  have hStabSum := stabilizer_fixed_closed_subcone (X := W.M.F) (fun ω => E ω + E' ω)
  have hStabE := stabilizer_fixed_closed_subcone (X := W.M.F) E
  have hStabEPrime := stabilizer_fixed_closed_subcone (X := W.M.F) E'
  have hFixSmulE : Invariant2 E (T • partitionValue W E) := hStabE.1.smul T _ hFixE
  have hFixSmulEPrime : Invariant2 E' (θ • partitionValue W E') := hStabEPrime.1.smul θ _ hFixEPrime
  have hxE := And.intro ((equivariant_polar_layered_digit_sum S hMinCone).outputNode E hENondegenerate) ((equivariant_polar_layered_digit_sum S hMinCone).eqv.perm_apply_eq_of_fixes_torsion hENondegenerate)
  have hSumMin := And.intro ((equivariant_polar_layered_digit_sum S hMinCone).outputNode _ hNondegX) ((equivariant_polar_layered_digit_sum S hMinCone).eqv.perm_apply_eq_of_fixes_torsion hNondegX)
  have hSumSub := And.intro ((equivariant_polar_layered_digit_sum S hSubCone).outputNode _ hNondegX) ((equivariant_polar_layered_digit_sum S hSubCone).eqv.perm_apply_eq_of_fixes_torsion hNondegX)
  have hEPrimeSub := And.intro ((equivariant_polar_layered_digit_sum S hSubCone).outputNode E' hNondegEPrime) ((equivariant_polar_layered_digit_sum S hSubCone).eqv.perm_apply_eq_of_fixes_torsion hNondegEPrime)
  have hPolarSum : InFixedPolar (layeredDigitSum S n a fun ω => E ω + E' ω) := (equivariant_polar_layered_digit_sum S ha).outputNode _ hNondegX
  have hGenE2 : AuxiliaryTheory.CoordinateModels.Cone (S.generators2 n E) (partitionValue W E) := AuxiliaryTheory.CoordinateModels.Cone.gen (Or.inr (Or.inr rfl))
  have hGenEPrime2 : AuxiliaryTheory.CoordinateModels.Cone (S.generators2 n E') (partitionValue W E') := AuxiliaryTheory.CoordinateModels.Cone.gen (Or.inr (Or.inr rfl))
  have hPolarBox := (S.generator_cone_flat_polar_and_fixed hENondegenerate).2 _ (AuxiliaryTheory.CoordinateModels.Cone.box (layered_digit_sum_mem_cone S hMinCone) (AuxiliaryTheory.CoordinateModels.Cone.smul T hGenE2))
  have hPolarBoxTwo := (S.generator_cone_flat_polar_and_fixed hENondegenerate).2 _
    (AuxiliaryTheory.CoordinateModels.Cone.box (AuxiliaryTheory.CoordinateModels.Cone.box (layered_digit_sum_mem_cone S hMinCone) (AuxiliaryTheory.CoordinateModels.Cone.smul T hGenE2)) (layered_digit_sum_mem_cone S hMinCone))
  have hPolarBoxPrime := (S.generator_cone_flat_polar_and_fixed hNondegEPrime).2 _
    (AuxiliaryTheory.CoordinateModels.Cone.box (layered_digit_sum_mem_cone S hSubCone (E := E')) (AuxiliaryTheory.CoordinateModels.Cone.smul θ hGenEPrime2))
  have hSplitEq : layeredDigitSum S n a (fun ω => E ω + E' ω) =
      layeredDigitSum S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂
        layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := weighted_sum_add S hMinCone hSubCone hNondegX
    rwa [min_add_sub_eq] at h
  have hRegroupEq : layeredDigitSum S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂ θ • partitionValue W E' =
      layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E' :=
    layeredDigitSum_shift_absorbed S id hMinCone (fun μ _ => min_le_right _ _) hENondegenerate hIndep
  have hRegroupSub : layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • partitionValue W E =
      layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ T • partitionValue W E := by
    have h := layeredDigitSum_shift_absorbed S id hSubCone (ϱ := T) (fun μ hμ => tsub_le_self.trans (hT μ hμ)) hNondegEPrime hIndep.symm
    have hX : (fun ω => E' ω + id (E ω)) = fun ω => E ω + E' ω := funext fun ω => add_comm _ _
    rwa [hX] at h
  have hFixEq : stabilizerProj E (layeredDigitSum S n a (fun ω => E ω + E' ω) ⊞₂ θ • partitionValue W E') =
      layeredDigitSum S n (fun i μ => min (a i μ) θ) E := by
    have h := projected_shift_eq_of_pair (W := W) (equivariant_polar_layered_digit_sum S ha).eqv θ hIndepPair
    rw [meet_layeredDigitSum_eq_truncated S ha θ hENondegenerate, layered_digit_sum_neg S ha hNondegX, partition_add_neg_eq] at h
    exact h.symm
  have hGramLe : pairing2 (layeredDigitSum S n a (fun ω => E ω + E' ω) ⊞₂ θ • partitionValue W E') (partitionValue W E) ≤
      pairing2 (layeredDigitSum S n (fun i μ => min (a i μ) θ) E) (partitionValue W E) := by
    rw [← hFixEq]
    exact (subcone_projection_estimates hStabE.1 hStabE.2 _).2.2.1 _ hFixE
  have Hp : layeredDigitSum S n a (fun ω => E ω + E' ω) ⊞₂ θ • partitionValue W E' =
      (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') ⊞₂
        layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := (indep_product_formulas hSumIndep hSumMin.1 hSumSub.1 (by rw [← hSplitEq]; exact hPolarSum) hSumMin.2 hSumSub.2 hFixSmulEPrime hStabEPrime.1.zero).2.2
    rw [box_zero, box_zero] at h
    rw [hSplitEq, ← h, hRegroupEq]
  have hRegroup : (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂
        (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E') =
      (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') ⊞₂
        (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • partitionValue W E) := by
    have h := (indep_product_formulas hIndep hxE.1 (hPolarE.smul T) hPolarBox.1 hxE.2 hFixSmulE hFixSmulEPrime hEPrimeSub.2).2.2
    rw [box_comm (layeredDigitSum S n (fun i μ => a i μ - θ) E'), ← h, box_comm (T • partitionValue W E), hRegroupSub]

  have hPolarFixE := (S.generator_cone_flat_polar_and_fixed hENondegenerate).1
  have hPolarFixEPrime := (S.generator_cone_flat_polar_and_fixed hNondegEPrime).1
  have hMinMem : layeredDigitSum S n (fun i μ => min (a i μ) θ) E ∈ {z | AuxiliaryTheory.CoordinateModels.Cone (S.generators2 n E) z} := layered_digit_sum_mem_cone S hMinCone
  have hSmulMemE : T • partitionValue W E ∈ {z | AuxiliaryTheory.CoordinateModels.Cone (S.generators2 n E) z} := AuxiliaryTheory.CoordinateModels.Cone.smul T hGenE2
  have mF : partitionValue W E ∈ {z | AuxiliaryTheory.CoordinateModels.Cone (S.generators2 n E) z} := hGenE2
  have hSubMem : layeredDigitSum S n (fun i μ => a i μ - θ) E' ∈ {z | AuxiliaryTheory.CoordinateModels.Cone (S.generators2 n E') z} := layered_digit_sum_mem_cone S hSubCone (E := E')
  have hSmulMemEPrime : θ • partitionValue W E' ∈ {z | AuxiliaryTheory.CoordinateModels.Cone (S.generators2 n E') z} := AuxiliaryTheory.CoordinateModels.Cone.smul θ hGenEPrime2
  have e1 : norm2 (layeredDigitSum S n (fun i μ => min (a i μ) θ) E) ^ 2 = blockMinGram p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) := by rw [← inner_self, gram_layered_digit_sum S hMinCone hMinCone hENondegenerate]
  have e2 : norm2 (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = blockMinGram p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← inner_self, gram_layered_digit_sum S hSubCone hSubCone hNondegX]
  have hNormSqSub : norm2 (layeredDigitSum S n (fun i μ => a i μ - θ) E') ^ 2 = blockMinGram p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← inner_self, gram_layered_digit_sum S hSubCone hSubCone hNondegEPrime]
  have hGramMin : pairing2 (partitionValue W E) (layeredDigitSum S n (fun i μ => min (a i μ) θ) E) = mass2 p n (fun i μ => min (a i μ) θ) := gram_partition_layered_sum_eq_mass S hMinCone hENondegenerate
  have hGramSub : pairing2 (partitionValue W E') (layeredDigitSum S n (fun i μ => a i μ - θ) E') = mass2 p n (fun i μ => a i μ - θ) := gram_partition_layered_sum_eq_mass S hSubCone hNondegEPrime
  have hGramZero : pairing2 (layeredDigitSum S n (fun i μ => min (a i μ) θ) E) (partitionValue W E') = 0 := by
    simpa using DigitPartitions.gram_box_indep hIndep hxE.1 hxE.2 hStabEPrime.1.zero hFixEPrime
  have hGramMixed : pairing2 (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) = (θ : ℝ) * mass2 p n (fun i μ => a i μ - θ) := by
    rw [← hRegroupEq, box_comm, DigitPartitions.gram_box_indep hSumIndep.symm (hPolarEPrime.smul θ) hFixSmulEPrime hSumMin.2 hSumSub.2, gram_layered_digit_sum S hMinCone hSubCone hNondegX,
      blockMinGram_min_sub]
  have hGramOrtho : pairing2 (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E') = 0 := by
    simpa using DigitPartitions.gram_box_indep hIndep hPolarBox.1 hPolarBox.2 hStabEPrime.1.zero hPolarBoxPrime.2
  have hGramTotal : pairing2 ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂ (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E')) (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') = pairing2 (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) (layeredDigitSum S n (fun i μ => min (a i μ) θ) E) + pairing2 (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E') (θ • partitionValue W E') :=
    (indep_product_formulas hIndep hPolarBox.1 hxE.1 hPolarBoxTwo.1 hPolarBox.2 hxE.2 hPolarBoxPrime.2 hFixSmulEPrime).2.1
  have hGramMinGram : pairing2 (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) (layeredDigitSum S n (fun i μ => min (a i μ) θ) E) = blockMinGram p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) * mass2 p n (fun i μ => min (a i μ) θ) := by
    rw [inner_comm, hPolarFixE.add _ hMinMem _ hSmulMemE _ hMinMem, inner_self, e1, inner_smul_right2, inner_comm, hGramMin]
  have hGramSmul : pairing2 (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E') (θ • partitionValue W E') = (θ : ℝ) ^ 2 * norm2 (partitionValue W E') ^ 2 + (θ : ℝ) * mass2 p n (fun i μ => a i μ - θ) := by
    rw [inner_comm, hPolarFixEPrime.add _ hSubMem _ hSmulMemEPrime _ hSmulMemEPrime, inner_smul_left2, hGramSub, inner_smul_smul, inner_self]
    ring
  have hBlockLe : blockMinGram p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) ≤ pairing2 (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • partitionValue W E) := by
    have h1 := inner_box_left_of_compatible (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • partitionValue W E)
    have h2 : 0 ≤ pairing2 (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • partitionValue W E) := by
      rw [inner_smul_right2]
      exact mul_nonneg T.2 (gram_layered_digit_sum_nonneg S hSubCone hNondegX (Invariant2.fixed_by_finite_coord_stabilizer hFixE hENondegenerate.1))
    rw [inner_self, e2] at h1
    linarith
  have hGramMass : pairing2 ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂ (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E')) (partitionValue W E) = mass2 p n (fun i μ => min (a i μ) θ) + (T : ℝ) * norm2 (partitionValue W E) ^ 2 := by
    rw [box_comm, DigitPartitions.gram_box_indep hIndep.symm hPolarBoxPrime.1 hPolarBoxPrime.2 hPolarBox.2 hFixE, inner_comm, hPolarFixE.add _ hMinMem _ hSmulMemE _ mF, hGramMin,
      inner_smul_right2, inner_self]
  have n1 : norm2 (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ^ 2 = blockMinGram p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * norm2 (partitionValue W E) ^ 2 + 2 * (T : ℝ) * mass2 p n (fun i μ => min (a i μ) θ) := by
    rw [normOf_box_sq, e1, normOf_smul, inner_smul_right2, inner_comm, hGramMin]
    ring
  have hNormSqSubSmul : norm2 (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E') ^ 2 = blockMinGram p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * norm2 (partitionValue W E') ^ 2 + 2 * (θ : ℝ) * mass2 p n (fun i μ => a i μ - θ) := by
    rw [normOf_box_sq, hNormSqSub, normOf_smul, inner_smul_right2, inner_comm, hGramSub]
    ring
  have nR : norm2 ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂ (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E')) ^ 2 = blockMinGram p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * norm2 (partitionValue W E) ^ 2 + 2 * (T : ℝ) * mass2 p n (fun i μ => min (a i μ) θ) +
      (blockMinGram p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * norm2 (partitionValue W E') ^ 2 + 2 * (θ : ℝ) * mass2 p n (fun i μ => a i μ - θ)) := by
    rw [normOf_box_sq, n1, hNormSqSubSmul, hGramOrtho]
    ring
  have hNormSqMinSmul : norm2 (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') ^ 2 = blockMinGram p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * norm2 (partitionValue W E') ^ 2 := by
    rw [normOf_box_sq, e1, normOf_smul, inner_smul_right2, hGramZero]
    ring
  have hNormSqComb : norm2 ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') ⊞₂ layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = blockMinGram p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * norm2 (partitionValue W E') ^ 2 + blockMinGram p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + 2 * ((θ : ℝ) * mass2 p n (fun i μ => a i μ - θ)) := by
    rw [normOf_box_sq, hNormSqMinSmul, e2, hGramMixed]
  have hGramCombLe : pairing2 ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') ⊞₂ layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (partitionValue W E) ≤ mass2 p n (fun i μ => min (a i μ) θ) := by
    rw [← Hp]
    exact hGramLe.trans (by rw [inner_comm, hGramMin])
  have hNormCombLe : norm2 (((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') ⊞₂ layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • partitionValue W E) ^ 2 ≤ norm2 ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂ (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E')) ^ 2 := by
    rw [normOf_box_sq, hNormSqComb, normOf_smul, inner_smul_right2, nR]
    nlinarith [mul_le_mul_of_nonneg_left hGramCombLe T.2]
  have hNormLeGram : norm2 ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂ (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E')) ^ 2 ≤ pairing2 (((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') ⊞₂ layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • partitionValue W E) ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂ (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E')) := by
    have h1 := inner_box_left_of_compatible ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂ (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E')) ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') ⊞₂ layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • partitionValue W E)
    have h2 := inner_box_left_of_compatible ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂ (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E')) (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))
    have h3 := inner_box_left_of_compatible (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • partitionValue W E)
    rw [← hRegroup] at h3
    rw [inner_smul_right2, hGramMass] at h1
    rw [hGramTotal, hGramMinGram, hGramSmul] at h2
    rw [inner_comm (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E'), hGramMixed] at h3
    rw [inner_comm (((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • partitionValue W E') ⊞₂ layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • partitionValue W E), nR]
    rw [inner_comm ((layeredDigitSum S n (fun i μ => min (a i μ) θ) E ⊞₂ T • partitionValue W E) ⊞₂ (layeredDigitSum S n (fun i μ => a i μ - θ) E' ⊞₂ θ • partitionValue W E')) (layeredDigitSum S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))] at h2
    exact sum_quadratic_terms_le h1 h2 h3 hBlockLe
  rw [Hp]
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  unfold pairing2 at hNormLeGram
  exact nonpos_of_squeeze dist_nonneg hNormCombLe hNormLeGram

theorem vector_layeredSum_threshold_split (hA : ∀ α, IsDecreasingProfile n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ admissibleInterval p, A α 0 μ ≤ T)
    {F F' : SampleDomain → σ → ZMod (p ^ n)} (hF : Uniform2 (pair2 F F')) :
    (coneSum2 S n A (fun ω => F ω + F' ω) ⊞₂ θ • partitionValue W F') ⊞₂ T • partitionValue W F =
      (coneSum2 S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • partitionValue W F) ⊞₂
        (coneSum2 S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • partitionValue W F') := by
  classical
  have hFstNondeg : Uniform2 F := hF.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(x, 0), rfl⟩)
  have hSndNondeg : Uniform2 F' := hF.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(0, x), rfl⟩)
  have hNondegMap : Uniform2 fun ω => shearPairEquiv (F ω, F' ω) := hF.comp (uniform_fibers_equiv shearPairEquiv)
  have hNondegCons : Uniform2 fun ω => prodArrowEquivSumArrow (F ω, F' ω) := hF.comp (uniform_fibers_equiv prodArrowEquivSumArrow)
  have hNondegOp : Uniform2 fun ω => pairProdEquiv (F ω, F' ω) := hF.comp (uniform_fibers_equiv pairProdEquiv)
  have hPairIndep : mutuallyIndep (fun α ω => (F ω α, F' ω α)) :=
    ((nondegenerate_family_iff (E := fun α ω => (F ω α, F' ω α))).1 hNondegOp).2
  obtain ⟨ℒ, hLatticeSub, hmem, hN, -⟩ := exists_orthogonal_cone_family S hNondegMap
  obtain ⟨ℒ', hSubLattice, hMem, hN', -⟩ := exists_orthogonal_cone_family S hNondegCons
  have hNondegX : ∀ α, Uniform2 fun ω => F ω α + F' ω α := fun α => nondegenerate_coord7 hNondegMap (Sum.inl α)
  have hCoordNondeg : ∀ α, Uniform2 fun ω => F ω α := fun α => nondegenerate_coord7 hFstNondeg α
  have hCoordNondegPrime : ∀ α, Uniform2 fun ω => F' ω α := fun α => nondegenerate_coord7 hSndNondeg α
  have hPartitionSum : partitionValue W F = coneSum Finset.univ fun α => partitionValue W fun ω => F ω α :=
    partition_element_eq_box_sum_of_fibres (e := fun α ω => F ω α) hFstNondeg Finset.univ fun ω ω' => by simp [funext_iff]
  have hPartitionSumPrime : partitionValue W F' = coneSum Finset.univ fun α => partitionValue W fun ω => F' ω α :=
    partition_element_eq_box_sum_of_fibres (e := fun α ω => F' ω α) hSndNondeg Finset.univ fun ω ω' => by simp [funext_iff]
  have hSumMemL : ∀ α, layeredDigitSum S n (A α) (fun ω => F ω α + F' ω α) ∈ ℒ := fun α =>
    hmem (Sum.inl α) _ (layered_digit_sum_mem_cone S (hA α))
  have hSmulMemL2 : ∀ α, θ • partitionValue W (fun ω => F' ω α) ∈ ℒ := fun α =>
    hLatticeSub.smul θ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hMinMemL : ∀ α, layeredDigitSum S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ∈ ℒ' := fun α =>
    hMem (Sum.inl α) _ (layered_digit_sum_mem_cone S (decreasing_min_const (hA α) θ))
  have hSmulFMem : ∀ α, T • partitionValue W (fun ω => F ω α) ∈ ℒ' := fun α =>
    hSubLattice.smul T _ (hMem (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hSubMemL : ∀ α, layeredDigitSum S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ∈ ℒ' := fun α =>
    hMem (Sum.inr α) _ (layered_digit_sum_mem_cone S (decreasing_sub_const (hA α) θ))
  have hSmulPrimeMem : ∀ α, θ • partitionValue W (fun ω => F' ω α) ∈ ℒ' := fun α =>
    hSubLattice.smul θ _ (hMem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hL : ∀ α, (layeredDigitSum S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • partitionValue W (fun ω => F' ω α)) ⊞₂
        T • partitionValue W (fun ω => F ω α) =
      (layeredDigitSum S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • partitionValue W (fun ω => F ω α)) ⊞₂
        (layeredDigitSum S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • partitionValue W (fun ω => F' ω α)) := fun α =>
    weighted_sum_add_partition_split S (E := fun ω => F ω α) (E' := fun ω => F' ω α) (hA α) (hT α) (nondegenerate_pair_coord2 hF α)
  have hSumDetermined : ∀ α, determinedBy (fun ω => F ω α + F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact congrArg₂ (· + ·) h.1 h.2
  have hFstDetermined : ∀ α, determinedBy (fun ω => F ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1
  have hSndDetermined : ∀ α, determinedBy (fun ω => F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2
  have hx : ∀ α, InFixedPolar (layeredDigitSum S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • partitionValue W (fun ω => F' ω α)) ∧
      Invariant2 (fun ω => (F ω α, F' ω α))
        (layeredDigitSum S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • partitionValue W (fun ω => F' ω α)) := fun α =>
    ⟨(hN _ (hLatticeSub.box _ (hSumMemL α) _ (hSmulMemL2 α))).1,
      (stabilizer_fixed_closed_subcone (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.box _
        (Invariant2.mono ((equivariant_polar_layered_digit_sum S (hA α)).eqv.perm_apply_eq_of_fixes_torsion (hNondegX α)) (hSumDetermined α)) _
        ((stabilizer_fixed_closed_subcone (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul θ _
          (Invariant2.mono (partitionElement_fixedByStabilizer (hCoordNondegPrime α).1) (hSndDetermined α)))⟩
  have hV : ∀ α, InFixedPolar (T • partitionValue W (fun ω => F ω α)) ∧ Invariant2 (fun ω => (F ω α, F' ω α)) (T • partitionValue W (fun ω => F ω α)) :=
    fun α => ⟨(polar_partitionElement (hCoordNondeg α).1).smul T,
      (stabilizer_fixed_closed_subcone (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul T _ (Invariant2.mono (partitionElement_fixedByStabilizer (hCoordNondeg α).1) (hFstDetermined α))⟩
  have hs : ∀ α, InFixedPolar ((layeredDigitSum S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • partitionValue W (fun ω => F' ω α)) ⊞₂
      T • partitionValue W (fun ω => F ω α)) := fun α => by
    rw [hL α]
    exact (hN' _ (hSubLattice.box _ (hSubLattice.box _ (hMinMemL α) _ (hSmulFMem α)) _ (hSubLattice.box _ (hSubMemL α) _ (hSmulPrimeMem α)))).1
  have hApplied := box_sum_add_smul_box_sum_of_indep hPairIndep hx hV hs 1
  simp only [one_smul] at hApplied
  have hRegroupEq2 : (coneSum2 S n A (fun ω => F ω + F' ω) ⊞₂ θ • partitionValue W F') ⊞₂ T • partitionValue W F =
      coneSum Finset.univ fun α => (layeredDigitSum S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • partitionValue W (fun ω => F' ω α)) ⊞₂
        T • partitionValue W (fun ω => F ω α) := by
    rw [← hApplied, hPartitionSum, hPartitionSumPrime, smul_box_sum, smul_box_sum]
    congr 1
    exact (hLatticeSub.finsetBoxSum_box (u := fun α => layeredDigitSum S n (A α) (fun ω => F ω α + F' ω α))
      (v := fun α => θ • partitionValue W (fun ω => F' ω α)) (fun α _ => hSumMemL α) (fun α _ => hSmulMemL2 α)).symm
  have hSplitEq2 : (coneSum2 S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • partitionValue W F) ⊞₂
        (coneSum2 S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • partitionValue W F') =
      coneSum Finset.univ fun α =>
        (layeredDigitSum S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • partitionValue W (fun ω => F ω α)) ⊞₂
          (layeredDigitSum S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • partitionValue W (fun ω => F' ω α)) := by
    rw [hPartitionSum, hPartitionSumPrime, smul_box_sum, smul_box_sum]
    simp only [coneSum2]
    rw [← hSubLattice.finsetBoxSum_box (u := fun α => layeredDigitSum S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α))
        (v := fun α => T • partitionValue W (fun ω => F ω α)) (fun α _ => hMinMemL α) (fun α _ => hSmulFMem α),
      ← hSubLattice.finsetBoxSum_box (u := fun α => layeredDigitSum S n (fun i μ => A α i μ - θ) (fun ω => F' ω α))
        (v := fun α => θ • partitionValue W (fun ω => F' ω α)) (fun α _ => hSubMemL α) (fun α _ => hSmulPrimeMem α),
      ← hSubLattice.finsetBoxSum_box (fun α _ => hSubLattice.box _ (hMinMemL α) _ (hSmulFMem α)) (fun α _ => hSubLattice.box _ (hSubMemL α) _ (hSmulPrimeMem α))]
  rw [hRegroupEq2, hSplitEq2]
  exact finsetBoxSum_congr fun α _ => hL α

end ZeroEstimates.Cone
