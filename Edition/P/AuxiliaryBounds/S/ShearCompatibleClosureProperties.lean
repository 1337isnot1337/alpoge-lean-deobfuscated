/- Reading edition
Characterizes shear compatibility by odd coordinate avoidance, polar orthogonality and
shear fixedness, and proves closure under group action, addition, nonnegative scaling,
averaging and fibre interpolation of compatible points.
-/

module

public import P.AuxiliaryBounds.S.ShearSymmetryOfLevelSums

import P.PrimeCoordinates.F.FibreInterpolationOrthogonality

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (On2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
export _root_.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry (fibreInterp_box_add projective_op_congr fibre_interp_add_const_smul)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.RepresentsWithOpposite
export _root_.AuxiliaryTheory.PrimeCoordinates.RepresentsWithOpposite (box_translation_interchange)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.RepresentsWithOpposite
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SupportedOn
export _root_.AuxiliaryTheory.PrimeCoordinates.SupportedOn (eval_pairing_cancels)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SupportedOn
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (prefixBarycenter partition_element_le_self map_barycenter_of_isometry_on)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {g g' : LinearGroup p j} {d : ℕ} {β β' : ℕ →₀ ℝ}
    {u u' : W.M.F}

theorem isShearCompatible_iff : IsShearInvariantLift d g β u ↔ SupportedAwayFromOddDigits p j u ∧
    MetricCone.Orthogonal2 (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) (indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) u ∧
    ∀ σ, IsCoordinateShear (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ weightedBoxSum W oddEmbedding g β) = u ⊞₂ weightedBoxSum
        W oddEmbedding g β := by
  have hFE : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (j + 1)) evenEmbedding d)).top W = partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := by
    rw [SignedDigitExpansion.decomposition_eq]; exact one_smul _ _
  unfold IsShearInvariantLift
  rw [hFE, (partition_index_opposite _).compatible_iff_params_ok]
  simp only [level_shear_iff_coordinate_shear]

theorem exists_common_supportedOn_avoiding_odd {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, SupportedAwayFromOddDigits p j (z i)) :
    ∃ I, (∀ i ∈ s, SupportedOn I (z i)) ∧ ∀ l, digitIndex (p ^ (j + 1)) (oddEmbedding l) ∉ I := by
  classical
  choose! I hI hO using h
  refine ⟨s.biUnion I, fun i hi => (hI i hi).mono (Finset.subset_biUnion_of_mem I hi),
      fun l hl => ?_⟩
  obtain ⟨i, hi, hl⟩ := Finset.mem_biUnion.1 hl
  exact hO i hi l hl

omit [Fact p.Prime] in
theorem eventually_supportedOn_and_support_subset (g : LinearGroup p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, finitaryLinearGroup.Support2 g d ∧ β.support ⊆ Finset.range d := by
  refine (finitaryLinearGroup.eventually_supportedOn g).and ((eventually_ge_atTop (β.support.sup id + 1)).mono ?_)
  intro d hd l hl
  exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hl) (Nat.lt_of_succ_le hd))

private theorem evenDigitIndex_not_mem_oddInitialCoordSet (q d l : ℕ) : digitIndex q (evenEmbedding l) ∉ initialCoordSet q oddEmbedding d := fun hl => by
  obtain ⟨l', -, e⟩ := mem_initial_coord_set_iff.1 hl
  exact even_embedding_ne_odd_embedding l l' (digitIndex_injective_iff.1 e).symm

theorem isShearCompatible_rho_smul_mul (hg : finitaryLinearGroup.Support2 g d) (hβ : β.support ⊆ Finset.range d) (hg' : finitaryLinearGroup.Support2 g' d)
    (hu : IsShearInvariantLift d g β u) :
    IsShearInvariantLift d (g' * g) β (rho2 _ evenEmbedding g' • u) := by
  have hMulLe60 := two_le_of_prime p j
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := isShearCompatible_iff.1 hu
  have hEvenGPrime := rho_renaming_of_supportedOn evenEmbedding hMulLe60 hg'
  have hOddActionFixesU : rho2 (p ^ (j + 1)) oddEmbedding g' • u = u := rho_smul_eq_self_of_supportedOn hI hO g'
  have hEvenActionFixesSignedSum : rho2 (p ^ (j + 1)) evenEmbedding g' • weightedBoxSum W oddEmbedding (g' * g) β = weightedBoxSum W oddEmbedding (g' * g) β := by
    rw [← rho_smul_signedCoordinateSum]
    exact rho_smul_eq_self_of_supportedOn ((supportedOn_initialCoordSet_signedSum hg hβ).renaming (rho_renaming_of_supportedOn oddEmbedding hMulLe60 hg'))
        (evenDigitIndex_not_mem_oddInitialCoordSet _ d) g'
  have key : rho2 (p ^ (j + 1)) evenEmbedding g' • u ⊞₂ weightedBoxSum W oddEmbedding (g' * g) β =
      (rho2 (p ^ (j + 1)) evenEmbedding g' * rho2 (p ^ (j + 1)) oddEmbedding g') • (u ⊞₂ weightedBoxSum W oddEmbedding g β) := by
    rw [mul_smul, smul_box2 (rho2 (p ^ (j + 1)) oddEmbedding g'), hOddActionFixesU, rho_smul_signedCoordinateSum, smul_box2, hEvenActionFixesSignedSum]
  obtain ⟨e1, e2⟩ := renaming_fixes_partition_and_index2 (W := W) hEvenGPrime
  refine isShearCompatible_iff.2 ⟨⟨I ∪ initialCoordSet (p ^ (j + 1)) evenEmbedding d,
    (hI.mono Finset.subset_union_left).renaming (hEvenGPrime.mono Finset.subset_union_right),
    fun l hl => (Finset.mem_union.1 hl).elim (hO l) (odd_digit_index_not_mem_even_initial_coords d l)⟩, ?_, fun σ hσ => ?_⟩
  · show pairing2 _ _ + pairing2 _ _ = 0
    rw [← e1, ← e2, inner_smul_smul2, inner_smul_smul2]
    exact hp
  · rw [key, ← mul_smul, IsCoordinateShear.commute_even_odd_rho hMulLe60 hσ hg', mul_smul, hs σ hσ]

variable [W.IsDense]

theorem mem_fiberStable_odd_of_avoidsOdd (h : SupportedAwayFromOddDigits p j u) (g : LinearGroup p j) : u ∈ IsFiberStable W oddEmbedding g := by
  obtain ⟨I, hI, hO⟩ := h
  exact mem_fiberStable_of_supportedOn_avoiding hI hO g

theorem orthogonal_partition_index_of_disjoint {I J : Finset CoordSlot} (h : SupportedOn I u) (hd : Disjoint J I) :
    MetricCone.Orthogonal2 (partitionValue W (restrictTo J)) (indexElement W J) u := by
  have eval_pairing_cancels : Filtration2.CancelsOnSteps (partitionValue W (restrictTo J)) (indexElement W J) u := fun t => cellSplit_of_disjointGenerated (SupportedOn.agreeOff h hd t)
  exact (partition_index_opposite J).compatible_iff_params_ok.1 eval_pairing_cancels

theorem shear_compatible_of_supported_and_fixed (h : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) u)
    (fix : ∀ σ, IsCoordinateShear (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ weightedBoxSum W oddEmbedding g β) = u ⊞₂
        weightedBoxSum W oddEmbedding g β) :
    IsShearInvariantLift d g β u :=
  ⟨⟨_, h, fun l => odd_digit_index_not_mem_even_initial_coords d l⟩, SupportedOn.eval_pairing_cancels h, fun σ hσ => fix σ (level_shear_iff_coordinate_shear.1 hσ)⟩

theorem gram_levelVector_le_sum_mul_mass {x : DigitFamily W (j + 1)} {m : ℝ} (hx : IsShearInvariantFamily x m) (hg : finitaryLinearGroup.Support2 g d)
    (hβ : β.support ⊆ Finset.range d) (hu : IsShearInvariantLift d g β u) :
    pairing2 (V evenEmbedding x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, hIndicator, hOddCondition⟩, hPartition, hFormula⟩ := isShearCompatible_iff.1 hu
  have hq := two_le_of_prime p j
  have : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := exists_coordinate_shear hq (Finset.range d)
  set T := weightedBoxSum W oddEmbedding g β with hTDef
  set evenV := ShearSymmetry.V evenEmbedding x 1 (Finset.range d)
  set oddV := ShearSymmetry.V oddEmbedding x 1 (Finset.range d)
  set blockExpr := partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))
  have hBlockBoxZero : MetricCone.box blockExpr (indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) = 0 := partition_index_opposite _
  have hdisj : Disjoint (initialCoordSet (p ^ (j + 1)) evenEmbedding d) (initialCoordSet (p ^ (j + 1)) oddEmbedding d) := disjoint_even_odd_initial_coords d d
  have h1 : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have hEvenVSupported : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) evenV := v_supported_on_initial_coords hx.symmetric2.eqv h1
  have hOddVSupported : SupportedOn (initialCoordSet (p ^ (j + 1)) oddEmbedding d) oddV := v_supported_on_initial_coords hx.symmetric2.eqv h1
  have hT : SupportedOn (initialCoordSet (p ^ (j + 1)) oddEmbedding d) T := supportedOn_initialCoordSet_signedSum hg hβ
  have hBoxPartition := hPartition.box hBlockBoxZero (orthogonal_partition_index_of_disjoint hT hdisj)
  have s1 : MetricCone.pairing2 evenV u ≤ MetricCone.pairing2 evenV (MetricCone.box u T) := by
    have := MetricCone.inner_box_left_of_compatible evenV u T
    linarith [gram_eq_zero_of_disjoint_support hdisj (v_in_fixed_polar hx.symmetric2) hEvenVSupported hT]
  have s2 : MetricCone.pairing2 evenV (MetricCone.box u T) = MetricCone.pairing2 (σ • evenV) (MetricCone.box u T) := by
    rw [← inner_smul_smul2 σ evenV (MetricCone.box u T), hFormula σ hσ]
  have hGramSumLe : MetricCone.pairing2 (MetricCone.box u T) (σ • evenV) + MetricCone.pairing2 (MetricCone.box u T) blockExpr ≤
      MetricCone.pairing2 (MetricCone.box u T) (MetricCone.box oddV blockExpr) := by
    rw [← shear_smul_even_v_box_partition_eq_odd hx hσ]; exact MetricCone.inner_box_left_of_compatible _ _ _
  have hGramBoxEq : MetricCone.pairing2 (MetricCone.box u T) (MetricCone.box oddV blockExpr) =
      MetricCone.pairing2 (MetricCone.box u T) oddV + MetricCone.pairing2 (MetricCone.box u T) blockExpr :=
    MetricCone.Orthogonal2.inner_box_left_of_compatible hBlockBoxZero (orthogonal_partition_index_of_disjoint hOddVSupported hdisj) hBoxPartition
  have hOddVEqAtG : oddV = ShearSymmetry.V oddEmbedding x g (Finset.range d) := v_one_eq_v_of_supported_on hx hg
  have hTBoxNegSumZero : MetricCone.box T (weightedBoxSum W oddEmbedding g (-β)) = 0 := by
    rw [hTDef, ← signedCoordinateSum_add, add_neg_cancel, signedCoordinateSum_zero]
  have hBoxConditionOnSet : ∀ z ∈ ShearSymmetry.IsFiberStable W oddEmbedding g, MetricCone.Orthogonal2 T (weightedBoxSum W oddEmbedding g (-β)) z := fun z hz => by
    unfold MetricCone.Orthogonal2
    rw [(representsWithOpposite_signedCoordinateSum oddEmbedding g β).inner_eq_integral_mul z hz, (representsWithOpposite_signedCoordinateSum oddEmbedding g (-β)).inner_eq_integral_mul z hz]
    simp [Finsupp.sum, Finsupp.support_neg, Finset.sum_neg_distrib]
  have hOddGramBoxAdd : MetricCone.pairing2 oddV (MetricCone.box u T) = MetricCone.pairing2 oddV u + MetricCone.pairing2 oddV T :=
    MetricCone.Orthogonal2.inner_box_left_of_compatible hTBoxNegSumZero (hBoxConditionOnSet u (mem_fiberStable_of_supportedOn_avoiding hIndicator hOddCondition g)) (hBoxConditionOnSet oddV (hOddVEqAtG ▸ v_mem_fiber_stable_set hx.symmetric2.eqv))
  have hOddGramUZero : MetricCone.pairing2 oddV u = 0 := gram_eq_zero_of_disjoint_support (disjoint_initialCoordSet hOddCondition d).symm (v_in_fixed_polar hx.symmetric2) hOddVSupported hIndicator
  have hOddGramTEqSumMulM : MetricCone.pairing2 oddV T = (β.sum fun _ b => b) * m := by rw [hOddVEqAtG]; exact gram_v_signed_coordinate_sum hx hβ
  rw [MetricCone.inner_comm (MetricCone.box u T) oddV] at hGramBoxEq
  rw [MetricCone.inner_comm (MetricCone.box u T) (σ • evenV)] at hGramSumLe
  linarith

theorem shear_compatible_box_add (hu : IsShearInvariantLift d g β u) (hu' : IsShearInvariantLift d g β' u') : IsShearInvariantLift d g (β + β') (u ⊞₂ u') := by
  have hUMemOddPolar := mem_fiberStable_odd_of_avoidsOdd hu.1 g
  have hUPrimeMemOddPolar := mem_fiberStable_odd_of_avoidsOdd hu'.1 g
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := isShearCompatible_iff.1 hu
  obtain ⟨⟨I', hI', hOddConditionPrime⟩, hp', hs'⟩ := isShearCompatible_iff.1 hu'
  refine isShearCompatible_iff.2 ⟨⟨I ∪ I', (supported_on_closed_subcone _).1.box _ (hI.mono Finset.subset_union_left) _
    (hI'.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (hO l) (hOddConditionPrime l)⟩,
    hp.box (partition_index_opposite _) hp', fun σ hσ => ?_⟩
  rw [signedCoordinateSum_add, ← RepresentsWithOpposite.box_translation_interchange tangentRealization_fiberStable (representsWithOpposite_signedCoordinateSum oddEmbedding g β) (representsWithOpposite_signedCoordinateSum oddEmbedding g β') hUMemOddPolar hUPrimeMemOddPolar,
    smul_box2, hs σ hσ, hs' σ hσ]

theorem isShearCompatible_nnreal_smul (hu : IsShearInvariantLift d g β u) (c : ℝ≥0) : IsShearInvariantLift d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := isShearCompatible_iff.1 hu
  refine isShearCompatible_iff.2 ⟨⟨I, fun σ I' hσ hd => by rw [smul_comm, hI σ I' hσ hd], hO⟩, hp.smul c,
      fun σ hσ => ?_⟩
  rw [signedCoordinateSum_nnreal_smul, ← smul_box, smul_comm, hs σ hσ]

private theorem uniform_weights_nonneg_sum_one (N : ℕ) :
    (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ (fun _ => 1 / (N + 1 : ℝ)) i) ∧
    ∑ i ∈ Finset.range (N + 1), (fun _ => 1 / (N + 1 : ℝ)) i = 1 :=
  ⟨fun _ _ => by positivity, by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp⟩

omit [W.IsDense] in
private theorem frobeniusLift_congr {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : prefixBarycenter u N = prefixBarycenter v N :=
  dist_le_zero.1 <|
    (CompleteCATZeroSpace.dist_barycenter_le _ _ u (uniform_weights_nonneg_sum_one N).1 (uniform_weights_nonneg_sum_one N).2 v).trans_eq <|
    Finset.sum_eq_zero fun i hi => by
      rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self, mul_zero]

theorem isShearCompatible_frobeniusLift {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, SupportedAwayFromOddDigits p j (z i))
    (hz : ∀ i ≤ N, IsShearInvariantLift d g β (z i)) :
    IsShearInvariantLift d g β (prefixBarycenter z N) := by
  obtain ⟨I, hI, hO⟩ := exists_common_supportedOn_avoiding_odd (s := Finset.range (N + 1)) fun i _ => off i
  obtain ⟨h0, h1⟩ := uniform_weights_nonneg_sum_one N
  refine isShearCompatible_iff.2 ⟨⟨I, barycenter_mem _ _ _ h0 h1 ((supported_on_closed_subcone I).1.closed_convex_nonempty (supported_on_closed_subcone I).2) hI, hO⟩,
    barycenter_mem _ _ _ h0 h1 (isClosedCone_compatible (partition_index_opposite (W := W) _)) fun i hi =>
      (isShearCompatible_iff.1 (hz i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).2.1, fun σ hσ => ?_⟩
  rw [(representsWithOpposite_signedCoordinateSum oddEmbedding g β).barycenter_box_right (fun i => mem_fiberStable_odd_of_avoidsOdd (off i) g),
    map_barycenter_of_isometry_on (f := (σ • ·)) (K := {y | MetricCone.Orthogonal2 0 0 y}) (isClosedCone_compatible (box_zero 0))
      (fun x _ y _ => dist_smul σ x y) (fun _ => by simp [MetricCone.Orthogonal2]) N]
  exact frobeniusLift_congr fun i hi => (isShearCompatible_iff.1 (hz i hi)).2.2 σ hσ

theorem representsWithOpposite_signedCoordinateSum_sum {τ : Type} (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    RepresentsWithOpposite (IsFiberStable W ι g) (weightedBoxSum W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * pairing2 z ((coordinateExpansion ι g l).top W) :=
  (representsWithOpposite_signedCoordinateSum ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem isShearCompatible_fibreInterp_sum {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, IsShearInvariantLift d g (β v) (z v)) (s) : IsShearInvariantLift d g (∑ v ∈ C, β v) (fibreInterp p C z s) := by
  obtain ⟨I, hI, hO⟩ := exists_common_supportedOn_avoiding_odd fun v hWitness => (hz v hWitness).1
  have hOddPolarFamily := fibreInterp_box_add (s := s) tangentRealization_fiberStable (fun v hWitness => mem_fiberStable_odd_of_avoidsOdd (hz v hWitness).1 g)
    (fun v => representsWithOpposite_signedCoordinateSum oddEmbedding g (β v)) (representsWithOpposite_signedCoordinateSum_sum oddEmbedding g C β)
  refine isShearCompatible_iff.2 ⟨⟨I, fun σ I' hσ hd => ?_, hO⟩,
    (fibre_interp_add_const_smul (partition_index_opposite _) fun v hWitness => (isShearCompatible_iff.1 (hz v hWitness)).2.1).1, fun σ hσ => ?_⟩
  · rw [smul_fibre_interp]; exact projective_op_congr fun v hWitness => hI v hWitness σ I' hσ hd
  · rw [← hOddPolarFamily, smul_fibre_interp]
    exact projective_op_congr fun v hWitness => (isShearCompatible_iff.1 (hz v hWitness)).2.2 σ hσ

theorem isShearCompatible_zero_of_avoidsLevel (h : SupportedAwayFromDigits p j u) : IsShearInvariantLift d g 0 u := by
  obtain ⟨I, hI, hO⟩ := h
  refine isShearCompatible_iff.2 ⟨⟨I, hI, fun l => hO _⟩, orthogonal_partition_index_of_disjoint hI (disjoint_initialCoordSet (fun l => hO _) d).symm,
      fun σ hσ => ?_⟩
  rw [signedCoordinateSum_zero, box_zero]
  refine hI σ _ hσ.1 (Finset.disjoint_left.2 fun n hn hb => ?_)
  obtain ⟨l, -, e | e⟩ := mem_both_iff.1 hb <;> exact hO _ (e ▸ hn)

private theorem nondegenerate_pair_even_odd_survivorForm (g : LinearGroup p j) (i : ℕ) : Uniform2 (pair2 (survivorForm evenEmbedding g i) (survivorForm oddEmbedding g i)) := by
  have hMulLe60 := two_le_of_prime p j
  obtain ⟨d, hg, hi⟩ := ((finitaryLinearGroup.eventually_supportedOn g).and (eventually_gt_atTop i)).exists
  have hs : (basisImage g i).support ⊆ Finset.range d := hg.2 i hi
  let e : Fin 2 ↪ ℕ := ⟨![evenEmbedding i, oddEmbedding i], fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (even_embedding_ne_odd_embedding i i) | exact absurd hab.symm (even_embedding_ne_odd_embedding i i)⟩
  have U : Uniform2 (pair2 (coord2 (p ^ (j + 1)) (evenEmbedding i)) (coord2 (p ^ (j + 1)) (oddEmbedding i))) :=
    nondegenerate_fin_two_iff_pair (E := fun α => coord2 (p ^ (j + 1)) (e α)) (nondegenerate_coord_family hMulLe60 e)
      (a := 0) (b := 1) (by decide)
  have key : pair2 (survivorForm evenEmbedding g i) (survivorForm oddEmbedding g i) = rename2 (rho2 (p ^ (j + 1)) evenEmbedding g * rho2 (p ^ (j + 1)) oddEmbedding g)
      (pair2 (coord2 (p ^ (j + 1)) (evenEmbedding i)) (coord2 (p ^ (j + 1)) (oddEmbedding i))) := by
    rw [rename_mul]
    show pair2 _ _ = pair2 (rename2 _ (rename2 _ (coord2 (p ^ (j + 1)) (evenEmbedding i))))
        (rename2 _ (rename2 _ (coord2 (p ^ (j + 1)) (oddEmbedding i))))
    rw [rename_coord_eq_self_of_not_mem (rho_renaming_of_supportedOn oddEmbedding hMulLe60 hg) (evenDigitIndex_not_mem_oddInitialCoordSet _ d i), rename_rho_coord
        hMulLe60, rename_rho_coord hMulLe60,
      Renaming.rename_eq_of_disjoint (rho_renaming_of_supportedOn evenEmbedding hMulLe60 hg) (disjoint_even_odd_initial_coords d d) (linear_form_dependsOn_initial oddEmbedding hs)]
  rw [key]
  exact Uniform2.rename2 U _

theorem shear_compatible_single (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) {x : DigitFamily W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • partitionValue W E) : IsShearInvariantLift d g (Finsupp.single i ϱ) (x (survivorForm evenEmbedding g i)) := by
  have hs : (basisImage g i).support ⊆ Finset.range d := hg.2 i hi
  have hEvenCoordMem := nondegenerate_survivorForm evenEmbedding g i
  refine shear_compatible_of_supported_and_fixed (Invariant2.supported_on_of_depends_on (fun σ hσ => by rw [hx σ _ hEvenCoordMem, hσ]) (linear_form_dependsOn_initial evenEmbedding hs))
      fun σ hσ => ?_
  rw [signedCoordinateSum_single_nnreal, smul_box2, hx σ _ hEvenCoordMem, smul_comm, smul_partitionElement σ (nondegenerate_survivorForm oddEmbedding g i).1,
      IsCoordinateShear.rename_tripleForm_even_eq_add_odd hσ hs,
    IsCoordinateShear.rename_tripleForm_odd_eq hσ hs]
  exact hle _ _ (nondegenerate_pair_even_odd_survivorForm g i)

private theorem isShearCompatible_signedCoordinateSum_finset {g : LinearGroup p j} {d : ℕ} (hg : finitaryLinearGroup.Support2 g d) (γ : ℕ → ℝ≥0)
    (s : Finset ℕ)
    (hs : s ⊆ Finset.range d) :
    IsShearInvariantLift d g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))
        (weightedBoxSum W evenEmbedding g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, signedCoordinateSum_zero]
    exact isShearCompatible_zero_of_avoidsLevel ⟨∅, fun σ _ _ _ => action_zero σ, fun _ => Finset.notMem_empty _⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, signedCoordinateSum_add]
    refine shear_compatible_box_add ?_ (ih ((Finset.subset_insert a s).trans hs))
    have one := shear_compatible_single hg (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))) (x := partitionValue W)
      (partitionElement_equivariant (W := W)) (ϱ := 1) (by simpa only [one_smul] using partition_element_le_self (W := W))
    have := isShearCompatible_nnreal_smul one (γ a)
    rw [signedCoordinateSum_single_nnreal]
    simpa only [Finsupp.smul_single, NNReal.coe_one, smul_eq_mul, mul_one] using this

private theorem isShearCompatible_negOnes_indexElement {g : LinearGroup p j} {d : ℕ} (hg : finitaryLinearGroup.Support2 g d) :
    IsShearInvariantLift d g (∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ))
        (indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := by
  have hl : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) (indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := by
    simpa [SignedDigitExpansion.On2, SignedDigitExpansion.copySupport, SignedDigitExpansion.neg2] using
        (SignedDigitExpansion.on_top (W := W) (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (j + 1)) evenEmbedding d))).2
  refine shear_compatible_of_supported_and_fixed hl fun σ hσ => ?_
  rw [(signedCoordinateSum_range_ones_and_negOnes hg).2, ← indexElement_disjoint_union (disjoint_even_odd_initial_coords d d)]
  exact (renaming_fixes_partition_and_index2 (W := W) (I := initialCoordSet (p ^ (j + 1)) evenEmbedding d ∪ initialCoordSet (p ^ (j + 1)) oddEmbedding d) hσ.1).2

theorem isShearCompatible_signedCoordinateSum (hg : finitaryLinearGroup.Support2 g d) (hβ : β.support ⊆ Finset.range d) : IsShearInvariantLift d g β
    (weightedBoxSum W evenEmbedding g β) := by
  classical
  set c : ℝ := ∑ l ∈ Finset.range d, |β l| with hc
  have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l ((β l + c).toNNReal : ℝ) +
      ((c.toNNReal : ℝ≥0) : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ) := by
    ext l
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, smul_eq_mul]
    by_cases hl : l < d
    · have : |β l| ≤ c := Finset.single_le_sum (f := fun l => |β l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hl)
      rw [ite_eq_left hl, ite_eq_left hl, Real.coe_toNNReal _ (by linarith [neg_abs_le (β l)]),
          Real.coe_toNNReal _ c0]
      ring
    · rw [ite_eq_right hl, ite_eq_right hl, mul_zero, add_zero]
      exact Finsupp.notMem_support_iff.1 fun hm => hl (Finset.mem_range.1 (hβ hm))
  rw [split, signedCoordinateSum_add, signedCoordinateSum_nnreal_smul, (signedCoordinateSum_range_ones_and_negOnes hg).2]
  exact shear_compatible_box_add (isShearCompatible_signedCoordinateSum_finset hg _ _ subset_rfl) (isShearCompatible_nnreal_smul (isShearCompatible_negOnes_indexElement hg) _)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
