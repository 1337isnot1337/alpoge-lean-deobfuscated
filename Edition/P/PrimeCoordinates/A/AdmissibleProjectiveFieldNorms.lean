/- Reading edition
Constructs fields from admissible base and point weights with prescribed supports, proves
additivity and distance bounds, and expresses the squared norm as an integral of a
quadratic form.
-/

module

public import P.PrimeCoordinates.W.WeightedProjectiveMidpointInterpolation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedProjectiveInterpolation
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)

section NumericalBounds2
variable {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') {d : CoordSpace p} (hd : d ≠ 0)
omit [Fact p.Prime] in
theorem ae_mem_interval {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) := h
include hγ
omit [Fact p.Prime] in
theorem integrable_of_admissible_weight {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((ae_mem_interval h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
theorem integrable_mul_comp {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := integrable_of_admissible_weight (hγ.mul hγ') h
include hd
include hγ' in
theorem F_congr_ae (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.F_congr_ae hγ hγ' ((ae_mem_interval B.measure_compl_support_eq_zero).mono h) hd
theorem F_eq_zero_of_zero_on_interval (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [F_congr_ae B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.F_smul_weight hγ 0 hd, MetricCone.zero_smul2]
include hγ' in
theorem dist_embed_le_sqrt_sum {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := integrable_mul_comp hγ hγ B.measure_compl_support_eq_zero
  have i₂ := integrable_mul_comp hγ' hγ' B.measure_compl_support_eq_zero
  have i₃ := (integrable_mul_comp hγ hγ' B.measure_compl_support_eq_zero).const_mul 2
  have i₄ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, B.gram_F_F_same hγ hγ hd, B.gram_F_F_same hγ' hγ' hd, B.gram_F_F_same hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((ae_mem_interval B.measure_compl_support_eq_zero).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end NumericalBounds2

section Frame
variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
theorem exists_flatSubcone_point_pair (h : s ≠ t) : ∃ 𝒦 : Set M.F, FlatSubcone 𝒦 ∧ ∀ γ, isAdmissibleWeight p γ → ratio_scalar_descends B γ s ∈ 𝒦 ∧ ratio_scalar_descends B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := exists_admissible_dual_forms _ (projectiveVectors_independent h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_common_cancellation_set _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
def companionPoint (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty
theorem otherPoint_ne (t : OnePoint (ZMod p)) : companionPoint t ≠ t := by induction t <;> simp [companionPoint]
include hγ
theorem V_smul (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [V, V, B.F_smul_weight hγ c (e_ne_zero2 0), B.F_smul_weight hγ c (e_ne_zero2 1), smul_box]
include hγ'
theorem box_point_pairs_add {β β'} (hβ : isAdmissibleWeight p β) (hβ' : isAdmissibleWeight p β') (h : s ≠ t) :
    ratio_scalar_descends B γ s ⊞₂ ratio_scalar_descends B γ' t ⊞₂ (ratio_scalar_descends B β s ⊞₂ ratio_scalar_descends B β' t) = ratio_scalar_descends B (γ + β) s ⊞₂ ratio_scalar_descends B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := exists_flatSubcone_point_pair B h
  rw [flat.box_box_comm2 (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.F_add_weight hγ hβ (projectiveVector_ne_zero s), ← B.F_add_weight hγ' hβ' (projectiveVector_ne_zero t)]
theorem V_add_weight : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have h := otherPoint_ne (p := p) OnePoint.infty
  rw [(plane_pair_eq_projective_sums B (hγ.add hγ') h).1, (plane_pair_eq_projective_sums B hγ h).1, (plane_pair_eq_projective_sums B hγ' h).1, box_point_pairs_add B hγ hγ hγ' hγ' h]
theorem gram_point_V (t) : pairing2 (ratio_scalar_descends B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := exists_flatSubcone_point_pair B (otherPoint_ne t)
  rw [(plane_pair_eq_projective_sums B hγ' (otherPoint_ne t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    gram_point_point B hγ hγ', gram_point_point B hγ hγ']
  simp [(otherPoint_ne t).symm]
theorem dist_V_le {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  have h₀ := dist_embed_le_sqrt_sum B hγ hγ' (e_ne_zero2 0) hε h
  have h₁ := dist_embed_le_sqrt_sum B hγ hγ' (e_ne_zero2 1) hε h
  exact (dist_box_eq_of_compatible _ _ _ _).trans (by linarith)
end Frame

def projectivePairs (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, isAdmissibleWeight p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, isAdmissibleWeight p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (ratio_scalar_descends B b t, hyp B b (companionPoint t))}
theorem projectivePairs_compatible (σ : ℝ → OnePoint (ZMod p)) : ProjectionCompatibleFamily (projectivePairs B σ) where
  of_equiv2 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [opposite_V B ha, B.of_equiv2 hb (admissible_projectiveForm _) (projectiveForm_vector_ne_zero (otherPoint_ne t))]
  eval_pairing_cancels := by
    have ne := otherPoint_ne (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(plane_pair_eq_projective_sums B ha ne).1, (plane_pair_eq_projective_sums B ha ne).2]
        exact ⟨Orthogonal2.box (opposite_V B ha') (orthogonal_plane_pair B ha' ha _).2.1 (orthogonal_plane_pair B ha' ha _).2.1,
          Orthogonal2.box (opposite_V B ha') (orthogonal_plane_pair B ha' ha _).2.2 (orthogonal_plane_pair B ha' ha _).2.2⟩
      · have o := B.of_equiv2 hb' (admissible_projectiveForm _) (projectiveForm_vector_ne_zero (otherPoint_ne t'))
        have k := cancelsOnSteps_swap_opposite_pairs o (opposite_V B ha) (((opposite_V B ha).compatible_iff_inner_add_eq_zero _).2 (orthogonal_plane_pair B ha hb' t').2.1)
          (((opposite_V B ha).compatible_iff_inner_add_eq_zero _).2 (orthogonal_plane_pair B ha hb' (companionPoint t')).2.2)
        exact ⟨(o.compatible_iff_inner_add_eq_zero _).1 k.1, (o.compatible_iff_inner_add_eq_zero _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(orthogonal_plane_pair B ha' hb t).2.1, (orthogonal_plane_pair B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [Orthogonal2, gram_point_point B hb hb', gram_point_hyp B hb hb', gram_hyp_hyp B hb hb', inner_comm (hyp B b _) (ratio_scalar_descends B b' t),
          gram_point_hyp B hb' hb, (otherPoint_ne t).symm, mul_comm]
      · have h0 : ∀ μ, b μ * b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have hMulZeroRev : ∀ μ, b' μ * b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [Orthogonal2, projective_grams_zero_of_disjoint B hb hb' h0, inner_comm (hyp B b _) (ratio_scalar_descends B b' t'), projective_grams_zero_of_disjoint B hb' hb hMulZeroRev]
theorem defectBound_of_cancelled {B : TransportedFamily p M} {y : M.F} (h : B.isCancelledAll y) (σ) : HasDefectBound (projectivePairs B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(nonneg_grams_of_cancelled ha h).orthogonal_plane_pair ha, (nonneg_grams_of_cancelled hb h).orthogonal_point_hyp hb (otherPoint_ne t)]

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ coneSum Finset.univ fun t => ratio_scalar_descends B (b t) t
def fieldEnergy (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ := 2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)
structure AdmissibleScale (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : Prop where
  base : isAdmissibleWeight p a
  importedHeightGapProof : ∀ t, isAdmissibleWeight p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace AdmissibleScale
variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0} (h : AdmissibleScale σ a b)
  {s t : OnePoint (ZMod p)}
include h
theorem vPair_mem : V B a ∈ orthogonalCore (projectivePairs B σ) := (projectivePairs_compatible B σ).mem_hom_iff_intertwines (.inl ⟨a, h.base, rfl⟩)
theorem point_mem_cone (t) : ratio_scalar_descends B (b t) t ∈ orthogonalCore (projectivePairs B σ) :=
  (projectivePairs_compatible B σ).mem_hom_iff_intertwines (.inr ⟨b t, t, h.importedHeightGapProof t, h.supp t, rfl⟩)
theorem mem_hom_iff_intertwines : field B a b ∈ orthogonalCore (projectivePairs B σ) :=
  (projectivePairs_compatible B σ).orthogonal_core_flat.box _ (h.vPair_mem B) _ ((projectivePairs_compatible B σ).orthogonal_core_flat.finsetBoxSum_mem fun t _ => h.point_mem_cone B t)
theorem field_add (h' : AdmissibleScale σ a' b') : field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (projectivePairs_compatible B σ).orthogonal_core_flat
  rw [field, field, field, flat.box_box_comm2 (h.vPair_mem B) (flat.finsetBoxSum_mem fun t _ => h.point_mem_cone B t) (h'.vPair_mem B)
    (flat.finsetBoxSum_mem fun t _ => h'.point_mem_cone B t), V_add_weight B h.base h'.base,
    ← flat.finsetBoxSum_box (fun t _ => h.point_mem_cone B t) fun t _ => h'.point_mem_cone B t]
  exact congrArg _ (finsetBoxSum_congr fun t _ => B.F_add_weight (h.importedHeightGapProof t) (h'.importedHeightGapProof t) (projectiveVector_ne_zero t))
theorem gram_field_eq_zero_of_cancelled {y : M.F} (hy : B.isCancelledAll y) : pairing2 y (field B a b) = 0 := by
  have cone := (projectivePairs_compatible B σ).gram_zero_slice_subcone (defectBound_of_cancelled hy σ)
  have hEvalZero : ∀ γ, isAdmissibleWeight p γ → ∀ t, pairing2 y (ratio_scalar_descends B γ t) = 0 := fun γ hγ t => (hy.weight3 hγ).1 _ (projectiveVector_ne_zero t)
  refine (cone.box _ ⟨h.vPair_mem B, ?_⟩ _ (cone.coneSum fun t _ => ⟨h.point_mem_cone B t, hEvalZero _ (h.importedHeightGapProof t) t⟩)).2
  have pos := nonneg_grams_of_cancelled h.base hy
  have pair := plane_pair_eq_projective_sums B h.base (otherPoint_ne OnePoint.infty)
  have h₁ : 0 ≤ pairing2 y (V B a) := pair.1 ▸ gram_box_nonneg (pos _).1 (pos _).1
  have h₂ : 0 ≤ pairing2 y (V' B a) := pair.2 ▸ gram_box_nonneg (pos _).2 (pos _).2
  linarith [(opposite_V B h.base).inner_add_inner_nonpos y]
open Classical in
theorem field_split_two_points (hst : s ≠ t) : field B a b = ratio_scalar_descends B (a + b s) s ⊞₂ ratio_scalar_descends B (a + b t) t ⊞₂
    coneSum ((Finset.univ.erase s).erase t) fun u => ratio_scalar_descends B (b u) u := by
  have flat := (projectivePairs_compatible B σ).orthogonal_core_flat
  rw [field, flat.finsetBoxSum_split_pair hst (h.point_mem_cone B), ← flat.box_assoc2 (h.vPair_mem B)
    (flat.box _ (h.point_mem_cone B s) _ (h.point_mem_cone B t)) (flat.finsetBoxSum_mem fun u _ => h.point_mem_cone B u),
    (plane_pair_eq_projective_sums B h.base hst).1, box_point_pairs_add B h.base h.base (h.importedHeightGapProof s) (h.importedHeightGapProof t) hst]
theorem field_eq_of_two_point_support (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = ratio_scalar_descends B (a + b s) s ⊞₂ ratio_scalar_descends B (a + b t) t := by
  rw [h.field_split_two_points B hst, finsetBoxSum_zero, box_zero]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact F_eq_zero_of_zero_on_interval B (h.importedHeightGapProof u) (projectiveVector_ne_zero u) (h0 u hu.2.1 hu.1)
theorem field_eq_of_single_point_support (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ ratio_scalar_descends B (b s) s := by
  rw [field, (projectivePairs_compatible B σ).orthogonal_core_flat.finsetBoxSum_eq_single (u := fun t => ratio_scalar_descends B (b t) t) (Finset.mem_univ s) (h.point_mem_cone B s)
    fun u _ hu => F_eq_zero_of_zero_on_interval B (h.importedHeightGapProof u) (projectiveVector_ne_zero u) (h0 u hu)]
theorem dist_field_le {σ'} (h' : AdmissibleScale σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) : dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add (dist_V_le B h.base h'.base hε ha) ((dist_finset_box_sum_le_sum_dist _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => dist_embed_le_sqrt_sum B (h.importedHeightGapProof t) (h'.importedHeightGapProof t) (projectiveVector_ne_zero t) hε (hb t)
theorem integrable_fieldEnergy {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => fieldEnergy (a μ) fun t => b t μ) m :=
  ((integrable_mul_comp h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrable_mul_comp (h.importedHeightGapProof t) h.base hm).const_mul 2).add (integrable_mul_comp (h.importedHeightGapProof t) (h.importedHeightGapProof t) hm))
theorem norm_field_sq_eq_integral : norm2 (field B a b) ^ 2 = ∫ μ, fieldEnergy (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (projectivePairs_compatible B σ).orthogonal_core_flat
  have mem := fun t (_ : t ∈ Finset.univ) => h.point_mem_cone B t
  have hGramIntegral2 : pairing2 (V B a) (V B a) = 2 * ∫ μ, (a μ * a μ : ℝ) ∂B.m := by
    have pair := (plane_pair_eq_projective_sums B h.base (otherPoint_ne OnePoint.infty)).1
    have add := Orthogonal2.inner_box_of_compatible (opposite_V B h.base) (orthogonal_plane_pair B h.base h.base (companionPoint OnePoint.infty)).2.1
      (orthogonal_plane_pair B h.base h.base OnePoint.infty).2.1
    rw [← pair, inner_comm _ (ratio_scalar_descends B a _), inner_comm _ (ratio_scalar_descends B a _), gram_point_V B h.base h.base,
      gram_point_V B h.base h.base] at add
    rw [add, two_mul]
  have combinedStageValue : ∀ t, pairing2 (coneSum Finset.univ fun u => ratio_scalar_descends B (b u) u) (ratio_scalar_descends B (b t) t) = ∫ μ, (b t μ * b t μ : ℝ) ∂B.m :=
    fun t => by simp [inner_comm _ (ratio_scalar_descends B (b t) t), flat.sum_inner_le_inner_finset_box_sum (h.point_mem_cone B t) mem, gram_point_point B (h.importedHeightGapProof t) (h.importedHeightGapProof _)]
  have hGramIntegral : ∀ t, pairing2 (V B a) (ratio_scalar_descends B (b t) t) = ∫ μ, (b t μ * a μ : ℝ) ∂B.m :=
    fun t => by rw [inner_comm, gram_point_V B (h.importedHeightGapProof t) h.base]
  have i₁ := (integrable_mul_comp h.base h.base B.measure_compl_support_eq_zero).const_mul 2
  have i₂ := fun t => (integrable_mul_comp (h.importedHeightGapProof t) h.base B.measure_compl_support_eq_zero).const_mul 2
  have i₃ := fun t => integrable_mul_comp (h.importedHeightGapProof t) (h.importedHeightGapProof t) B.measure_compl_support_eq_zero
  have i₄ : ∀ t, Integrable (fun μ => (2 * (b t μ * a μ) + b t μ * b t μ : ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, normOf_box_sq, ← inner_self, ← inner_self, hGramIntegral2, flat.sum_inner_le_inner_finset_box_sum (flat.finsetBoxSum_mem mem) mem,
    flat.sum_inner_le_inner_finset_box_sum (h.vPair_mem B) mem]
  simp only [combinedStageValue, hGramIntegral, fieldEnergy]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end AdmissibleScale

end AuxiliaryTheory.PrimeCoordinates.WeightedProjectiveInterpolation
