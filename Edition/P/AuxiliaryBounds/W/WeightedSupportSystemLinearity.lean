/- Reading edition
Introduces systems assigning a point to each admissible weight and coordinate map, proving
additivity, scaling, monotonicity, inner products as integrals against the system measure,
and existence over dense models.
-/

module

public import P.AuxiliaryBounds.C.CoordinateTransportEmbeddingInvariance

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
export _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily (F_add_weight F_congr_ae F_smul_weight F_smul_digit isCancelledAll F_add_box_eq)
export _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily (cancelled_of_gram_nonneg measure_compl_support_eq_zero)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily.isCancelledAll
export _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily.isCancelledAll (weight3)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily.isCancelledAll
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (Eqv determinedBy mutuallyIndep GloballyFixed IsBoxCone Le)
export _root_.AuxiliaryTheory.PrimeCoordinates (ApproxShiftInvariant EquivariantPolarFamily indep_sum_with_extra_factor ApproxEqualJointLaws coneSum on_closed_subcone)
export _root_.AuxiliaryTheory.PrimeCoordinates (conj' cancelsOnSteps_smul ker_le_of_refines approx_shift_of_one_input projectiveForm initialCoordSet)
export _root_.AuxiliaryTheory.PrimeCoordinates (partition_equivariant_polar normFromZero_partitionElement_sq prob)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (conj_pair nondegenerate_comp_equiv)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
export _root_.AuxiliaryTheory.PrimeCoordinates.Invariant2 (mono)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InFixedPolar
export _root_.AuxiliaryTheory.PrimeCoordinates.InFixedPolar (g)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InFixedPolar
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ApproxShiftInvariant
export _root_.AuxiliaryTheory.PrimeCoordinates.ApproxShiftInvariant (box)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ApproxShiftInvariant
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Renaming
export _root_.AuxiliaryTheory.PrimeCoordinates.Renaming (rename_eq_of_disjoint)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Renaming
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EquivariantModel
export _root_.AuxiliaryTheory.EquivariantModel (IsDense)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EquivariantModel
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace Admissibility

variable {p : ℕ} [Fact p.Prime]

structure WeightedSupportData (W : ResidueClosureModel p) where
  digitCone : (ℝ → ℝ≥0) → (SampleDomain → ZMod p) → W.M.F
  eqv : ∀ γ, isAdmissibleWeight p γ → Eqv (digitCone γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → TransportedFamily p W.M
  dimension_eq : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, isAdmissibleWeight p γ → d ≠ 0 → (B ι).F γ d = digitCone γ (tripleForm p ι d)
  one : ∀ e, Uniform2 e → digitCone 1 e = partitionValue W e
  hyperplane_eq : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = partitionValue W (restrictedKernelForms ι i φ) ⊞₂ indexElement W (initialCoordSet p ι i)

variable {W : ResidueClosureModel p}

private theorem e_ne_zero4 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

private theorem gram_renaming_smul (g : RenamingGroup) (x y : W.M.F) : MetricCone.pairing2 (g • x) (g • y) = MetricCone.pairing2 x y :=
  FiniteRankModel.inner_isoTransfer _ (W.hActDim g Unit) x y

private theorem exists_rename_eq_of_nondegenerate {Γ : Type} [Fintype Γ] {E E' : SampleDomain → Γ}
    (h : Uniform2 E) (h' : Uniform2 E') : ∃ g : RenamingGroup, rename2 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

private theorem exists_rename_basis_form_eq {E : SampleDomain → ZMod p} (hE : Uniform2 E) :
    ∃ g : RenamingGroup, rename2 g (tripleForm p (.refl ℕ) (e p 0)) = E :=
  exists_rename_eq_of_nondegenerate (Admissibility.nondegenerate_tripleForm2 (ι := .refl ℕ) (e_ne_zero4 0)) hE

private theorem weighted_support_rename_eq_move (D : WeightedSupportData W) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (ι : ℕ ↪ ℕ) {d : CoordSpace p}
    (hd : d ≠ 0) (g : RenamingGroup) :
    D.digitCone γ (rename2 g (tripleForm p ι d)) = ((D.B ι).move g).F γ d := by
  rw [TransportedFamily.move_F, D.link ι γ d hγ hd, D.eqv γ hγ g _ (Admissibility.nondegenerate_tripleForm2 hd)]

private theorem weighted_support_eq_move_of_rename_basis (D : WeightedSupportData W) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) {E : SampleDomain → ZMod p} {g : RenamingGroup}
    (hg : rename2 g (tripleForm p (.refl ℕ) (e p 0)) = E) :
    D.digitCone γ E = ((D.B (.refl ℕ)).move g).F γ (e p 0) := by
  rw [← hg, weighted_support_rename_eq_move D hγ _ (e_ne_zero4 0)]

private theorem is_cancelled_all_of_disjoint_support [EquivariantModel.IsDense W] (D : WeightedSupportData W) {ι : ℕ ↪ ℕ} {I : Finset CoordSlot}
    (hι : ∀ l, digitIndex p (ι l) ∉ I) {y : W.M.F} (hy : SupportedOn I y) : (D.B ι).isCancelledAll y := by
  refine TransportedFamily.cancelled_of_gram_nonneg (D.B ι) (fun d hd => ?_) (fun φ hφ => ?_)
  · rw [D.link ι 1 d Admissibility.admissible_one hd, D.one _ (Admissibility.nondegenerate_tripleForm2 hd), inner_comm]
    exact (gram_eq_zero_of_disjoint_support (Admissibility.disjoint_copySupport_of_not_mem fun l _ => hι l)
      (partition_equivariant_polar.outputNode _ (Admissibility.nondegenerate_tripleForm2 hd)) (Admissibility.supportedOn_partitionElement_tripleForm subset_rfl) hy).ge
  · obtain ⟨i, hi⟩ := Filter.eventually_atTop.1 hφ.2
    rw [D.hyperplane_eq ι φ i (fun l hl => hi l hl) hφ.1, inner_comm]
    exact (gram_eq_zero_of_disjoint_support (Admissibility.disjoint_copySupport_of_not_mem fun l _ => hι l)
      (Admissibility.inFixedPolar_hyperplaneElement (Finset.range i) φ) (Admissibility.supportedOn_hyperplaneElement _ _) hy).ge

private theorem is_cancelled_all_of_globally_fixed [W.IsDense] (D : WeightedSupportData W) {y : W.M.F} (hy : GloballyFixed y) :
    (D.B (.refl ℕ)).isCancelledAll y :=
  is_cancelled_all_of_disjoint_support D (I := ∅) (fun _ => by simp) fun g _ _ _ => hy g

private theorem in_fixed_polar_weighted_support [W.IsDense] (D : WeightedSupportData W) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
    {E : SampleDomain → ZMod p} (hE : Uniform2 E) : InFixedPolar (D.digitCone γ E) := by
  intro y hy
  obtain ⟨g, hg⟩ := exists_rename_basis_form_eq hE
  have hK := is_cancelled_all_of_globally_fixed D hy
  rw [weighted_support_eq_move_of_rename_basis D hγ hg, TransportedFamily.move_F, ← hy g, gram_renaming_smul, MetricCone.inner_comm,
    (TransportedFamily.isCancelledAll.weight3 hK hγ).1 (e p 0) (e_ne_zero4 0)]

private theorem triple_form_smul2 (ι : ℕ ↪ ℕ) (c : ZMod p) (d : CoordSpace p) :
    tripleForm p ι (c • d) = fun ω => c * tripleForm p ι d ω := by
  funext ω
  simp only [tripleForm]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

private theorem is_admissible_weight_smul (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (c • γ) :=
  hγ.smul c

private theorem is_admissible_weight_add {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    isAdmissibleWeight p (γ + γ') :=
  hγ.add hγ'

private theorem is_admissible_weight_sub {γ γ' : ℝ → ℝ≥0} (hγ' : isAdmissibleWeight p γ') (hγ : isAdmissibleWeight p γ) :
    isAdmissibleWeight p (γ' - γ) :=
  hγ'.sub2 hγ.1

private theorem e_zero_add_e_one_ne_zero2 : e p 0 + e p 1 ≠ 0 :=
  Finsupp.ne_iff.2 ⟨0, by simp [e]⟩

private theorem triple_form_add (ι : ℕ ↪ ℕ) (d d' : CoordSpace p) :
    tripleForm p ι (d + d') = fun ω => tripleForm p ι d ω + tripleForm p ι d' ω := by
  funext ω
  simp only [tripleForm]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

private theorem smul_box_eq_box_smul (g : RenamingGroup) (x y : W.M.F) :
    g • MetricCone.box x y = MetricCone.box (g • x) (g • y) :=
  FiniteRankModel.isoTransfer_add _ (W.hActDim g Unit) x y

private theorem indep_first_two_basis_forms :
    Indep (tripleForm p (.refl ℕ) (e p 0)) (tripleForm p (.refl ℕ) (e p 1)) :=
  (nondegenerate_pair_iff.1 (Admissibility.nondegenerate_pair_linear_forms Admissibility.linearIndependent_pair_basisVectors)).2.2

private theorem le_of_eqv_and_basis_box_eq {x y : (SampleDomain → ZMod p) → W.M.F}
    (hx : ∀ (g : RenamingGroup) {d : CoordSpace p}, d ≠ 0 → x (rename2 g (tripleForm p (.refl ℕ) d)) = g • x (tripleForm p (.refl ℕ) d))
    (hy : ∀ (g : RenamingGroup) {d : CoordSpace p}, d ≠ 0 → y (rename2 g (tripleForm p (.refl ℕ) d)) = g • y (tripleForm p (.refl ℕ) d))
    (h : MetricCone.box (x (tripleForm p (.refl ℕ) (e p 0 + e p 1))) (y (tripleForm p (.refl ℕ) (e p 1))) =
      MetricCone.box (x (tripleForm p (.refl ℕ) (e p 0))) (y (tripleForm p (.refl ℕ) (e p 1)))) :
    Le x y := by
  intro E E' hEE
  have h0 := Admissibility.nondegenerate_pair_linear_forms (ι := .refl ℕ) (Admissibility.linearIndependent_pair_basisVectors (p := p))
  obtain ⟨g, rfl, rfl⟩ := Locality.conj_pair h0.1 hEE.1 fun c => (h0.2 c).trans (hEE.2 c).symm
  have hsum : (fun ω => rename2 g (tripleForm p (.refl ℕ) (e p 0)) ω + rename2 g (tripleForm p (.refl ℕ) (e p 1)) ω) =
      rename2 g (tripleForm p (.refl ℕ) (e p 0 + e p 1)) := by
    rw [triple_form_add]; rfl
  rw [hsum, hx g e_zero_add_e_one_ne_zero2, hx g (e_ne_zero4 0), hy g (e_ne_zero4 1), ← smul_box_eq_box_smul,
    ← smul_box_eq_box_smul, h]

private theorem ae_mem_ico_one_p (D : WeightedSupportData W) : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [ae_iff, ← D.dimension_eq (.refl ℕ)]; exact TransportedFamily.measure_compl_support_eq_zero _

namespace WeightedSupportData

variable [W.IsDense] (D : WeightedSupportData W) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
  {e e' : SampleDomain → ZMod p}

include hγ

theorem smul (he : Uniform2 e) (c : ℝ≥0) : D.digitCone (c • γ) e = c • D.digitCone γ e := by
  obtain ⟨g, hg⟩ := exists_rename_basis_form_eq he
  rw [weighted_support_eq_move_of_rename_basis D (is_admissible_weight_smul c hγ) hg, weighted_support_eq_move_of_rename_basis D hγ hg, TransportedFamily.F_smul_weight _ hγ c (e_ne_zero4 0)]

section Two

include hγ'

theorem add (he : Uniform2 e) : D.digitCone (γ + γ') e = D.digitCone γ e ⊞₂ D.digitCone γ' e := by
  obtain ⟨g, hg⟩ := exists_rename_basis_form_eq he
  rw [weighted_support_eq_move_of_rename_basis D (is_admissible_weight_add hγ hγ') hg, weighted_support_eq_move_of_rename_basis D hγ hg, weighted_support_eq_move_of_rename_basis D hγ' hg,
    TransportedFamily.F_add_weight _ hγ hγ' (e_ne_zero4 0)]

theorem inner_eq_integral_mul (he : Uniform2 e) : pairing2 (D.digitCone γ e) (D.digitCone γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨g, hg⟩ := exists_rename_basis_form_eq he
  rw [weighted_support_eq_move_of_rename_basis D hγ hg, weighted_support_eq_move_of_rename_basis D hγ' hg, TransportedFamily.gram_F_F_same _ hγ hγ' (e_ne_zero4 0)]
  exact congrArg (fun m => ∫ μ, (γ μ * γ' μ : ℝ) ∂m) (D.dimension_eq _)

theorem congr (he : Uniform2 e) (h : γ =ᵐ[D.m] γ') : D.digitCone γ e = D.digitCone γ' e := by
  obtain ⟨g, hg⟩ := exists_rename_basis_form_eq he
  rw [weighted_support_eq_move_of_rename_basis D hγ hg, weighted_support_eq_move_of_rename_basis D hγ' hg,
    TransportedFamily.F_congr_ae _ hγ hγ' ((D.dimension_eq (.refl ℕ)).symm ▸ h) (e_ne_zero4 0)]

end Two

omit hγ

theorem topPath (he : Uniform2 e) : D.digitCone 0 e = 0 := by
  rw [show (0 : ℝ → ℝ≥0) = (0 : ℝ≥0) • (1 : ℝ → ℝ≥0) from (zero_smul _ _).symm,
    D.smul Admissibility.admissible_one he]
  exact MetricCone.zero_smul' _

end WeightedSupportData

private theorem weighted_support_box_shear_of_le [W.IsDense] (D : WeightedSupportData W) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
    (hγ' : isAdmissibleWeight p γ') (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    MetricCone.box (D.digitCone γ (tripleForm p (.refl ℕ) (e p 0 + e p 1))) (D.digitCone γ' (tripleForm p (.refl ℕ) (e p 1))) =
      MetricCone.box (D.digitCone γ (tripleForm p (.refl ℕ) (e p 0))) (D.digitCone γ' (tripleForm p (.refl ℕ) (e p 1))) := by
  have hBasisZeroAux := Admissibility.nondegenerate_tripleForm2 (ι := .refl ℕ) (e_ne_zero4 (p := p) 0)
  have hUnitNondegenerate := Admissibility.nondegenerate_tripleForm2 (ι := .refl ℕ) (e_ne_zero4 (p := p) 1)
  have hfix : ∀ {β : ℝ → ℝ≥0}, isAdmissibleWeight p β →
      PrimeCoordinates.Invariant2 (tripleForm p (.refl ℕ) (e p 1)) (D.digitCone β (tripleForm p (.refl ℕ) (e p 1))) :=
    fun hβ g hg => by rw [D.eqv _ hβ g _ hUnitNondegenerate, hg]
  have hshift : ApproxShiftInvariant 0 (D.digitCone γ) (tripleForm p (.refl ℕ) (e p 1)) id
      (D.digitCone γ (tripleForm p (.refl ℕ) (e p 1))) :=
    approx_shift_of_one_input (D.eqv γ hγ) (hfix hγ) hBasisZeroAux indep_first_two_basis_forms (by
      simp only [id]
      rw [← triple_form_add, ← D.link _ γ _ hγ e_zero_add_e_one_ne_zero2,
        ← D.link _ γ _ hγ (e_ne_zero4 0), ← D.link _ γ _ hγ (e_ne_zero4 1),
        TransportedFamily.F_add_box_eq _ hγ Admissibility.linearIndependent_pair_basisVectors, dist_self])
  have hsub := is_admissible_weight_sub hγ' hγ
  have hsplit : D.digitCone γ' (tripleForm p (.refl ℕ) (e p 1)) =
      MetricCone.box (D.digitCone γ (tripleForm p (.refl ℕ) (e p 1))) (D.digitCone (γ' - γ) (tripleForm p (.refl ℕ) (e p 1))) := by
    rw [← D.add hγ hsub hUnitNondegenerate,
      D.congr (is_admissible_weight_add hγ hsub) hγ' hUnitNondegenerate
        ((ae_mem_ico_one_p D).mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))]
  rw [triple_form_add, hsplit]
  exact dist_le_zero.1
    (ApproxShiftInvariant.box ⟨D.eqv γ hγ, fun _ hE => in_fixed_polar_weighted_support D hγ hE⟩ (hfix hγ) (hfix hsub) hshift _ hBasisZeroAux
      indep_first_two_basis_forms)

private theorem rename_mul {Γ : Type} (g h : RenamingGroup) (Z : SampleDomain → Γ) : rename2 (g * h) Z = rename2 g (rename2 h Z) := rfl

private theorem orbit_extension_rename {X Γ : Type} [MulAction RenamingGroup X] {E₀ : SampleDomain → Γ} {y : X} (hy : Invariant2 E₀ y) (g : RenamingGroup) :
    orbitExtension E₀ y (rename2 g E₀) = g • y := by
  have h : ∃ k : RenamingGroup, rename2 k E₀ = rename2 g E₀ := ⟨g, rfl⟩
  rw [orbitExtension, dite_eq_left h]
  have hfix : rename2 (g⁻¹ * h.choose) E₀ = E₀ := by
    rw [rename_mul, h.choose_spec, ← rename_mul, inv_mul_cancel]; rfl
  rw [← mul_inv_cancel_left g h.choose, mul_smul, hy _ hfix]

private theorem nondegenerate_apply_of_nondegenerate {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → SampleDomain → Γ}
    (hE : Uniform2 fun ω α => E α ω) (a : σ) : Uniform2 (E a) :=
  (nondegenerate_pair_iff.1 (Locality.nondegenerate_comp_equiv hE (Equiv.piSplitAt a fun _ => Γ))).1

private theorem mutually_indep_of_nondegenerate {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → SampleDomain → Γ}
    (hE : Uniform2 fun ω α => E α ω) : mutuallyIndep E := by
  refine ⟨fun α => (nondegenerate_apply_of_nondegenerate hE α).1, fun c => ?_⟩
  rw [show (fun ω => ∀ α, E α ω = c α) = fun ω => (fun α => E α ω) = c from
    funext fun ω => propext funext_iff.symm, hE.2 c,
    Finset.prod_congr rfl fun α _ => (nondegenerate_apply_of_nondegenerate hE α).2 (c α)]
  simp

private theorem indep_unit_of_loc {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) : Indep Z fun _ : SampleDomain => () :=
  ⟨hDataZ, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [prob]⟩

private theorem is_admissible_weight_zero2 {p : ℕ} : isAdmissibleWeight p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

private theorem integrable_mul_of_admissible_weights {p : ℕ} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) m := by
  obtain ⟨B, hB⟩ := hγ.2
  obtain ⟨B', hB'⟩ := hγ'.2
  refine Integrable.of_bound ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable)
    (B * B' : ℝ≥0) ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from ae_iff.2 hm).mono fun μ hμ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hB ⟨μ, hμ, rfl⟩) (hB' ⟨μ, hμ, rfl⟩)

private theorem smul_finset_box_sum4 {X : Type} [MetricSpace X] [AuxiliaryTheory.MetricCone X] [AuxiliaryTheory.CompleteCATZeroSpace X] {σ : Type}
    (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • coneSum s u = coneSum s fun i => c • u i := by
  unfold coneSum
  induction s.toList with
  | nil => exact AuxiliaryTheory.MetricCone.smul_zero2 c
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, AuxiliaryTheory.MetricCone.smul_box, ih]

private theorem depends_on_pair_union2 {Γ Δ : Type} {X : SampleDomain → Γ} {Y : SampleDomain → Δ} {J I : Set CoordSlot}
    (hX : DependsOn X J) (hY : DependsOn Y I) : DependsOn (pair2 X Y) (J ∪ I) :=
  fun _ _ h => Prod.ext (hX fun i hi => h i (Or.inl hi)) (hY fun i hi => h i (Or.inr hi))

private theorem loc_pair {Γ Δ : Type} {X : SampleDomain → Γ} {Y : SampleDomain → Δ} (hX : Loc X) (hY : Loc Y) : Loc (pair2 X Y) :=
  hX.elim fun J hJ => hY.elim fun I hI => ⟨J ∪ I, by simpa using depends_on_pair_union2 hJ hI⟩

private theorem supported_on_of_fixed_by_stabilizer2 {Γ : Type} {Z : SampleDomain → Γ} {I : Finset CoordSlot}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) {y : W.M.F} (hy : Invariant2 Z y) : SupportedOn I y :=
  fun g _ hg hI => hy g (Renaming.rename_eq_of_disjoint hg hI.symm hDataZ)

private theorem pencil_line_basis_ne_zero (v : OnePoint (ZMod p)) : pencilLine p (e p 0) (e p 1) v ≠ 0 := by
  match v with
  | none => exact Finsupp.single_ne_zero.2 one_ne_zero
  | some s => exact fun h => by simpa [pencilLine, e] using congrArg (fun d : CoordSpace p => d 0) h

private theorem triple_form_pencil_line_eq_projective_form (ι : ℕ ↪ ℕ) (v : OnePoint (ZMod p)) :
    tripleForm p ι (pencilLine p (e p 0) (e p 1) v) = projectiveForm (tripleForm p ι (e p 0)) (tripleForm p ι (e p 1)) v := by
  funext ω
  match v with
  | none => rfl
  | some s =>
    simp only [pencilLine, projectiveForm, ZMod.natCast_zmod_val]
    rw [Admissibility.tripleForm_eq_linearCombination, map_add, map_smul, ← Admissibility.tripleForm_eq_linearCombination, ← Admissibility.tripleForm_eq_linearCombination, smul_eq_mul]

private theorem finset_box_sum_eq_single {X σ : Type} [MetricSpace X] [AuxiliaryTheory.MetricCone X] [AuxiliaryTheory.CompleteCATZeroSpace X]
    [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i, i ≠ a → u i = 0) :
    coneSum s u = u a := by
  have key : ∀ l : List σ, l.Nodup →
      (l.map u).foldr (fun x y => AuxiliaryTheory.MetricCone.box x y) 0 = if a ∈ l then u a else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      by_cases h : b = a
      · subst h; simp [hb, ih hl, AuxiliaryTheory.MetricCone.box_zero]
      · simp [Ne.symm h, hu b h, ih hl, AuxiliaryTheory.MetricCone.zero_box]
  simpa [coneSum, ha] using key _ s.nodup_toList

private theorem weightedSupportTangentRealization {p : ℕ} [Fact (Nat.Prime p)] {W : ResidueClosureModel p}
    [AuxiliaryTheory.EquivariantModel.IsDense W] (D : WeightedSupportData W) {e : SampleDomain → ZMod p} (he : Uniform2 e) :
    IsBoxCone {x | ∃ γ, isAdmissibleWeight p γ ∧ x = D.digitCone γ e} where
  zero := ⟨0, is_admissible_weight_zero2, (D.topPath he).symm⟩
  smul c := by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨c • γ, is_admissible_weight_smul c hγ, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', is_admissible_weight_add hγ hγ', (D.add hγ hγ' he).symm⟩

private theorem fixed_by_stabilizer_weighted_support2 {p : ℕ} [Fact (Nat.Prime p)] {W : ResidueClosureModel p} (D : WeightedSupportData W)
    {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) {e : SampleDomain → ZMod p} (he : Uniform2 e) : Invariant2 e (D.digitCone γ e) :=
  fun g hg => by rw [D.eqv γ hγ g e he, hg]

theorem exists_pow_two_decay_bound [W.IsDense] : Nonempty (WeightedSupportData W) := by
  have hU := Admissibility.nondegenerate_tripleForm2 (ι := .refl ℕ) (e_ne_zero4 (p := p) 0)
  have hFixedByStabilizer : ∀ γ, isAdmissibleWeight p γ → Invariant2 (tripleForm p (.refl ℕ) (e p 0)) ((Admissibility.coordinateTransport W (.refl ℕ)).F γ (e p 0)) :=
    fun γ hγ => Admissibility.fixedByStabilizer_coordinateTransport hγ (e_ne_zero4 0)
  exact ⟨{
    digitCone := fun γ => orbitExtension (tripleForm p (.refl ℕ) (e p 0)) ((Admissibility.coordinateTransport W (.refl ℕ)).F γ (e p 0))
    eqv := fun γ hγ g E hE => by
      obtain ⟨k, rfl⟩ := exists_rename_eq_of_nondegenerate hU hE
      rw [orbit_extension_rename (hFixedByStabilizer γ hγ), ← rename_mul, orbit_extension_rename (hFixedByStabilizer γ hγ), mul_smul]
    m := (Admissibility.coordinateTransport W (.refl ℕ)).m
    B := Admissibility.coordinateTransport W
    dimension_eq := fun ι => Admissibility.coordinateTransport_mass_independent W ι (.refl ℕ)
    link := fun ι γ d hγ hd => Admissibility.coordinateTransport_eq_orbitExtension hγ (.refl ℕ) ι hd
    one := fun E hE => by
      obtain ⟨g, rfl⟩ := exists_rename_eq_of_nondegenerate hU hE
      rw [orbit_extension_rename (hFixedByStabilizer 1 Admissibility.admissible_one) g,
        Admissibility.coordinateTransport_F_one_eq (e_ne_zero4 0), smul_partitionElement g hU.1]
    hyperplane_eq := fun ι φ i hφ hi2 =>
      Admissibility.coordinateTransport_H_one_eq_hyperplane hi2 (Admissibility.supportedIn_range_iff.2 hφ) }⟩

namespace WeightedSupportData

variable [W.IsDense] (D : WeightedSupportData W) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
  {e e' : SampleDomain → ZMod p}

private def coordEmbedding2 {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] CoordSpace p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1

include hγ

theorem symmetric2 : EquivariantPolarFamily (D.digitCone γ) := ⟨D.eqv γ hγ, fun _ hE => in_fixed_polar_weighted_support D hγ hE⟩

theorem scaleParameter (he : Uniform2 e) {c : ZMod p} (hc : c ≠ 0) : D.digitCone γ (fun ω => c * e ω) = D.digitCone γ e := by
  obtain ⟨g, hg⟩ := exists_rename_basis_form_eq he
  subst hg
  have hc' : (fun ω => c * rename2 g (tripleForm p (.refl ℕ) (PrimeCoordinates.e p 0)) ω) =
      rename2 g (tripleForm p (.refl ℕ) (c • PrimeCoordinates.e p 0)) := by
    rw [triple_form_smul2]; rfl
  rw [hc', weighted_support_rename_eq_move D hγ _ (smul_ne_zero hc (e_ne_zero4 0)),
    weighted_support_rename_eq_move D hγ _ (e_ne_zero4 0), TransportedFamily.F_smul_digit _ hγ hc]

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.digitCone γ) (D.digitCone γ') :=
  le_of_eqv_and_basis_box_eq (fun g _ hd => (D.eqv γ hγ g _ (Admissibility.nondegenerate_tripleForm2 hd)).symm)
    (fun g _ hd => (D.eqv γ' hγ' g _ (Admissibility.nondegenerate_tripleForm2 hd)).symm)
    (weighted_support_box_shear_of_le D hγ hγ' h)

end Two

theorem mass2 (he : Uniform2 e) : pairing2 (partitionValue W e) (D.digitCone γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  have h := D.inner_eq_integral_mul Admissibility.admissible_one hγ he
  rw [D.one e he] at h
  simpa using h

theorem le_partition_element_bound {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.digitCone γ) fun e => ϱ • partitionValue W e := by
  have hGammaLe10 := is_admissible_weight_smul ϱ (Admissibility.admissible_one (p := p))
  refine le_of_eqv_and_basis_box_eq (fun g _ hd => (D.eqv γ hγ g _ (Admissibility.nondegenerate_tripleForm2 hd)).symm)
    (fun g d _ => ?_) ?_
  · rw [← smul_partitionElement g (Admissibility.loc_tripleForm d)]; exact (FiniteRankModel.isoTransfer_smul _ (W.hActDim g Unit) _ _).symm
  · have hUnitNondegenerate := Admissibility.nondegenerate_tripleForm2 (ι := .refl ℕ) (e_ne_zero4 (p := p) 1)
    rw [← D.one _ hUnitNondegenerate, ← D.smul Admissibility.admissible_one hUnitNondegenerate]
    exact weighted_support_box_shear_of_le D hγ hGammaLe10 fun μ hμ => by simpa using h μ hμ

omit hγ

theorem measure_finite_support_and_mass : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have hMassUnivEqLogP : D.m.real Set.univ = Real.log p := by
    have hU := Admissibility.nondegenerate_tripleForm2 (ι := .refl ℕ) (e_ne_zero4 (p := p) 0)
    have h := D.inner_eq_integral_mul Admissibility.admissible_one Admissibility.admissible_one hU
    rw [D.one _ hU, MetricCone.inner_self, normFromZero_partitionElement_sq hU.1] at h
    simp only [Pi.one_apply, NNReal.coe_one, mul_one, integral_const, smul_eq_mul] at h
    rw [← h, H, finsum_eq_sum_of_fintype]
    simp only [hU.2, ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog,
      one_div, Real.log_inv]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp
  refine ⟨⟨lt_top_iff_ne_top.2 fun htop => ?_⟩, D.dimension_eq (.refl ℕ) ▸ TransportedFamily.measure_compl_support_eq_zero _, hMassUnivEqLogP⟩
  rw [measureReal_def, htop, ENNReal.toReal_top] at hMassUnivEqLogP
  exact (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne hMassUnivEqLogP

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ γ α, isAdmissibleWeight p γ → D.digitCone γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, InFixedPolar x ∧ Invariant2 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, isAdmissibleWeight p (γ α)) ∧ x = coneSum Finset.univ fun α => D.digitCone (γ α) (E α) := by
  have hu : ∀ α, Uniform2 (E α) := nondegenerate_apply_of_nondegenerate hE
  obtain ⟨hfin, hsupp, -⟩ := D.measure_finite_support_and_mass
  have h0 : Invariant2 (fun _ : SampleDomain => ()) (0 : W.M.F) :=
    fun g _ => (fixed_set_closed_subcone Set.univ).1.zero g (Set.mem_univ g)
  let S : (σ → ℝ → ℝ≥0) → W.M.F := fun γ => coneSum Finset.univ fun α => D.digitCone (γ α) (E α)
  have prod : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, isAdmissibleWeight p (γ α)) → (∀ α, isAdmissibleWeight p (γ' α)) → InFixedPolar (S γ) ∧
      pairing2 (S γ) (S γ') = ∑ α, pairing2 (D.digitCone (γ α) (E α)) (D.digitCone (γ' α) (E α)) ∧ S γ ⊞₂ S γ' = S (γ + γ') := by
    intro γ γ' hγ hγ'
    obtain ⟨hN, -, hip, hPairAux⟩ := indep_sum_with_extra_factor (mutually_indep_of_nondegenerate hE) (indep_unit_of_loc hE.1)
      (fun α => weightedSupportTangentRealization D (hu α))
      (by rintro α _ ⟨β, hβ, rfl⟩; exact ⟨(D.symmetric2 hβ).outputNode _ (hu α), fixed_by_stabilizer_weighted_support2 D hβ (hu α)⟩)
      (x := fun α => D.digitCone (γ α) (E α)) (x' := fun α => D.digitCone (γ' α) (E α))
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) h0 h0
    simp only [AuxiliaryTheory.MetricCone.box_zero, AuxiliaryTheory.MetricCone.inner_zero_right2, add_zero] at hip
    exact ⟨hN, hip, hPairAux.trans
      (congrArg _ (funext fun α => (D.add (hγ α) (hγ' α) (hu α)).symm))⟩
  refine ⟨{x | ∃ γ : σ → ℝ → ℝ≥0, (∀ α, isAdmissibleWeight p (γ α)) ∧ x = S γ}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun x hx => hx⟩
  · refine ⟨fun _ => 0, fun _ => is_admissible_weight_zero2, ?_⟩
    simpa [S, D.topPath (hu _), AuxiliaryTheory.MetricCone.zero_smul2] using
      smul_finset_box_sum4 (0 : ℝ≥0) Finset.univ fun _ : σ => (0 : W.M.F)
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨fun α => c • γ α, fun α => is_admissible_weight_smul c (hγ α), (smul_finset_box_sum4 _ _ _).trans
      (congrArg _ (funext fun α => (D.smul (hγ α) (hu α) c).symm))⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun α => is_admissible_weight_add (hγ α) (hγ' α), (prod γ γ' hγ hγ').2.2⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨β, hβ, rfl⟩
    have hs : ∀ α, isAdmissibleWeight p ((γ + γ') α) := fun α => is_admissible_weight_add (hγ α) (hγ' α)
    rw [(prod γ γ' hγ hγ').2.2, (prod β _ hβ hs).2.1, (prod β γ hβ hγ).2.1, (prod β γ' hβ hγ').2.1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [D.inner_eq_integral_mul (hβ α) (hs α) (hu α), D.inner_eq_integral_mul (hβ α) (hγ α) (hu α),
      D.inner_eq_integral_mul (hβ α) (hγ' α) (hu α), ← integral_add
        (integrable_mul_of_admissible_weights hsupp (hβ α) (hγ α)) (integrable_mul_of_admissible_weights hsupp (hβ α) (hγ' α))]
    exact integral_congr_ae
      (.of_forall fun μ => by simp only [Pi.add_apply, NNReal.coe_add, mul_add])
  · intro γ α hγ
    refine ⟨fun β => if β = α then γ else 0, fun β => by dsimp only; split_ifs; exacts [hγ, is_admissible_weight_zero2], ?_⟩
    simp only [S]
    rw [finset_box_sum_eq_single (Finset.mem_univ α) fun β h => by simp [h, D.topPath (hu β)]]
    simp
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, fun g hg => (fixed_set_closed_subcone {g | rename2 g (fun ω α => E α ω) =
      fun ω α => E α ω}).1.coneSum (fun α _ g hg => Invariant2.mono (fixed_by_stabilizer_weighted_support2 D (hγ α) (hu α))
        (fun ω ω' h => congrFun h α) g hg) g hg⟩

private theorem exists_support_below_apply_eq_one {n : ℕ} {φ : CoordDual p} (hn : ∀ l, n ≤ l → φ (Finsupp.single l 1) = 0)
    (h₀ : φ ≠ 0) : ∃ d, supportBelow p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 := by
    by_contra! h
    exact h₀ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simpa using h a))
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, fun k hk => Finset.mem_range.2 ?_, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hl]⟩
  rw [show k = l by simpa using Finsupp.support_single_subset (Finsupp.support_smul hk)]
  exact not_le.1 fun h => hl (hn l h)

private theorem apply_eq_sum_of_support_below {n : ℕ} (φ : CoordDual p) {d : CoordSpace p} (hd : supportBelow p n d) :
    φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => d l * φ (Finsupp.single l 1)) n]
  conv_lhs => rw [← Finsupp.sum_single d]
  rw [map_finsuppSum, Finsupp.sum_of_support_subset d hd _ (by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Finsupp.single l (d l) = d l • Finsupp.single l 1 by simp, map_smul, smul_eq_mul]

private theorem H_eq_smul_add_complement {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
    {ϱ : ℝ≥0} (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ)
    (hd : φ d = 1) : B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  set r : ℝ → ℝ≥0 := (fun _ => ϱ) - γ with hrDef
  have hr : isAdmissibleWeight p r := (isAdmissibleWeight.const ϱ).sub2 hγ.1
  have hs : isAdmissibleWeight p (γ + r) := hγ.add hr
  have hc : isAdmissibleWeight p (ϱ • (1 : ℝ → ℝ≥0)) := Admissibility.admissible_one.smul ϱ
  have h : (fun μ => ((γ + r) μ : ℝ)) =ᵐ[B.m] fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ) := by
    filter_upwards [(ae_iff.2 B.measure_compl_support_eq_zero : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p)] with μ hμ
    simp [hrDef, add_tsub_cancel_of_le (hle μ hμ)]
  have hH : B.H (γ + r) φ = B.H (ϱ • 1) φ := by
    have e1 := integral_congr_ae (h.mul h)
    have e2 := integral_congr_ae (h.mul (EventuallyEq.refl _ fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ)))
    simp only [Pi.mul_apply] at e1 e2
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, B.gram_H_H_same hs hs hφ, B.gram_H_H_same hc hc hφ, B.gram_H_H_same hs hc hφ]
    linarith
  obtain ⟨K, hK, hmem, -⟩ := B.exists_common_cancellation_set (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ)
    (fun _ _ => by simp [hd])
  have hFAddHEqZero : B.F r d ⊞₂ B.H r φ = 0 := B.of_equiv2 hr hφ (by rw [hd]; exact one_ne_zero)
  rw [← B.H_smul_weight Admissibility.admissible_one ϱ hφ, ← hH, B.H_add_weight hγ hr hφ,
    hK.box_assoc2 (hmem γ () hγ).2 (hmem r () hr).2 (hmem r () hr).1, box_comm (B.H r φ), hFAddHEqZero, box_zero]

private theorem partition_element_hyp_eq_finite_kernel {n : ℕ} {E : Fin n → SampleDomain → ZMod p} (φ : CoordDual p)
    {Z : SampleDomain → hyp (Finset.range n) φ → ZMod p} (hDataZ : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) :
    partitionValue W Z = partitionValue W fun ω (a : {a : Fin n → ZMod p // ∑ α, a α * φ (Finsupp.single α 1) = 0}) =>
      ∑ α, a.1 α * E α ω := by
  refine partitionElement_eq_of_refines (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun a => ?_)
  · rw [hDataZ, hDataZ]
    exact congrFun h ⟨fun α => d.1 α, (apply_eq_sum_of_support_below φ d.2.1).symm.trans d.2.2⟩
  · set v : CoordSpace p := coordEmbedding2 Fin.valEmbedding a.1 with hWitness
    have hVCoords : ∀ α : Fin n, v α = a.1 α := fun α => by
      simp [hWitness, coordEmbedding2, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have hVCondition : supportBelow p n v := fun l hl => by
      rw [hWitness, coordEmbedding2, Fintype.linearCombination_apply] at hl
      obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hl)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hα))]
      exact Finset.mem_range.2 α.2
    simpa only [hDataZ, hVCoords] using
      congrFun h ⟨v, hVCondition, by rw [apply_eq_sum_of_support_below φ hVCondition]; simpa only [hVCoords] using a.2⟩

theorem exists_transported_family_of_signed_digits {n : ℕ} {B : SignedDigitExpansion} {E : Fin n → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : TransportedFamily p W.M, B'.m = D.m ∧
      (∀ γ (d : CoordSpace p), isAdmissibleWeight p γ → d ≠ 0 → supportBelow p n d → B'.F γ d = D.digitCone γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : CoordDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        partitionValue W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.neg2 W) ∧
      ∀ γ (φ : CoordDual p), isAdmissibleWeight p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        InFixedPolar (B'.H γ φ) ∧ B.On2 (B'.H γ φ) := by
  obtain ⟨g, hg, hneg⟩ := exists_renaming_realizing_forms (W := W) (.refl ℕ) hE hB
  set B' := (D.B (.refl ℕ)).move g with hB'
  have hF : ∀ γ (d : CoordSpace p), isAdmissibleWeight p γ → d ≠ 0 → supportBelow p n d →
      B'.F γ d = D.digitCone γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hdn => by
    rw [hB', TransportedFamily.move_F, D.link _ γ d hγ hd, D.eqv γ hγ g _ (nondegenerate_tripleForm2 hd), hg d hdn]
  have hH : ∀ φ : CoordDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
      partitionValue W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) =>
        ∑ α, d.1 α * E α ω) ⊞₂ B.neg2 W := fun φ hn h₀ => by
    rw [hB', TransportedFamily.move_height_eq2, show (D.B (.refl ℕ)).H 1 φ = hyperplaneElement2 W (.refl ℕ) (Finset.range n) φ from
      D.hyperplane_eq _ φ n hn h₀, smul_hyperplaneElement, hneg]
    exact congrArg (· ⊞₂ B.neg2 W) (partition_element_hyp_eq_finite_kernel φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  have hOfDependsOnE : ∀ {Γ : Type} {Z : SampleDomain → Γ}, determinedBy Z (fun ω α => E α ω) → B.refinesBlock Z := fun h =>
    hB.ge.trans (ker_le_of_refines h)
  have hLinearCombinationDepends : ∀ (c : Fin n → ZMod p), determinedBy (fun ω => ∑ α, c α * E α ω) (fun ω α => E α ω) :=
    fun c ω ω' h => Finset.sum_congr rfl fun α _ => by rw [show E α ω = E α ω' from congrFun h α]
  refine ⟨B', D.dimension_eq _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [hB', TransportedFamily.move_height_eq2]
    refine InFixedPolar.g (fun y hy => (inner_comm _ _).trans_le ?_) g
    exact ((TransportedFamily.isCancelledAll.weight3 (is_cancelled_all_of_globally_fixed D hy) hγ).2.1 φ ((supportedIn_range_iff.2 hn).isAdmissibleForm_of_ne_zero h₀)).le
  · obtain ⟨ϱ, hGammaLe10⟩ := hγ.2
    obtain ⟨d, hdProperty, hdWitness⟩ := exists_support_below_apply_eq_one hn h₀
    have hdNeZero : d ≠ 0 := by rintro rfl; simp at hdWitness
    have hr : isAdmissibleWeight p ((fun _ => ϱ) - γ) := (isAdmissibleWeight.const ϱ).sub2 hγ.1
    rw [H_eq_smul_add_complement B' hγ (fun μ hμ => hGammaLe10 ⟨μ, hμ, rfl⟩) ((supportedIn_range_iff.2 hn).isAdmissibleForm_of_ne_zero h₀) hdWitness, hH φ hn h₀,
      hF _ d hr hdNeZero hdProperty]
    have hcone := (on_closed_subcone (X := W.M.F) B).1
    refine hcone.box _ (hcone.smul ϱ _ (hcone.box _ ?_ _ B.on_top.2)) _ ?_
    · exact (partitionElement_fixedByStabilizer (hE.1.of_determined fun ω ω' h => funext fun a => hLinearCombinationDepends a.1 ω ω' h)).on
        (hOfDependsOnE fun ω ω' h => funext fun a => hLinearCombinationDepends a.1 ω ω' h)
    · exact ((D.eqv _ hr).perm_apply_eq_of_fixes_torsion (hg d hdProperty ▸ (nondegenerate_tripleForm2 hdNeZero).rename2 g)).on (hOfDependsOnE (hLinearCombinationDepends fun α => d α))

theorem fibre_interp_add_of_fixed {Δ : Type} {Z : SampleDomain → Δ} (he : Uniform2 (pair2 e e')) (hDataZ : Indep (pair2 e e') Z) {γ} (hγ : isAdmissibleWeight p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s) :
    fibreInterp p N (fun v => D.digitCone γ (projectiveForm e e' v) ⊞₂ y v) s =
      fibreInterp p N (fun v => D.digitCone γ (projectiveForm e e' v)) s ⊞₂ fibreInterp p N y s := by
  obtain ⟨I, hI⟩ := hDataZ.2.1
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (Admissibility.eventually_digitIndex_not_mem (Function.Embedding.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have hι : ∀ l, digitIndex p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have hsupp : ∀ n ∈ ({0, 1} : Finset ℕ), (PrimeCoordinates.e p n).support ⊆ {0, 1} := fun n hn =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hn)
  have hPairDependsOn : DependsOn (pair2 (tripleForm p ι (PrimeCoordinates.e p 0)) (tripleForm p ι (PrimeCoordinates.e p 1)))
      (Admissibility.copySupport p ι {0, 1} : Set CoordSlot) := by
    simpa using depends_on_pair_union2 (Admissibility.dependsOn_tripleForm_copySupport (ι := ι) (hsupp 0 (by simp)))
      (Admissibility.dependsOn_tripleForm_copySupport (ι := ι) (hsupp 1 (by simp)))
  have hIndexAux := indep_of_disjoint_supports hPairDependsOn hI (Admissibility.disjoint_copySupport_of_not_mem fun l _ => hι l)
  have hBasisAux := Admissibility.nondegenerate_pair_linear_forms (ι := ι) (Admissibility.linearIndependent_pair_basisVectors (p := p))
  have hPairWithZRelation : ApproxEqualJointLaws (pair2 (pair2 (tripleForm p ι (PrimeCoordinates.e p 0)) (tripleForm p ι (PrimeCoordinates.e p 1))) Z) (pair2 (pair2 e e') Z) := by
    rintro ⟨a, z⟩
    simp only [Prod.mk.injEq]
    rw [hIndexAux.2.2 a z, hDataZ.2.2 a z, hBasisAux.2 a, he.2 a]
  obtain ⟨g, hg, hgAux⟩ := Locality.conj_pair (loc_pair hBasisAux.1 hDataZ.2.1)
    (loc_pair he.1 hDataZ.2.1) hPairWithZRelation
  have hF : ∀ v, ((D.B ι).move g).F γ (pencilLine p (PrimeCoordinates.e p 0) (PrimeCoordinates.e p 1) v) = D.digitCone γ (projectiveForm e e' v) := fun v => by
    rw [TransportedFamily.move_F, D.link ι γ _ hγ (pencil_line_basis_ne_zero v),
      D.eqv γ hγ g _ (Admissibility.nondegenerate_tripleForm2 (pencil_line_basis_ne_zero v)), triple_form_pencil_line_eq_projective_form]
    congr 1
    funext ω
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrFun hg ω)
    cases v <;> simp_all [projectiveForm]
  have hMovedFamily : ∀ v ∈ N, ((D.B ι).move g).isCancelledAll (y v) := fun v hWitness d φ hφ hd => by
    rw [TransportedFamily.move_F, TransportedFamily.move_height_eq2, ← hy v hWitness g hgAux]
    exact cancelsOnSteps_smul g (is_cancelled_all_of_disjoint_support D hι (supported_on_of_fixed_by_stabilizer2 hI (hy v hWitness)) d φ hφ hd)
  simpa only [hF] using (TransportedFamily.fibre_interp_add_of_fixed ((D.B ι).move g) Admissibility.linearIndependent_pair_basisVectors hγ N y hMovedFamily s).1

end WeightedSupportData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
