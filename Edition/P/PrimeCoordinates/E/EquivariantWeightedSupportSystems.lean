/- Reading edition
Constructs weighted support systems under a density assumption and proves their linearity,
integral Gram formulas, flatness for independent coordinates, and compatibility with
projective operations.
-/

module

public import P.PrimeCoordinates.C.CoordinateTransportAndOrbitExtension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace VectorHyperplaneConstruction
variable {p : ℕ} [Fact p.Prime]

structure WeightedSupportSystem (W : ResidueClosureModel p) where
  fibre_interp_indicator_eq_box_add : (ℝ → ℝ≥0) → (SampleDomain → ZMod p) → W.M.F
  eqv : ∀ γ, isAdmissibleWeight p γ → Eqv (fibre_interp_indicator_eq_box_add γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → TransportedFamily p W.M
  sizeEq : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, isAdmissibleWeight p γ → d ≠ 0 → (B ι).F γ d = fibre_interp_indicator_eq_box_add γ (tripleForm p ι d)
  one : ∀ e, Uniform2 e → fibre_interp_indicator_eq_box_add 1 e = partitionValue W e
  firstH : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = partitionValue W (initialHyperplaneForms ι i φ) ⊞₂ indexElement W (initialCoordSet p ι i)

private theorem exists_action_of_nondegenerate {Γ : Type} [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') :
    ∃ g : RenamingGroup, rename2 g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
private theorem basis_vector_ne_zero (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

variable {W : ResidueClosureModel p}
theorem exists_pow_two_decay_bound [W.IsDense] : Nonempty (WeightedSupportSystem W) := ⟨{
  fibre_interp_indicator_eq_box_add γ := orbitExtension (tripleForm p (.refl ℕ) (e p 0)) ((coordinateTransport W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (orbit_extension_eqv_and_base (nondegenerate_linear_form (basis_vector_ne_zero 0)) (F_fixed_by_triple_form_stabilizer hγ (basis_vector_ne_zero 0))).1
  m := (coordinateTransport W (.refl ℕ)).m
  B := coordinateTransport W
  sizeEq ι := transport_measure_eq W ι _
  link ι _ _ hγ hd := F_eq_orbit_extension hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := exists_action_of_nondegenerate (nondegenerate_linear_form (ι := .refl ℕ) (basis_vector_ne_zero 0)) hE
    rw [orbit_extension_apply_smul (F_fixed_by_triple_form_stabilizer is_admissible_weight_one (basis_vector_ne_zero 0)), coordinate_transport_F_one (basis_vector_ne_zero 0), smul_partitionElement g (triple_form_loc _)]
  firstH _ _ _ h h₀ := coordinate_transport_H_one h₀ (supported_range_iff.2 h) }⟩

namespace WeightedSupportSystem
variable [W.IsDense] (D : WeightedSupportSystem W) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
  {e e' : SampleDomain → ZMod p}

section importedCharts
variable {ι : ℕ ↪ ℕ}
omit [W.IsDense] in
private theorem moved_support_eq_weighted_support (ι : ℕ ↪ ℕ) (g : RenamingGroup) (hγ : isAdmissibleWeight p γ) {d : CoordSpace p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.fibre_interp_indicator_eq_box_add γ (rename2 g (tripleForm p ι d)) := by
  rw [TransportedFamily.move_F, D.link ι γ d hγ hd, D.eqv γ hγ g _ (nondegenerate_linear_form hd)]
omit [W.IsDense] in
private theorem exists_model_for_weighted_support (he : Uniform2 e) : ∃ B : TransportedFamily p W.M, B.m = D.m ∧ ∀ {γ}, isAdmissibleWeight p γ →
    D.fibre_interp_indicator_eq_box_add γ e = B.F γ (AuxiliaryTheory.PrimeCoordinates.e p 0) := by
  obtain ⟨g, rfl⟩ := exists_action_of_nondegenerate (nondegenerate_linear_form (ι := .refl ℕ) (basis_vector_ne_zero 0)) he
  exact ⟨(D.B _).move g, D.sizeEq _, fun hγ => (D.moved_support_eq_weighted_support _ g hγ (basis_vector_ne_zero 0)).symm⟩
omit [W.IsDense] in
private theorem H_one_eq_of_supported_in_range {φ : CoordDual p} (h₀ : φ ≠ 0) {n : ℕ} (hn : SupportedIn (Finset.range n) φ) :
    (D.B ι).H 1 φ = hyperplaneElement2 W ι (Finset.range n) φ := D.firstH ι φ n (supported_range_iff.1 hn) h₀

private theorem cancels_of_disjoint_coordinates {I : Finset CoordSlot} (hI : ∀ l, digitIndex p (ι l) ∉ I) {y : W.M.F} (hy : SupportedOn I y) :
    (D.B ι).isCancelledAll y := by
  refine (D.B ι).cancelled_of_gram_nonneg (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d is_admissible_weight_one hd, D.one _ (nondegenerate_linear_form hd), inner_comm, gram_eq_zero_of_disjoint_support (copy_support_disjoint fun l _ => hI l)
      (polar_partitionElement (triple_form_loc d)) (supported_partition_triple_form subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (eventually_supported_on_range hφ).exists
    rw [D.H_one_eq_of_supported_in_range hφ.1 hn, inner_comm,
      gram_eq_zero_of_disjoint_support (copy_support_disjoint fun l _ => hI l) (polar_hyperplane_element _ φ) (supported_hyperplane_element _ φ) hy]
private theorem cancels_of_invariant (ι : ℕ ↪ ℕ) {y : W.M.F} (hy : GloballyFixed y) : (D.B ι).isCancelledAll y :=
  D.cancels_of_disjoint_coordinates (I := ∅) (by simp) fun g _ _ _ => hy g

private def coordEmbedding {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] CoordSpace p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end importedCharts

private theorem ae_mem_Ico_one_prime : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.sizeEq (.refl ℕ)]
  exact (D.B _).measure_compl_support_eq_zero

include hγ
theorem symmetric2 : EquivariantPolarFamily (D.fibre_interp_indicator_eq_box_add γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := exists_action_of_nondegenerate (nondegenerate_linear_form (ι := .refl ℕ) (basis_vector_ne_zero 0)) hE
  rw [← D.moved_support_eq_weighted_support _ g hγ (basis_vector_ne_zero 0), TransportedFamily.move_F]
  refine InFixedPolar.g (fun y hy => ?_) g
  rw [inner_comm, ((D.cancels_of_invariant _ hy).weight3 hγ).1 _ (basis_vector_ne_zero 0)]⟩
theorem scaleParameter (he : Uniform2 e) {c : ZMod p} (hc : c ≠ 0) : D.fibre_interp_indicator_eq_box_add γ (fun ω => c * e ω) = D.fibre_interp_indicator_eq_box_add γ e := by
  obtain ⟨g, rfl⟩ := exists_action_of_nondegenerate (nondegenerate_linear_form (ι := .refl ℕ) (basis_vector_ne_zero 0)) he
  rw [← D.moved_support_eq_weighted_support _ g hγ (basis_vector_ne_zero 0), ← TransportedFamily.F_smul_digit _ hγ hc, D.moved_support_eq_weighted_support _ g hγ (smul_ne_zero hc (basis_vector_ne_zero 0)), linear_form_smul]
  rfl
theorem smul (he : Uniform2 e) (c : ℝ≥0) : D.fibre_interp_indicator_eq_box_add (c • γ) e = c • D.fibre_interp_indicator_eq_box_add γ e := by
  obtain ⟨B, -, hB⟩ := D.exists_model_for_weighted_support he
  rw [hB hγ, hB (hγ.smul c), B.F_smul_weight hγ c (basis_vector_ne_zero 0)]
section Two
include hγ'
theorem add (he : Uniform2 e) : D.fibre_interp_indicator_eq_box_add (γ + γ') e = D.fibre_interp_indicator_eq_box_add γ e ⊞₂ D.fibre_interp_indicator_eq_box_add γ' e := by
  obtain ⟨B, -, hB⟩ := D.exists_model_for_weighted_support he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.F_add_weight hγ hγ' (basis_vector_ne_zero 0)]
theorem inner_eq_integral_mul (he : Uniform2 e) : pairing2 (D.fibre_interp_indicator_eq_box_add γ e) (D.fibre_interp_indicator_eq_box_add γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.exists_model_for_weighted_support he
  rw [hB hγ, hB hγ', B.gram_F_F_same hγ hγ' (basis_vector_ne_zero 0), hm]
theorem congr (he : Uniform2 e) (h : γ =ᵐ[D.m] γ') : D.fibre_interp_indicator_eq_box_add γ e = D.fibre_interp_indicator_eq_box_add γ' e := by
  obtain ⟨B, hm, hB⟩ := D.exists_model_for_weighted_support he
  rw [hB hγ, hB hγ', B.F_congr_ae hγ hγ' (hm ▸ h) (basis_vector_ne_zero 0)]
omit hγ' in
private theorem weighted_support_le_refl : Le (D.fibre_interp_indicator_eq_box_add γ) (D.fibre_interp_indicator_eq_box_add γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := exists_action_of_nondegenerate (nondegenerate_pair_linear_forms (ι := .refl ℕ) linearIndependent_first_two) hE
  obtain ⟨rfl, rfl⟩ : rename2 g (tripleForm p (.refl ℕ) (AuxiliaryTheory.PrimeCoordinates.e p 0)) = E ∧ rename2 g (tripleForm p (.refl ℕ) (AuxiliaryTheory.PrimeCoordinates.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : AuxiliaryTheory.PrimeCoordinates.e p 0 + AuxiliaryTheory.PrimeCoordinates.e p 1 ≠ 0 := fun h => by simpa [AuxiliaryTheory.PrimeCoordinates.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).F_add_box_eq hγ linearIndependent_first_two
  rwa [D.moved_support_eq_weighted_support _ g hγ (basis_vector_ne_zero 0), D.moved_support_eq_weighted_support _ g hγ (basis_vector_ne_zero 1), D.moved_support_eq_weighted_support _ g hγ ne, linear_form_add] at this
private theorem box_weight_difference (he : Uniform2 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    D.fibre_interp_indicator_eq_box_add γ e ⊞₂ D.fibre_interp_indicator_eq_box_add (γ' - γ) e = D.fibre_interp_indicator_eq_box_add γ' e := by
  rw [← D.add hγ (hγ'.sub2 hγ.1) he]
  exact D.congr (hγ.add (hγ'.sub2 hγ.1)) hγ' he (D.ae_mem_Ico_one_prime.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.fibre_interp_indicator_eq_box_add γ) (D.fibre_interp_indicator_eq_box_add γ') := by
  refine app_le_app_iff.2 (approx_le_iff_shift_invariant.2 fun E' hRenamed => ?_)
  rw [← D.box_weight_difference hγ hγ' hRenamed h]
  exact ApproxShiftInvariant.box (D.symmetric2 hγ) ((D.eqv γ hγ).perm_apply_eq_of_fixes_torsion hRenamed) ((D.eqv _ (hγ'.sub2 hγ.1)).perm_apply_eq_of_fixes_torsion hRenamed)
    (approx_le_iff_shift_invariant.1 (app_le_app_iff.1 (D.weighted_support_le_refl hγ)) E' hRenamed)
end Two
theorem mass2 (he : Uniform2 e) : pairing2 (partitionValue W e) (D.fibre_interp_indicator_eq_box_add γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  simpa [D.one e he] using D.inner_eq_integral_mul is_admissible_weight_one hγ he
omit hγ in
private theorem weighted_support_const (he : Uniform2 e) (ϱ : ℝ≥0) : D.fibre_interp_indicator_eq_box_add (fun _ => ϱ) e = ϱ • partitionValue W e := by
  rw [← D.one e he, ← D.smul is_admissible_weight_one he]
  exact congrArg (D.fibre_interp_indicator_eq_box_add · e) (funext fun _ => (mul_one ϱ).symm)
theorem le_partition {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.fibre_interp_indicator_eq_box_add γ) fun e => ϱ • partitionValue W e := fun E E' hE => by
  beta_reduce
  rw [← D.weighted_support_const (nondegenerate_pair_iff.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
theorem topPath (he : Uniform2 e) : D.fibre_interp_indicator_eq_box_add 0 e = 0 := (D.weighted_support_const he 0).trans (MetricCone.zero_smul2 _)
theorem measure_finite_support_mass : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := nondegenerate_linear_form (ι := .refl ℕ) (basis_vector_ne_zero (p := p) 0)
  have mass := D.mass2 is_admissible_weight_one he
  rw [D.one _ he, inner_self, normFromZero_partitionElement_sq he.1, he.H, ZMod.card] at mass
  exact ⟨D.sizeEq (.refl ℕ) ▸ inferInstance, D.ae_mem_Ico_one_prime, by simpa using mass.symm⟩

private theorem smul_box_sum {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • coneSum s u = coneSum s fun α => c • u α := by
  unfold coneSum
  induction s.toList with
  | nil => exact MetricCone.smul_zero2 c
  | cons a l ih => exact (smul_box c (u a) _).trans (congrArg _ ih)
private theorem box_sum_eq_zero {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : coneSum s u = 0 := by
  rw [← MetricCone.zero_smul2 (coneSum s u), smul_box_sum, coneSum, coneSum]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), MetricCone.smul_zero2])
private theorem box_sum_eq_single {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    coneSum Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), finset_box_sum_insert_of_flat (flat_subcone_two_generators (u α) 0) (Finset.notMem_erase α _),
    box_sum_eq_zero fun β hβ => h β (Finset.ne_of_mem_erase hβ), box_zero]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

private theorem weighted_support_range_subcone (he : Uniform2 e) : IsBoxCone {x | ∃ γ, isAdmissibleWeight p γ ∧ x = D.fibre_interp_indicator_eq_box_add γ e} where
  zero := ⟨0, .const 0, (D.topPath he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
private theorem gram_weighted_support_add (he : Uniform2 e) {γ₀ γ γ'} (hGammaNonneg2 : isAdmissibleWeight p γ₀) (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    pairing2 (D.fibre_interp_indicator_eq_box_add γ₀ e) (D.fibre_interp_indicator_eq_box_add (γ + γ') e) = pairing2 (D.fibre_interp_indicator_eq_box_add γ₀ e) (D.fibre_interp_indicator_eq_box_add γ e) + pairing2 (D.fibre_interp_indicator_eq_box_add γ₀ e) (D.fibre_interp_indicator_eq_box_add γ' e) := by
  obtain ⟨B, -, hB⟩ := D.exists_model_for_weighted_support he
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_common_cancellation_set (fun _ : Unit => AuxiliaryTheory.PrimeCoordinates.e p 0) (fun _ => coordForm2 p 0)
    (fun _ => (coord_dual_supported_singleton 0).admissible_of_ne_zero fun h => by simpa [coordForm2] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [AuxiliaryTheory.PrimeCoordinates.e, coordForm2]
  rw [D.add hγ hγ' he, hB hGammaNonneg2, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () hGammaNonneg2).1

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ γ α, isAdmissibleWeight p γ → D.fibre_interp_indicator_eq_box_add γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, InFixedPolar x ∧ Invariant2 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, isAdmissibleWeight p (γ α)) ∧ x = coneSum Finset.univ fun α => D.fibre_interp_indicator_eq_box_add (γ α) (E α) := by
  obtain ⟨exists_uniform_multiplier_of_lifts, indep⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨Z, -, hDataZ⟩ := exists_nondegenerate_indep Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, isAdmissibleWeight p (γ α)) (hγ' : ∀ α, isAdmissibleWeight p (γ' α)) =>
    indep_sum_with_extra_factor indep hDataZ.symm (fun α => D.weighted_support_range_subcone (exists_uniform_multiplier_of_lifts α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.symmetric2 hγ).outputNode _ (exists_uniform_multiplier_of_lifts α), (D.eqv γ hγ).perm_apply_eq_of_fixes_torsion (exists_uniform_multiplier_of_lifts α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (stabilizer_fixed_closed_subcone Z).1.zero (stabilizer_fixed_closed_subcone Z).1.zero
  simp only [box_zero, inner_zero_left2, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, isAdmissibleWeight p (γ α)) → (∀ α, isAdmissibleWeight p (γ' α)) →
      (coneSum Finset.univ fun α => D.fibre_interp_indicator_eq_box_add (γ α) (E α)) ⊞₂ (coneSum Finset.univ fun α => D.fibre_interp_indicator_eq_box_add (γ' α) (E α)) =
        coneSum Finset.univ fun α => D.fibre_interp_indicator_eq_box_add (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (exists_uniform_multiplier_of_lifts _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (box_sum_eq_zero fun α _ => D.topPath (exists_uniform_multiplier_of_lifts α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [smul_box_sum, D.smul (hγ _) (exists_uniform_multiplier_of_lifts _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, hGammaNonneg2, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ hGammaNonneg2 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ hGammaNonneg2 hγ).2.2.1,
      (prod γ₀ γ' hGammaNonneg2 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.gram_weighted_support_add (exists_uniform_multiplier_of_lifts α) (hGammaNonneg2 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [box_sum_eq_single (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.topPath (exists_uniform_multiplier_of_lifts β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (stabilizer_fixed_closed_subcone _).1.coneSum fun α _ =>
      ((D.eqv _ (hγ α)).perm_apply_eq_of_fixes_torsion (exists_uniform_multiplier_of_lifts α)).mono fun _ _ h => congrFun h α⟩

private theorem H_eq_smul_H_one_box_add_F_sub {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {γ} (hγ : isAdmissibleWeight p γ) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d = 1) :
    B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  have combined_hypotheses := (isAdmissibleWeight.const (p := p) ϱ).sub2 hγ.1
  have sum := hγ.add combined_hypotheses
  have all := (is_admissible_weight_one (p := p)).smul ϱ
  have ae : γ + ((fun _ => ϱ) - γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p from B.measure_compl_support_eq_zero).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr : B.H (ϱ • 1) φ = B.H (γ + ((fun _ => ϱ) - γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, B.gram_H_H_same all all hφ, B.gram_H_H_same sum sum hφ, B.gram_H_H_same all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b : ℝ≥0 => (a * b : ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b : ℝ≥0 => ((ϱ • (1 : ℝ → ℝ≥0)) μ * b : ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_common_cancellation_set (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have of_equiv2 : B.F _ d ⊞₂ B.H _ φ = 0 := B.of_equiv2 combined_hypotheses hφ (hd ▸ one_ne_zero)
  rw [← B.H_smul_weight is_admissible_weight_one ϱ hφ, congr, B.H_add_weight hγ combined_hypotheses hφ,
    flat.box_assoc2 (mem _ () hγ).2 (mem _ () combined_hypotheses).2 (mem _ () combined_hypotheses).1, box_comm (B.H _ φ) (B.F _ d), of_equiv2,
    box_zero]

omit [W.IsDense] in
private theorem exists_supported_vector_eval_eq_one {n : ℕ} {φ : CoordDual p} (hn : SupportedIn (Finset.range n) φ) (h₀ : φ ≠ 0) :
    ∃ d, supportBelow p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => dual_eq_zero_of_support fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]

omit [W.IsDense] in
private theorem hyperplane_partition_eq_fin_sum {n : ℕ} {E : Fin n → SampleDomain → ZMod p} (φ : CoordDual p)
    {Z : SampleDomain → hyp (Finset.range n) φ → ZMod p} (hDataZ : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) : partitionValue W Z =
      partitionValue W fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω := by
  have apply : ∀ d, supportBelow p n d → φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine partitionElement_eq_of_refines (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [hDataZ, hDataZ]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val : ∀ α : Fin n, coordEmbedding Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [coordEmbedding, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have hAll : supportBelow p n (coordEmbedding Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [coordEmbedding, Fintype.linearCombination_apply, fun α : Fin n => (α.2.trans_le h).ne]))
    simpa only [hDataZ, val] using congrFun h ⟨_, hAll, by simpa only [apply _ hAll, val] using a.2⟩

theorem exists_model_for_coordinate_family {n : ℕ} {B : SignedDigitExpansion} {E : Fin n → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : TransportedFamily p W.M, B'.m = D.m ∧
      (∀ γ (d : CoordSpace p), isAdmissibleWeight p γ → d ≠ 0 → supportBelow p n d → B'.F γ d = D.fibre_interp_indicator_eq_box_add γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : CoordDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        partitionValue W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.neg2 W) ∧
      ∀ γ (φ : CoordDual p), isAdmissibleWeight p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        InFixedPolar (B'.H γ φ) ∧ B.On2 (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := exists_renaming_of_digit_expansion (W := W) (.refl ℕ) hE hB
  have hF : ∀ γ (d : CoordSpace p), isAdmissibleWeight p γ → d ≠ 0 → supportBelow p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.fibre_interp_indicator_eq_box_add γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hn => by
    rw [D.moved_support_eq_weighted_support _ g hγ hd, hg d hn]
  have hH : ∀ φ : CoordDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      partitionValue W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
        B.neg2 W := fun φ hn h₀ => by
    rw [TransportedFamily.move_H, D.H_one_eq_of_supported_in_range h₀ (supported_range_iff.2 hn), smul_hyperplane_element, neg]
    exact congrArg (· ⊞₂ _) (hyperplane_partition_eq_fin_sum φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.sizeEq _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [TransportedFamily.move_H]
    refine InFixedPolar.g (fun y hy => ?_) g
    rw [inner_comm, ((D.cancels_of_invariant _ hy).weight3 hγ).2.1 φ ((supported_range_iff.2 hn).admissible_of_ne_zero h₀)]
  · obtain ⟨ϱ, hRhoSpec⟩ := hγ.2
    obtain ⟨d, hAll, hd⟩ := exists_supported_vector_eval_eq_one (supported_range_iff.2 hn) h₀
    have d₀ : d ≠ 0 := fun h => by simp [h] at hd
    have combined_hypotheses := (isAdmissibleWeight.const (p := p) ϱ).sub2 hγ.1
    have on : ∀ {Γ : Type} {Z : SampleDomain → Γ}, determinedBy Z (fun ω α => E α ω) → B.refinesBlock Z := fun h =>
      hB.ge.trans (ker_le_of_refines h)
    have sum : ∀ {ω ω' : SampleDomain} (a : Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α * E α ω = ∑ α, a α * E α ω' := fun a h => by simp only [congrFun h _]
    rw [H_eq_smul_H_one_box_add_F_sub _ hγ (fun μ hμ => hRhoSpec ⟨μ, hμ, rfl⟩) ((supported_range_iff.2 hn).admissible_of_ne_zero h₀) hd, hH φ hn h₀, hF _ d combined_hypotheses d₀ hAll]
    refine (on_closed_subcone B).1.box _ ((on_closed_subcone B).1.smul ϱ _ ((on_closed_subcone B).1.box _ ?_ _ B.on_top.2)) _ ?_
    · exact (partitionElement_fixedByStabilizer (hE.1.of_determined fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ combined_hypotheses).perm_apply_eq_of_fixes_torsion (hg d hAll ▸ (nondegenerate_linear_form d₀).rename2 g)).on (on fun _ _ h => sum _ h)

omit [W.IsDense] in
private theorem linear_form_projective_direction (ι : ℕ ↪ ℕ) (d d' : CoordSpace p) (v : OnePoint (ZMod p)) :
    tripleForm p ι (pencilLine p d d' v) = projectiveForm (tripleForm p ι d) (tripleForm p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [pencilLine, projectiveForm, linear_form_add, linear_form_smul, ZMod.natCast_zmod_val]
omit [W.IsDense] in
private theorem basis_projective_direction_ne_zero (v : OnePoint (ZMod p)) : pencilLine p (AuxiliaryTheory.PrimeCoordinates.e p 0) (AuxiliaryTheory.PrimeCoordinates.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact basis_vector_ne_zero 1
  | coe s => exact fun h => by simpa [pencilLine, AuxiliaryTheory.PrimeCoordinates.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
private theorem approx_equal_joint_laws_pair_of_indep {Γ Δ : Type} [Fintype Γ] {E E' : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (hRenamed : Uniform2 E')
    (h : Indep E Z) (h' : Indep E' Z) : ApproxEqualJointLaws (pair2 E Z) (pair2 E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, hRenamed.2]

theorem projective_box_split_orthogonal {Δ : Type} {Z : SampleDomain → Δ} (he : Uniform2 (pair2 e e')) (hDataZ : Indep (pair2 e e') Z) {γ} (hγ : isAdmissibleWeight p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s) :
    fibreInterp p N (fun v => D.fibre_interp_indicator_eq_box_add γ (projectiveForm e e' v) ⊞₂ y v) s =
      fibreInterp p N (fun v => D.fibre_interp_indicator_eq_box_add γ (projectiveForm e e' v)) s ⊞₂ fibreInterp p N y s := by
  obtain ⟨I, hI⟩ := hDataZ.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_digit_index_not_mem (p := p) (.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have hShiftedNotMem : ∀ l, digitIndex p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have exists_uniform_multiplier_of_lifts := nondegenerate_pair_linear_forms (ι := ι) (linearIndependent_first_two (p := p))
  have dep : DependsOn (pair2 (tripleForm p ι (AuxiliaryTheory.PrimeCoordinates.e p 0)) (tripleForm p ι (AuxiliaryTheory.PrimeCoordinates.e p 1))) (copySupport p ι {0, 1} : Set CoordSlot) :=
    fun _ _ h => Prod.ext (triple_form_depends_on (Finsupp.support_single_subset.trans (by simp)) h)
      (triple_form_depends_on (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (exists_uniform_multiplier_of_lifts.1.pair2 ⟨I, hI⟩) (he.1.pair2 ⟨I, hI⟩)
    (approx_equal_joint_laws_pair_of_indep exists_uniform_multiplier_of_lifts he (indep_of_disjoint_supports dep hI (copy_support_disjoint fun l _ => hShiftedNotMem l)) hDataZ)
  obtain ⟨rfl, rfl, fix⟩ : rename2 g (tripleForm p ι (AuxiliaryTheory.PrimeCoordinates.e p 0)) = e ∧ rename2 g (tripleForm p ι (AuxiliaryTheory.PrimeCoordinates.e p 1)) = e' ∧ rename2 g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line : ∀ v, g • (D.B ι).F γ (pencilLine p (AuxiliaryTheory.PrimeCoordinates.e p 0) (AuxiliaryTheory.PrimeCoordinates.e p 1) v) =
      D.fibre_interp_indicator_eq_box_add γ (projectiveForm (rename2 g (tripleForm p ι (AuxiliaryTheory.PrimeCoordinates.e p 0))) (rename2 g (tripleForm p ι (AuxiliaryTheory.PrimeCoordinates.e p 1))) v) := fun v => by
    rw [← TransportedFamily.move_F, D.moved_support_eq_weighted_support ι g hγ (basis_projective_direction_ne_zero v), linear_form_projective_direction]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).projective_box_split_orthogonal linearIndependent_first_two hγ N y (fun v hWitness => D.cancels_of_disjoint_coordinates hShiftedNotMem ((hy v hWitness).supported_on_of_depends_on hI)) s).1
  simp only [smul_box2, smul_projective_op, line] at this
  rwa [projective_op_congr N (fun v hWitness => hy v hWitness g fix), projective_op_congr N fun v hWitness => congrArg (_ ⊞₂ ·) (hy v hWitness g fix)] at this
end WeightedSupportSystem

end AuxiliaryTheory.PrimeCoordinates
