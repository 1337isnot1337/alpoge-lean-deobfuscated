/- Reading edition
Constructs transported vector and hyperplane families from coordinate embeddings and
proves that their measures and orbit extensions are independent of the embedding.
-/

module

public import P.PrimeCoordinates.E.EquivariantVectorAndHyperplaneFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
namespace VectorHyperplaneConstruction
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {ι ι' : ℕ ↪ ℕ}

theorem triple_form_eq_fin_sum {n : ℕ} {d : CoordSpace p} (hd : supportBelow p n d) :
    tripleForm p ι d = fun ω => ∑ α : Fin n, d α * coord2 p (ι α) ω := funext fun ω => by
  rw [tripleForm, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
theorem eventually_support_below (d : CoordSpace p) : ∀ᶠ n in atTop, supportBelow p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
theorem copy_support_disjoint {s : Finset ℕ} {I : Finset CoordSlot} (h : ∀ l ∈ s, digitIndex p (ι l) ∉ I) :
    Disjoint (copySupport p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
theorem eventually_digit_index_not_mem (ι : ℕ ↪ ℕ) (I : Finset CoordSlot) : ∀ᶠ l in atTop, digitIndex p (ι l) ∉ I := by
  have inj : Function.Injective fun l => digitIndex p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem

theorem exists_renaming_of_digit_expansion (ι : ℕ ↪ ℕ) {n : ℕ} {B : SignedDigitExpansion} {E : Fin n → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ g : RenamingGroup,
      (∀ d, supportBelow p n d → rename2 g (tripleForm p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • indexElement W (copySupport p ι (Finset.range n)) = B.neg2 W := by
  obtain ⟨g, hg, hgSpec⟩ := SignedDigitExpansion.exists_coordinate_realization twice_last_radius_le_twice_total hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [triple_form_eq_fin_sum hd, ← hg]
    rfl
  · rw [← SignedDigitExpansion.neg_eq_of_agreeOff_eq hgSpec, SignedDigitExpansion.neg2]
    congr 2
    ext m
    simp [copySupport, Fin.exists_iff]

theorem exists_automorphism_map_basis_zero {d : CoordSpace p} (hd : d ≠ 0) : ∃ g : finitaryGL p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩ : ∃ φ : CoordDual p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h : d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have : l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨coordForm2 p 0 + coordForm2 p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, coordForm2, this],
        by simpa [coordForm2, h] using hl⟩
      simp [e, coordForm2, hn.ne, hn.ne_zero.symm]
    · exact ⟨coordForm2 p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, coordForm2, hn.ne], by simp [e, coordForm2], h⟩
  let f : CoordSpace p →ₗ[ZMod p] CoordSpace p := LinearMap.id + φ.smulRight (d - e p 0)
  let f' : CoordSpace p →ₗ[ZMod p] CoordSpace p := LinearMap.id - φ.smulRight ((φ d)⁻¹ • (d - e p 0))
  have inv : f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]

theorem is_admissible_weight_one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1

variable [W.IsDense]
def coordinateTransport (W : ResidueClosureModel p) [W.IsDense] (ι : ℕ ↪ ℕ) : TransportedFamily p W.M where
  M₀ := W.M
  mass := W.mass
  a := act2 W ι
  X := final_consequence W ι
  B := (nonempty_profile_realization W.mass (final_consequence W ι)).some
  φ := SubmoduleModel.Hom.id2 _
  size2 _ _ _ := rfl
theorem coordinate_transport_F_one {d : CoordSpace p} (hd : d ≠ 0) : (coordinateTransport W ι).F 1 d = partitionValue W (tripleForm p ι d) := (coordinateTransport W ι).F_one_eq hd
theorem coordinate_transport_H_one {φ : CoordDual p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : SupportedIn s φ) :
    (coordinateTransport W ι).H 1 φ = hyperplaneElement2 W ι s φ := ((coordinateTransport W ι).H_one_eq (hs.admissible_of_ne_zero h₀)).trans (hyperplaneElement_eq_of_support hs)

variable {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
include hγ
theorem reindex_smul_F (g : finitaryGL p) {d : CoordSpace p} (hd : d ≠ 0) : reindex2 ι g • (coordinateTransport W ι).F γ d = (coordinateTransport W ι).F γ (g.1 d) := by
  rw [TransportedFamily.F, TransportedFamily.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((coordinateTransport W ι).B.weight3 ⟨γ, hγ⟩).F_equivariant g d hd

theorem F_fixed_by_triple_form_stabilizer {d₀ : CoordSpace p} (h₀ : d₀ ≠ 0) : Invariant2 (tripleForm p ι d₀) ((coordinateTransport W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, hForallGe⟩ :=
    ((eventually_support_below d₀).and (eventually_forall_ge_atTop.2 (eventually_digit_index_not_mem (p := p) ι I))).exists
  refine (coordinateTransport W ι).F_mem_cone_of_tail (fixed_set_closed_projective_op {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ hPhiCond => ?_) hγ g rfl
  · rintro g rfl
    have ne : c • d₀ + d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix : rename2 g (tripleForm p ι d) = tripleForm p ι d :=
      Renaming.rename_eq_of_disjoint hI (copy_support_disjoint fun l mem => hForallGe l (hl l mem)).symm (triple_form_depends_on subset_rfl)
    rw [coordinate_transport_F_one ne]
    refine partitionElement_fixedByStabilizer (triple_form_loc _) g (funext fun ω => ?_)
    simp only [linear_form_add, linear_form_smul]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (eventually_supported_on_range hφ).exists
    have hOnIco : SupportedIn (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (hPhiCond l) fun h => hn l (by simpa [h] using hl)
    rw [coordinate_transport_H_one hφ.1 hOnIco]
    exact supported_hyperplane_element _ φ g I hI (copy_support_disjoint fun l hl => hForallGe l (Finset.mem_Ico.1 hl).1)

omit hγ in
theorem exists_renamings_tendsto_coord_transport (W : ResidueClosureModel p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → RenamingGroup,
    (∀ d, ∀ᶠ n in atTop, rename2 (g n) (tripleForm p ι d) = tripleForm p ι' d) ∧ ∀ γ, isAdmissibleWeight p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (coordinateTransport W ι).F γ d) atTop (𝓝 ((coordinateTransport W ι').F γ d)) := by
  choose g hg neg using fun n =>
    exists_renaming_of_digit_expansion (W := W) ι (nondegenerate_coord_family twice_last_radius_le_twice_total (Fin.valEmbedding.trans ι')) (initial_coords_is_copySupport ι' (twice_last_radius_le_twice_total (p := p)) n)
  have carry : ∀ n d, supportBelow p n d → rename2 (g n) (tripleForm p ι d) = tripleForm p ι' d := fun n d hd =>
    (hg n d hd).trans (triple_form_eq_fin_sum hd).symm
  refine ⟨g, fun d => (eventually_support_below d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((coordinateTransport W ι).pair_cone_extend (coordinateTransport W ι') (action_limit_graph_closed g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀ : d ≠ 0 := fun h => hd (by simp [h, supportBelow])
    refine tendsto_const_nhds.congr' ((eventually_support_below d).mono fun n hn => ?_)
    exact (coordinate_transport_F_one h₀).trans (by simp only [coordinate_transport_F_one h₀, smul_partitionElement _ (triple_form_loc d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((eventually_supported_on_range hφ).mono fun n hn => ?_)
    refine (coordinate_transport_H_one hφ.1 hn).trans ?_
    have : rename2 (g n) (forms2 ι (hyp (Finset.range n) φ)) = forms2 ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [coordinate_transport_H_one hφ.1 hn, smul_hyperplane_element, this, neg]
    exact congrArg (_ ⊞₂ ·) (one_smul _ _).symm

omit hγ in
theorem transport_measure_eq (W : ResidueClosureModel p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (coordinateTransport W ι).m = (coordinateTransport W ι').m := by
  obtain ⟨g, -, lim⟩ := exists_renamings_tendsto_coord_transport W ι ι'
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have weight3 := (is_admissible_weight_one (p := p)).indicator3 hI
  have hTendstoProd := (continuous_inner2.tendsto _).comp ((lim _ weight3 _ h₀).prodMk_nhds (lim 1 is_admissible_weight_one _ h₀))
  have mass : ∀ ι, pairing2 ((coordinateTransport W ι).F (I.indicator 1) (e p 0)) ((coordinateTransport W ι).F 1 (e p 0)) = (coordinateTransport W ι).m.real I :=
    fun ι => by
      rw [TransportedFamily.gram_F_F_same _ weight3 is_admissible_weight_one h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h : μ ∈ I <;> simp [h]
  simp only [Function.comp_def, inner_smul_smul2, mass] at hTendstoProd
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds hTendstoProd)

theorem F_eq_orbit_extension (ι ι' : ℕ ↪ ℕ) {d : CoordSpace p} (hd : d ≠ 0) :
    (coordinateTransport W ι').F γ d = orbitExtension (tripleForm p ι (e p 0)) ((coordinateTransport W ι).F γ (e p 0)) (tripleForm p ι' d) := by
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := F_fixed_by_triple_form_stabilizer (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := exists_automorphism_map_basis_zero hd
  obtain ⟨g, carry, lim⟩ := exists_renamings_tendsto_coord_transport W ι ι'
  rw [← reindex_smul_F hγ h h₀, ← reindex_apply_linear_form, ← (orbit_extension_eqv_and_base (nondegenerate_linear_form h₀) fix).1 _ _ (nondegenerate_linear_form h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, orbit_extension_apply_smul fix]
end VectorHyperplaneConstruction

end AuxiliaryTheory.PrimeCoordinates
