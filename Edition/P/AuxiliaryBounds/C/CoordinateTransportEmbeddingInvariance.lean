/- Reading edition
Constructs a transported family for each embedding of ℕ, expands coordinate forms as
finite sums, and proves families for different embeddings are linked by limits of
renamings with equal measures.
-/

module
public import P.AuxiliaryBounds.H.HyperplaneElementsFinitaryAction

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
export _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily (F_one_of_ne_zero H_one_eq F_mem_cone_of_tail gram_F_F_same measure_eq_of_lineNormSq_le lineNormSq)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (exists_rename_coords_of_expansion)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.finitaryGL
export _root_.AuxiliaryTheory.PrimeCoordinates.finitaryGL (exists_uniform_realization)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.finitaryGL
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (e_ne_zero2 exists_realization3 exists_admissible_dual_forms inner_smul_smul2 ker_restrict orbitExtension)
export _root_.AuxiliaryTheory.PrimeCoordinates (orbit_extension_apply_smul nondegenerate_coord_family projectiveVector projective_vector_ne_zero)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
namespace Admissibility
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {ι ι' : ℕ ↪ ℕ}

theorem tripleForm_eq_sum {n : ℕ} {d : CoordSpace p} (hd : supportBelow p n d) :
    tripleForm p ι d = fun ω => ∑ α : Fin n, d α * coord2 p (ι α) ω := by
  funext ω
  exact (Finsupp.sum_of_support_subset d hd _ (by simp)).trans (Finset.sum_range _)
theorem eventually_supportBelow (d : CoordSpace p) : ∀ᶠ n in atTop, supportBelow p n d :=
  ((eventually_all_finset _).2 fun l _ => eventually_gt_atTop l).mono fun _ h l hl =>
    Finset.mem_range.2 (h l hl)
omit [Fact p.Prime] in
theorem disjoint_copySupport_of_not_mem {s : Finset ℕ} {I : Finset CoordSlot} (h : ∀ l ∈ s, digitIndex p (ι l) ∉ I) :
    Disjoint (copySupport p ι s) I :=
  by simpa [copySupport, Finset.disjoint_left] using h
omit [Fact p.Prime] in
theorem eventually_digitIndex_not_mem (ι : ℕ ↪ ℕ) (I : Finset CoordSlot) : ∀ᶠ l in atTop, digitIndex p (ι l) ∉ I := by
  rw [← Nat.cofinite_eq_atTop]
  exact Tendsto.eventually (f := fun l => digitIndex p (ι l)) (Function.Injective.tendsto_cofinite
    ((Prod.mk_right_injective _).comp ι.injective)) I.eventually_cofinite_notMem
theorem exists_renaming_realizing_forms (ι : ℕ ↪ ℕ) {n : ℕ} {B : SignedDigitExpansion} {E : Fin n → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω α => E α ω) (hB : B.Is fun ω α => E α ω) : ∃ g : RenamingGroup,
      (∀ d, supportBelow p n d → rename2 g (tripleForm p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • indexElement W (copySupport p ι (Finset.range n)) = B.neg2 W := by
  obtain ⟨g, hg, hgSpec⟩ := SignedDigitExpansion.exists_rename_coords_of_expansion two_le_of_prime hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · rw [tripleForm_eq_sum hd]
    funext ω
    exact Finset.sum_congr rfl fun α _ => congrArg (d α * ·) (congrFun (hg α) ω)
  · have : copySupport p ι (Finset.range n) =
        Finset.univ.image fun α : Fin n => digitIndex p (Fin.valEmbedding.trans ι α) := by
      ext; simp [copySupport, Fin.exists_iff]
    rw [this]
    exact SignedDigitExpansion.neg_eq_of_agreeOff_eq hgSpec
theorem exists_finitaryGL_basis_to_nonzero {d : CoordSpace p} (hd : d ≠ 0) : ∃ g : finitaryGL p, g.1 (e p 0) = d := by
  obtain ⟨φ, hφ, h⟩ := exists_admissible_dual_forms ![d] (linearIndependent_unique_iff.2 hd)
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![d] φ hφ h
  exact ⟨g, by simpa using (hg 0).1⟩
theorem admissible_one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
variable [W.IsDense]
def coordinateTransport (W : ResidueClosureModel p) [W.IsDense] (ι : ℕ ↪ ℕ) : TransportedFamily p W.M where
  M₀ := W.M
  mass := W.mass
  a := act2 W ι
  X := final_consequence W ι
  B := (exists_realization3 W.mass (final_consequence W ι)).some
  φ := SubmoduleModel.Hom.id2 _
  size2 _ _ _ := rfl
theorem coordinateTransport_F_one_eq {d : CoordSpace p} (hd : d ≠ 0) : (coordinateTransport W ι).F 1 d = partitionValue W (tripleForm p ι d) :=
  TransportedFamily.F_one_of_ne_zero _ hd
theorem coordinateTransport_H_one_eq_hyperplane {φ : CoordDual p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : SupportedIn s φ) :
    (coordinateTransport W ι).H 1 φ = hyperplaneElement2 W ι s φ :=
  (TransportedFamily.H_one_eq _ (hs.isAdmissibleForm_of_ne_zero h₀)).trans (canonicalHyperplane_eq_hyperplaneElement hs)
variable {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
include hγ
theorem reindex_smul_coordinateTransport (g : finitaryGL p) {d : CoordSpace p} (hd : d ≠ 0) :
    reindex2 ι g • (coordinateTransport W ι).F γ d = (coordinateTransport W ι).F γ (g.1 d) := by
  unfold TransportedFamily.F
  rw [dif_pos hγ, dif_pos hγ]
  exact ((coordinateTransport W ι).B.weight3 ⟨γ, hγ⟩).F_equivariant2 g d hd
theorem fixedByStabilizer_coordinateTransport {d₀ : CoordSpace p} (h₀ : d₀ ≠ 0) : Invariant2 (tripleForm p ι d₀) ((coordinateTransport W ι).F γ d₀) := by
  intro g hg
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, hForallGe⟩ :=
    ((eventually_supportBelow d₀).and (eventually_forall_ge_atTop.2 (eventually_digitIndex_not_mem ι I))).exists
  refine TransportedFamily.F_mem_cone_of_tail _ (is_fibre_closed_subcone_fixed_set {g}) i d₀ h₀ hi (fun c d hd hd' => ?_)
    (fun φ hφ hPhiCond => ?_) hγ g (Set.mem_singleton g)
  · have ne : c • d₀ + d ≠ 0 := by
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
      have h0 : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h =>
        (Finset.mem_range.1 (hi h)).not_ge (hd' l hl)
      intro h
      exact Finsupp.mem_support_iff.1 hl (by simpa [h0] using DFunLike.congr_fun h l)
    rintro g rfl
    rw [coordinateTransport_F_one_eq ne, smul_partitionElement _ (loc_tripleForm _)]
    have hSymmInv : ∀ ω, tripleForm p ι d (g.1.symm ω) = tripleForm p ι d ω := fun ω =>
      tripleForm_eq_of_coord_eq fun l hl => coord_eq_iff.2 (congrFun (hI.inv2.1 ω) ⟨_, hForallGe l (hd' l hl)⟩)
    refine congrArg (partitionValue W) (funext fun ω => ?_)
    have h₁ := congrFun hg ω
    simp only [rename2, Function.comp_apply, linear_form_add, linear_form_smul] at h₁ ⊢
    rw [h₁, hSymmInv]
  · obtain ⟨n, hn⟩ := (eventually_supportedIn_range_of_admissible hφ).exists
    have hs : SupportedIn (Finset.Ico i n) φ := fun l hl => (lt_or_ge l i).elim (hPhiCond l) fun h =>
      hn l fun h' => hl (Finset.mem_Ico.2 ⟨h, Finset.mem_range.1 h'⟩)
    rintro g rfl
    rw [coordinateTransport_H_one_eq_hyperplane hφ.1 hs]
    exact supportedOn_hyperplaneElement _ φ g I hI
      (disjoint_copySupport_of_not_mem fun l hl => hForallGe l (Finset.mem_Ico.1 hl).1)
omit hγ in
theorem exists_renamings_transport_tendsto (W : ResidueClosureModel p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → RenamingGroup,
    (∀ d, ∀ᶠ n in atTop, rename2 (g n) (tripleForm p ι d) = tripleForm p ι' d) ∧ ∀ γ, isAdmissibleWeight p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (coordinateTransport W ι).F γ d) atTop (𝓝 ((coordinateTransport W ι').F γ d)) := by
  have hB : ∀ n, (SignedDigitExpansion.copySupport (copySupport p ι' (Finset.range n))).Is
      fun ω (α : Fin n) => coord2 p (ι' α) ω := fun n => by
      show Setoid.ker _ = agreeOn (copySupport p ι' (Finset.range n))
      rw [← ker_restrict]
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def, restrict_copySupport_eq_iff, funext_iff]
      simp [Fin.forall_iff]
  choose g hg hneg using fun n => exists_renaming_realizing_forms (W := W) (E := fun α ω => coord2 p (ι' α) ω) ι
    (nondegenerate_coord_family two_le_of_prime (Fin.valEmbedding.trans ι')) (hB n)
  have lim : ∀ d, ∀ᶠ n in atTop, rename2 (g n) (tripleForm p ι d) = tripleForm p ι' d := fun d =>
    (eventually_supportBelow d).mono fun n hn => (hg n d hn).trans (tripleForm_eq_sum hn).symm
  refine ⟨g, lim, fun γ hγ d hd => ((coordinateTransport W ι).pair_cone_extend (coordinateTransport W ι') (is_paired_fibre_cone_tendsto_smul g) 1 0
    (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1 d hd⟩
  · have hd : d ≠ 0 := fun h => hd (by simp [supportBelow, h])
    show Tendsto (fun n => g n • (coordinateTransport W ι).F 1 d) atTop (𝓝 ((coordinateTransport W ι').F 1 d))
    rw [coordinateTransport_F_one_eq hd, coordinateTransport_F_one_eq hd]
    refine tendsto_const_nhds.congr' ((lim d).mono fun n hn => ?_)
    beta_reduce
    rw [smul_partitionElement _ (loc_tripleForm d), hn]
  · show Tendsto (fun n => g n • (coordinateTransport W ι).H 1 φ) atTop (𝓝 ((coordinateTransport W ι').H 1 φ))
    refine tendsto_const_nhds.congr' ((eventually_supportedIn_range_of_admissible hφ).mono fun n hn => ?_)
    beta_reduce
    rw [coordinateTransport_H_one_eq_hyperplane hφ.1 hn, coordinateTransport_H_one_eq_hyperplane hφ.1 hn, smul_hyperplaneElement, (hneg n).trans (one_smul _ _), hyperplaneElement2]
    congr 2
    funext ω d
    exact (congrFun ((hg n d.1 d.2.1).trans (tripleForm_eq_sum d.2.1).symm) ω).symm
omit hγ in
theorem coordinateTransport_mass_independent (W : ResidueClosureModel p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (coordinateTransport W ι).m = (coordinateTransport W ι').m := by
  obtain ⟨g, hg, -⟩ := exists_renamings_transport_tendsto W ι ι'
  obtain ⟨n, hn, h₀⟩ := ((eventually_all.2 fun v => hg (projectiveVector v)).and (hg (e p 0))).exists
  have move : ∀ x, x ≠ 0 → rename2 (g n) (tripleForm p ι x) = tripleForm p ι' x →
      (coordinateTransport W ι').F 1 x = g n • (coordinateTransport W ι).F 1 x := fun x h0 hx => by
    rw [coordinateTransport_F_one_eq h0, coordinateTransport_F_one_eq h0, smul_partitionElement _ (loc_tripleForm x), hx]
  have line : ∀ v, pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v = projectiveVector v := fun v => by
    induction v using OnePoint.rec <;> rfl
  refine TransportedFamily.measure_eq_of_lineNormSq_le _ _ ?_ fun l => le_of_eq ?_
  · have h := (coordinateTransport W ι').gram_F_F_same admissible_one admissible_one (e_ne_zero2 0)
    rw [move _ (e_ne_zero2 0) h₀, inner_smul_smul2, TransportedFamily.gram_F_F_same _ admissible_one admissible_one (e_ne_zero2 0)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by simpa [Measure.real] using h)
  · simp only [TransportedFamily.lineNormSq, line, norm2]
    rw [← _root_.dist_smul (g n) _ 0, action_zero, smul_fibre_interp]
    simp only [move _ (projective_vector_ne_zero _) (hn _), smul_comm (g n) l]
theorem coordinateTransport_eq_orbitExtension (ι ι' : ℕ ↪ ℕ) {d : CoordSpace p} (hd : d ≠ 0) :
    (coordinateTransport W ι').F γ d = orbitExtension (tripleForm p ι (e p 0)) ((coordinateTransport W ι).F γ (e p 0)) (tripleForm p ι' d) := by
  obtain ⟨h, rfl⟩ := exists_finitaryGL_basis_to_nonzero hd
  obtain ⟨g, hg, lim⟩ := exists_renamings_transport_tendsto W ι ι'
  have fix := fixedByStabilizer_coordinateTransport (W := W) (ι := ι) hγ (e_ne_zero2 0)
  obtain ⟨n, hn⟩ := (hg (e p 0)).exists
  have eq : (coordinateTransport W ι').F γ (e p 0) = g n • (coordinateTransport W ι).F γ (e p 0) := by
    refine tendsto_nhds_unique (lim γ hγ _ (e_ne_zero2 0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg (e p 0)] with m hm
    rw [← orbit_extension_apply_smul fix, ← orbit_extension_apply_smul fix, hm, hn]
  rw [← rename_reindex_tripleForm h (e p 0), ← hn, ← reindex_smul_coordinateTransport hγ h (e_ne_zero2 0), eq, smul_smul]
  exact (orbit_extension_apply_smul fix _).symm
end Admissibility

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
