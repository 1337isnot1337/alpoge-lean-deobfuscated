/- Reading edition
Defines hyperplane elements for finitely supported linear forms, proving support
monotonicity, invariance under nonzero scaling, equivariance under the finitary linear
group, and assembling an arithmetic action structure.
-/

module

public import P.AuxiliaryBounds.H.HyperplaneElementsAndCopySupport

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (GroupAction2 partitionElement_const IsAdmissibleForm finitaryGL finitaryLinearGroup H)
export _root_.AuxiliaryTheory.PrimeCoordinates (EquivariantFiltrationPair gram_eq_zero_of_disjoint_support uniform_fibers_equiv coordForm2 linear_form_smul projectiveLimit)
export _root_.AuxiliaryTheory.PrimeCoordinates (rho2 rho_apply_linear_form rho_renaming_of_supportedOn nondegenerate_of_linearIndependent nondegenerate_pair_iff)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.finitaryLinearGroup
export _root_.AuxiliaryTheory.PrimeCoordinates.finitaryLinearGroup (Support2 eventually_supportedOn)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.finitaryLinearGroup
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
export _root_.AuxiliaryTheory.PrimeCoordinates.Uniform2 (comp)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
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

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {ι : ℕ ↪ ℕ}

theorem SupportedIn.mono {s t : Finset ℕ} {φ : CoordDual p} (h : SupportedIn s φ) (hst : s ⊆ t) :
    SupportedIn t φ := fun l hl => h l fun hls => hl (hst hls)

theorem eventually_supportedIn_range_of_admissible {φ : CoordDual p} (h : IsAdmissibleForm p φ) :
    ∀ᶠ n in atTop, SupportedIn (Finset.range n) φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h.2
  exact Filter.eventually_atTop.2 ⟨N, fun n hn l hl => hN l (by simp at hl; omega)⟩

private theorem exists_range_supportedIn {s : Finset ℕ} {φ : CoordDual p} (h : SupportedIn s φ) :
    ∃ n, SupportedIn (Finset.range n) φ :=
  ⟨s.sup id + 1, h.mono fun _ hl =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))⟩

theorem SupportedIn.isAdmissibleForm_of_ne_zero {s : Finset ℕ} {φ : CoordDual p} (h : SupportedIn s φ) (h₀ : φ ≠ 0) : IsAdmissibleForm p φ :=
  let ⟨n, hn⟩ := exists_range_supportedIn h
  ⟨h₀, Filter.eventually_atTop.2 ⟨n, fun m hm => hn m (by simpa using hm)⟩⟩

theorem supportedIn_coordForm_singleton (l : ℕ) : SupportedIn {l} (coordForm2 p l) := fun m hm => by
  simp_all [coordForm2]

def canonicalHyperplaneElement (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) (φ : CoordDual p) : W.M.F :=
  hyperplaneElement2 W ι (Finset.range (sInf {n | SupportedIn (Finset.range n) φ})) φ

theorem canonicalHyperplane_eq_hyperplaneElement [W.IsDense] {s : Finset ℕ} {φ : CoordDual p} (h : SupportedIn s φ) :
    canonicalHyperplaneElement W ι φ = hyperplaneElement2 W ι s φ := hyperplaneElement_independent_of_support (Nat.sInf_mem (exists_range_supportedIn h)) h

theorem canonicalHyperplane_coordForm [W.IsDense] (l : ℕ) : canonicalHyperplaneElement W ι (coordForm2 p l) = indexElement W (copySupport p ι {l}) := by
  have h0 : partitionValue W (forms2 ι (hyp {l} (coordForm2 p l))) = partitionValue W (fun _ : SampleDomain => ()) := by
    refine partitionElement_eq_of_refines (fun ω ω' _ => funext fun d => ?_) fun _ _ _ => rfl
    have hd : d.1 = 0 := Finsupp.ext fun m => by
      by_cases hm : m = l
      · subst hm; simpa [coordForm2] using d.2.2
      · exact Finsupp.notMem_support_iff.1 fun h => hm (by simpa using d.2.1 h)
    simp [forms2, hd, tripleForm]
  rw [canonicalHyperplane_eq_hyperplaneElement (supportedIn_coordForm_singleton l), hyperplaneElement2, h0, partitionElement_const, zero_box]

theorem partitionElement_tripleForm_basis (l : ℕ) : partitionValue W (tripleForm p ι (e p l)) = partitionValue W (restrictTo (copySupport p ι {l})) := by
  refine partitionElement_eq_of_refines (fun ω ω' h => ?_) fun ω ω' h => (restrict_copySupport_eq_iff ι).2 fun m hm => ?_
  · simpa [e, linear_form_single_one] using (restrict_copySupport_eq_iff ι (s := {l})).1 h l (Finset.mem_singleton_self l)
  · simpa [Finset.mem_singleton.1 hm, e, linear_form_single_one] using h

def reindex2 (ι : ℕ ↪ ℕ) : finitaryGL p →* RenamingGroup :=
  (rho2 p ι).comp (Subgroup.inclusion (show finitaryGL p ≤ finitaryLinearGroup (ZMod p) from fun _ h => h))

theorem rename_reindex_tripleForm (g : finitaryGL p) (d : CoordSpace p) : rename2 (reindex2 ι g) (tripleForm p ι d) = tripleForm p ι (g.1 d) :=
  rho_apply_linear_form ι two_le_of_prime _ d

def act2 (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) : GroupAction2 (finitaryGL p) W.M where
  hom := (W.act.comap2 (reindex2 ι)).hom
  one := (W.act.comap2 (reindex2 ι)).one
  mul := (W.act.comap2 (reindex2 ι)).mul
  size2 g := W.hActDim (reindex2 ι g)

theorem arithmeticAction_toFiltration_apply (g : finitaryGL p) (y : W.M.F) : (act2 W ι).toFiltration3 g y = reindex2 ι g • y := rfl

theorem supportBelow_finitaryLinear_apply {g : finitaryLinearGroup (ZMod p)} {n : ℕ} (hg : finitaryLinearGroup.Support2 g n) {d : CoordSpace p} (hd : supportBelow p n d) :
    supportBelow p n (g.1 d) := by
  have hle : Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ)).comap
        ((g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p) : CoordSpace p →ₗ[ZMod p] CoordSpace p) := by
    nth_rw 1 [Finsupp.supported_eq_span_single]
    exact Submodule.span_le.2 fun _ ⟨l, hl, e⟩ =>
      e ▸ Finset.coe_subset.2 (hg.2 l (Finset.mem_range.1 hl))
  exact Finset.coe_subset.1 (hle ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 hd)))

theorem reindex_smul_canonicalHyperplane [W.IsDense] (g : finitaryGL p) {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) :
    reindex2 ι g • canonicalHyperplaneElement W ι φ = canonicalHyperplaneElement W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  let inc := Subgroup.inclusion (show finitaryGL p ≤ finitaryLinearGroup (ZMod p) from fun _ h => h)
  obtain ⟨n, hg, hg', hn⟩ := ((finitaryLinearGroup.eventually_supportedOn (inc g)).and
    ((finitaryLinearGroup.eventually_supportedOn (inc g⁻¹)).and (eventually_supportedIn_range_of_admissible hφ))).exists
  have hn' : SupportedIn (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := fun l hl => by
    have hfix : g.1.symm (Finsupp.single l 1) = Finsupp.single l 1 := hg'.1 l (by simpa using hl)
    simpa [hfix] using hn l hl
  rw [canonicalHyperplane_eq_hyperplaneElement hn, canonicalHyperplane_eq_hyperplaneElement hn', smul_hyperplaneElement, hyperplaneElement2,
    smul_indexElement_of_renaming2 (g := reindex2 ι g) (I := copySupport p ι (Finset.range n)) (rho_renaming_of_supportedOn ι two_le_of_prime hg)]
  congr 1
  refine partitionElement_eq_of_refines (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun d => ?_)
  · have key := congrFun h ⟨g.1 d.1, supportBelow_finitaryLinear_apply hg d.2.1, by simpa using d.2.2⟩
    have e := congrFun (rename_reindex_tripleForm (ι := ι) g d.1)
    simp only [forms2, rename2, Function.comp] at key e ⊢
    rwa [e, e]
  · have key := congrFun h ⟨g.1.symm d.1, supportBelow_finitaryLinear_apply hg' d.2.1, d.2.2⟩
    have e := congrFun (rename_reindex_tripleForm (ι := ι) g (g.1.symm d.1))
    simp only [forms2, rename2, Function.comp, LinearEquiv.apply_symm_apply] at key e ⊢
    rwa [← e, ← e]

theorem canonicalHyperplane_unit_smul {c : ZMod p} (hc : c ≠ 0) (φ : CoordDual p) : canonicalHyperplaneElement W ι (c • φ) = canonicalHyperplaneElement W ι φ := by
  have hs : {n | SupportedIn (Finset.range n) (c • φ)} = {n | SupportedIn (Finset.range n) φ} := by
    ext n; simp [SupportedIn, hc]
  have hh : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by ext d; simp [hyp, hc]
  rw [canonicalHyperplaneElement, canonicalHyperplaneElement, hs, hyperplaneElement2, hyperplaneElement2, hh]

theorem nondegenerate_tripleForm2 {d : CoordSpace p} (hd : d ≠ 0) : Uniform2 (tripleForm p ι d) :=
  Uniform2.comp (nondegenerate_of_linearIndependent ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))
    (uniform_fibers_equiv (Equiv.funUnique Unit _))

theorem nondegenerate_pair_linear_forms {d d' : CoordSpace p} (h : LinearIndependent (ZMod p) ![d, d']) :
    Uniform2 (pair2 (tripleForm p ι d) (tripleForm p ι d')) :=
  Uniform2.comp (nondegenerate_of_linearIndependent ι ![d, d'] h) (uniform_fibers_equiv (finTwoArrowEquiv _))

theorem linearIndependent_pair_basisVectors : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    simpa [e] using And.intro (congrArg (· 0) hst) (congrArg (· 1) hst)

theorem partitionElement_unit_mul {c : ZMod p} (hc : c ≠ 0) (E : SampleDomain → ZMod p) : partitionValue W (fun ω => c * E ω) = partitionValue W E :=
  partitionElement_eq_of_refines (fun _ _ h => by simp only [h]) fun _ _ h => mul_left_cancel₀ hc h

theorem partitionElement_add_box_of_linearIndependent {d d' : CoordSpace p} (h : LinearIndependent (ZMod p) ![d, d']) :
    partitionValue W (tripleForm p ι (d + d')) ⊞₂ partitionValue W (tripleForm p ι d') =
      partitionValue W (tripleForm p ι d) ⊞₂ partitionValue W (tripleForm p ι d') := by
  have h' := LinearIndependent.pair_add_left_iff.2 h
  rw [← (partitionElement_pair_of_indep (nondegenerate_pair_iff.1 (nondegenerate_pair_linear_forms (ι := ι) h')).2.2).1,
    ← (partitionElement_pair_of_indep (nondegenerate_pair_iff.1 (nondegenerate_pair_linear_forms (ι := ι) h)).2.2).1]
  refine partitionElement_eq_of_refines (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
    simp only [pair2, Prod.mk.injEq, linear_form_add] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩

variable [W.IsDense]

theorem canonicalHyperplane_pair_eq {φ : CoordDual p} (hφ : SupportedIn {0, 1} φ) {d : CoordSpace p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 →
      ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    canonicalHyperplaneElement W ι φ = partitionValue W (tripleForm p ι d) ⊞₂ indexElement W (copySupport p ι {0, 1}) := by
  have hsub : hyp {0, 1} φ ⊆ Submodule.span (ZMod p) {d} := by
    intro d' hd'
    have hdDecomp : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
      ext (_ | _ | l) <;> simp [e]
      exact Finsupp.notMem_support_iff.1 fun h => by simpa using hd'.1 h
    obtain ⟨c, hc⟩ := span (d' 0) (d' 1) (by rw [← hdDecomp]; exact hd'.2)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.trans hdDecomp.symm⟩
  rw [canonicalHyperplane_eq_hyperplaneElement hφ, hyperplaneElement2, partitionElement_forms_eq_of_span_singleton hd hsub]

omit [W.IsDense] in
private theorem box_shift_add_of_orthogonal {n n' x y : W.M.F} (h : n ⊞₂ n' = 0) (hx : MetricCone.Orthogonal2 n n' x)
    (hy : MetricCone.Orthogonal2 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n) = ((x ⊞₂ y) ⊞₂ n) ⊞₂ n := by
  rw [← MetricCone.Orthogonal2.box_assoc2 h (hx.box h (compatible_self_of_box_eq_zero h)) hy, box_comm (x ⊞₂ n) y,
    ← MetricCone.Orthogonal2.box_assoc2 h hy hx, box_comm y x]

theorem canonicalHyperplane_coordForm_add_box : canonicalHyperplaneElement W ι (coordForm2 p 0 + coordForm2 p 1) ⊞₂ canonicalHyperplaneElement W ι (coordForm2 p 1) =
    canonicalHyperplaneElement W ι (coordForm2 p 0) ⊞₂ canonicalHyperplaneElement W ι (coordForm2 p 1) := by
  have s0 : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s1 : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have hSupportSub : ((-1 : ZMod p) • e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_smul.trans s1) s0)
  have hA := canonicalHyperplane_pair_eq (W := W) (ι := ι) (φ := coordForm2 p 0 + coordForm2 p 1) (fun l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [coordForm2, Ne.symm hl.1, Ne.symm hl.2]) ⟨hSupportSub, by simp [coordForm2, e]⟩ fun a b h => ⟨a, by
      simp [coordForm2, e] at h
      rw [show b = -a by linear_combination h]
      module⟩
  have hB := canonicalHyperplane_pair_eq (W := W) (ι := ι) (d := e p 0) ((supportedIn_coordForm_singleton 1).mono (by simp))
    ⟨s0, by simp [coordForm2, e]⟩ fun a b h => ⟨a, by simp [coordForm2, e] at h; simp [h]⟩
  have hC := canonicalHyperplane_pair_eq (W := W) (ι := ι) (d := e p 1) ((supportedIn_coordForm_singleton 0).mono (by simp))
    ⟨s1, by simp [coordForm2, e]⟩ fun a b h => ⟨b, by simp [coordForm2, e] at h; simp [h]⟩
  have hi : LinearIndependent (ZMod p) ![(-1 : ZMod p) • e p 1, e p 0] := by
    rw [neg_one_smul, LinearIndependent.pair_neg_left_iff]
    exact LinearIndependent.pair_symm_iff.1 linearIndependent_pair_basisVectors
  have of_equiv2 := partition_index_opposite (W := W) (copySupport p ι {0, 1})
  have h := (box_comm _ _).trans of_equiv2
  have par := fun {y : W.M.F} (hy : SupportedOn (copySupport p ι {0, 1}) y) =>
    MetricCone.Orthogonal2.symm ((of_equiv2.compatible_iff_inner_add_eq_zero _).1 hy.eval_pairing_cancels)
  rw [hA, hB, hC, box_shift_add_of_orthogonal h (par (supportedOn_partitionElement_tripleForm hSupportSub)) (par (supportedOn_partitionElement_tripleForm s0)),
    box_shift_add_of_orthogonal h (par (supportedOn_partitionElement_tripleForm s1)) (par (supportedOn_partitionElement_tripleForm s0)),
    partitionElement_add_box_of_linearIndependent hi, linear_form_smul, partitionElement_unit_mul (neg_ne_zero.2 one_ne_zero)]

def final_consequence (W : ResidueClosureModel p) [W.IsDense] (ι : ℕ ↪ ℕ) : EquivariantFiltrationPair (act2 W ι) where
  F d := partitionValue W (tripleForm p ι d)
  H := canonicalHyperplaneElement W ι
  F_equivariant2 g d _ := by rw [arithmeticAction_toFiltration_apply, smul_partitionElement _ (loc_tripleForm d), rename_reindex_tripleForm]
  H_equivariant g _ hφ := reindex_smul_canonicalHyperplane g hφ
  F_smul_weight c d hc := by rw [linear_form_smul, partitionElement_unit_mul hc]
  H_smul_weight _ φ hc := canonicalHyperplane_unit_smul hc φ
  mean := (polar_partitionElement (loc_tripleForm _)).mean2
  of_equiv2 := by
    rw [partitionElement_tripleForm_basis, canonicalHyperplane_coordForm]
    exact partition_index_opposite _
  gram_F_F_eq_zero := (partitionElement_pair_of_indep (nondegenerate_pair_iff.1 (nondegenerate_pair_linear_forms linearIndependent_pair_basisVectors)).2.2).2
  gram_F_H_eq_zero := by
    rw [canonicalHyperplane_coordForm]
    exact gram_eq_zero_of_disjoint_support (disjoint_copy_support ι (by simp)) (polar_partitionElement (loc_tripleForm _))
      (supportedOn_partitionElement_tripleForm Finsupp.support_single_subset) (supported_index_element _)
  gram_H_H_eq_zero := by
    rw [canonicalHyperplane_coordForm, canonicalHyperplane_coordForm]
    exact gram_eq_zero_of_disjoint_support (disjoint_copy_support ι (by simp)) (inFixedPolar_indexElement _) (supported_index_element _) (supported_index_element _)
  F_add_box_eq := partitionElement_add_box_of_linearIndependent linearIndependent_pair_basisVectors
  H_add_box_eq := canonicalHyperplane_coordForm_add_box

end Admissibility

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
