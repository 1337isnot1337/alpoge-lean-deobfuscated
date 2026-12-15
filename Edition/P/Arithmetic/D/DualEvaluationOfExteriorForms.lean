/- Reading edition
Defines duals of exterior powers from derivations, identifies their values with derivation
determinants and dual basis coordinates, and proves forms are determined by these
evaluations.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace wedge_representation_and_extensionality

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def ev {p : ℕ} (D : Fin p → Derivation L K K) : Module.Dual K (⋀[K]^p Ω[K⁄L]) :=
  exteriorPower.alternatingMapToDual K Ω[K⁄L] p fun a => (D a).liftKaehlerDifferential

lemma ev_wedge_eq_det {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) :
    ev D (ArithmeticCore.V.SchemeSetting2.wedgeD2 L p y) = jacobianDet7 D y := by
  rw [ev, ArithmeticCore.V.SchemeSetting2.wedgeD2, exteriorPower.alternatingMapToDual_apply_ιMulti, jacobianDet7,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp

lemma ev_wedge_sum {t p : ℕ} (D : Fin p → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    ev D (wedgeSum L c y) = ∑ a, c a * jacobianDet7 D (y a) := by
  simp [wedgeSum, map_sum, map_smul, ev_wedge_eq_det]

lemma exists_wedge_sum {p : ℕ} (ω : ⋀[K]^p Ω[K⁄L]) :
    ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), ω = wedgeSum L c y := by
  have hSpanExt := exteriorPower.ιMulti_span_of_span (R := K) (n := p)
    (hs := KaehlerDifferential.span_range_derivation L K)
  have hω : ω ∈ Submodule.span K (exteriorPower.ιMulti K p ''
      {a | Set.range a ⊆ Set.range (KaehlerDifferential.D L K)}) := by
    rw [hSpanExt]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    choose y hy using fun i => ha ⟨i, rfl⟩
    have : a = fun i => KaehlerDifferential.D L K (y i) := funext fun i => (hy i).symm
    subst this
    exact ⟨1, fun _ => 1, fun _ => y, by simp [wedgeSum, ArithmeticCore.V.SchemeSetting2.wedgeD2]⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp [wedgeSum]⟩
  | add x w _ _ hx hw =>
    obtain ⟨t, c, y, rfl⟩ := hx
    obtain ⟨t', c', y', rfl⟩ := hw
    refine ⟨t + t', Fin.append c c', Fin.append y y', ?_⟩
    simp [wedgeSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  | smul r x _ hx =>
    obtain ⟨t, c, y, rfl⟩ := hx
    exact ⟨t, fun a => r * c a, y, by simp [wedgeSum, Finset.smul_sum, mul_smul]⟩

def differentialBasis2 {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : IsDualDifferentialBasis D z) :
    Module.Basis (Fin n) K Ω[K⁄L] :=
  Module.Basis.mk (v := fun i => KaehlerDifferential.D L K (z i))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have := congrArg (D k).liftKaehlerDifferential hg
      simpa [map_sum, h.1] using this)
    (by
      refine le_trans (le_of_eq (KaehlerDifferential.span_range_derivation L K).symm) ?_
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rw [h.2 w]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma dual_basis_repr_d {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : IsDualDifferentialBasis D z)
    (w : K) (k : Fin n) : (differentialBasis2 h).repr (KaehlerDifferential.D L K w) k = D k w := by
  have e : KaehlerDifferential.D L K w = ∑ i, D i w • differentialBasis2 h i := by
    rw [h.2 w]; simp [differentialBasis2]
  rw [e, Module.Basis.repr_sum_self]

lemma exterior_power_repr_wedge_sum {t p n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : IsDualDifferentialBasis D z)
    (c : Fin t → K) (y : Fin t → Fin p → K) (s : Set.powersetCard (Fin n) p) :
    ((differentialBasis2 h).exteriorPower p).repr (wedgeSum L c y) s =
      ∑ a, c a * jacobianDet7 (D ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) (y a) := by
  rw [exteriorPower.basis_repr_apply]
  simp only [wedgeSum, map_sum, map_smul, smul_eq_mul, ArithmeticCore.V.SchemeSetting2.wedgeD2,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply, dual_basis_repr_d, jacobianDet7]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.det_transpose]
  rfl

end wedge_representation_and_extensionality

theorem wedge_representation_and_extensionality : WedgeRepresentationAndExtensionality := by
  intro L K _ _ _ _ p
  refine ⟨fun ω => wedge_representation_and_extensionality.exists_wedge_sum ω,
    fun t t' c y c' y' => ⟨fun hf D => ?_, fun n D z h hMem => ?_⟩⟩
  · have := congrArg (wedge_representation_and_extensionality.ev D) hf
    simpa [wedge_representation_and_extensionality.ev_wedge_sum] using this
  · refine ((wedge_representation_and_extensionality.differentialBasis2 h).exteriorPower p).ext_elem_iff.mpr fun s => ?_
    rw [wedge_representation_and_extensionality.exterior_power_repr_wedge_sum, wedge_representation_and_extensionality.exterior_power_repr_wedge_sum]
    exact hMem _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective

end ArithmeticCore.imports
