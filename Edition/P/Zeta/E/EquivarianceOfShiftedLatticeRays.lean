/- Reading edition
Proves `act_pow_of_fixed`: if `IsBoundedLattice T Λ` and `a.app g Λ = Λ`, then `a.app g (Λ.pow
ι) = Λ.pow ι` for a finite type `ι`. Defines `shiftedBaseAction`: from `a : T.GroupAction2 Γ'`,
a homomorphism `f : Γ →* Γ'`, and `∀ g, a.app (f g) Λ = Λ`, it constructs an action of `Γ` on
`T.absorb_shift Λ h`. Proves `bounded_lattice_act` and `bounded_lattice_of_act`, transferring
`IsBoundedLattice` along `a.app g` and back under the stated membership hypothesis in `T.C
Unit`. Proves `actOnChains_upperRay`: under the `placeImage` equivariance hypothesis
`hEquivariant8`, `a.actOnChains g (upperRay B n z) = upperRay B (a.actOnChains g n)
(act4.toFiltration3 g z)`. The file assumes the imported definitions of `upperRay`,
`absorb_shift`, `GroupAction2`, and `IsBoundedLattice`; it contains no Frobenius hypothesis.
-/

module
public import P.Zeta.U.UpperRayRetraction

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2

section Closed

variable {T : Closed2} {Λ : T.Sub Unit} (h : IsBoundedLattice T Λ) {Γ Γ' : Type} [Group Γ] [Group Γ'] (a : T.GroupAction2 Γ')
  (f : Γ →* Γ')

private theorem act_pow_le_pow_of_act_eq (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) : a.app g (Λ₀.pow ι) ≤ Λ₁.pow ι := by
  have key : ∀ i : ι, a.app g (Λ₀.pow ι) ≤ Λ₁.comap2 (selectionMatrix ℤ fun _ : Unit => i) := by
    intro i
    have hle : Λ₀.pow ι ≤ Λ₀.comap2 (selectionMatrix ℤ fun _ : Unit => i) := by
      rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap]
      exact Finset.inf_le (Finset.mem_univ i)
    have e := a.inf_comap g (selectionMatrix ℤ fun _ : Unit => i) (Λ₀.pow ι) hP Λ₀ h₀
    rw [inf_eq_left.mpr hle, hg] at e
    rw [e]
    exact inf_le_right
  rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap Λ₁]
  exact Finset.le_inf fun i _ => key i

private theorem act_pow_eq_pow_of_act_eq (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) (hP' : Λ₁.pow ι ∈ T.C ι) :
    a.app g (Λ₀.pow ι) = Λ₁.pow ι := by
  apply le_antisymm (act_pow_le_pow_of_act_eq a g h₀ hg ι hP)
  have h₁ : Λ₁ ∈ T.C Unit := hg ▸ a.mem g Λ₀ h₀
  have hg' : a.app g⁻¹ Λ₁ = Λ₀ := by
    rw [← hg]
    exact a.inv_app_app g h₀
  have hle := act_pow_le_pow_of_act_eq a g⁻¹ h₁ hg' ι hP'
  calc Λ₁.pow ι = a.app g (a.app g⁻¹ (Λ₁.pow ι)) := (a.app_inv_app g hP').symm
    _ ≤ a.app g (Λ₀.pow ι) := (a.app_le_app_iff g (a.mem g⁻¹ _ hP') hP).mpr hle

include h in
theorem act_pow_of_fixed {g : Γ'} (hg : a.app g Λ = Λ) (ι : Type) [Fintype ι] : a.app g (Λ.pow ι) = Λ.pow ι := by
  have hΛ : Λ ∈ T.C Unit := T.closure3 Unit h.1
  have hP : Λ.pow ι ∈ T.C ι := T.closure3 ι (pow_mem_lattice h ι)
  exact act_pow_eq_pow_of_act_eq a g hΛ hg ι hP hP

def shiftedBaseAction (hf : ∀ g, a.app (f g) Λ = Λ) : (T.absorb_shift Λ h).GroupAction2 Γ where
  app g := a.app (f g)
  mem g := a.mem (f g)
  one := fun S hS => by rw [map_one]; exact a.one S hS
  mul := fun g g' _ _ S hS => by rw [map_mul]; exact a.mul _ _ S hS
  rel g := a.rel (f g)
  o := fun g ι _ => act_pow_of_fixed h a (hf g) ι
  sup g := a.sup (f g)
  map g := a.map (f g)
  inf_comap g := a.inf_comap (f g)
  blockSum g := a.blockSum (f g)
  scale2 g := a.scale2 (f g)

private theorem bounded_lattice_act (g : Γ') {Λ₀ : T.Sub Unit} (h₀ : IsBoundedLattice T Λ₀) : IsBoundedLattice T (a.app g Λ₀) := by
  obtain ⟨hL, φ, h₁, h₂⟩ := h₀
  have hC : Λ₀ ∈ T.C Unit := T.closure3 Unit hL
  have ho : T.o.pow Unit = T.o := AuxiliaryTheory.Closed2.pow_unit T.o
  have hφ : T.scale2 φ (T.o.pow Unit) ∈ T.C Unit := T.tensorPow_mem φ _ AuxiliaryTheory.Closed2.base_pow_mem_closed
  have hφ' : T.scale2 (-φ) (T.o.pow Unit) ∈ T.C Unit := T.tensorPow_mem (-φ) _ AuxiliaryTheory.Closed2.base_pow_mem_closed
  refine ⟨a.app_mem g hL, φ, ?_, ?_⟩
  · have e := (a.app_le_app_iff g hφ hC).mpr (by rw [ho]; exact h₁)
    rw [a.app_tensorPow_base, ho] at e
    exact e
  · have e := (a.app_le_app_iff g hC hφ').mpr (by rw [ho]; exact h₂)
    rw [a.app_tensorPow_base, ho] at e
    exact e

private theorem bounded_lattice_of_act (g : Γ') {Λ₀ : T.Sub Unit} (hC : Λ₀ ∈ T.C Unit) (h₀ : IsBoundedLattice T (a.app g Λ₀)) :
    IsBoundedLattice T Λ₀ := by
  have e := bounded_lattice_act a g⁻¹ h₀
  rwa [a.inv_app_app g hC] at e

end Closed

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {Γ : Type} [Group Γ] (a : B.T.GroupAction2 Γ)
  (act4 : FiniteRankModel.GroupAction2 Γ M)

private theorem centered_actOnFiltration (g : Γ) (z : M.F) : (act4.toFiltration3 g z).center2 = act4.toFiltration3 g z.center2 := by
  have hm : (act4.toFiltration3 g z).mean2 = z.mean2 := by
    unfold Filtration2.mean2
    rw [show (act4.toFiltration3 g z).extendedGroupLaw = z.extendedGroupLaw from FiniteRankModel.isoTransfer_preserves_total (act4.hom g) (act4.size2 g Unit) z]
  unfold Filtration2.center2
  rw [hm]
  apply Filtration2.ext_of_dense dense_univ
  intro c _
  simp [Filtration2.step_translate, FiniteRankModel.GroupAction2.toFiltration_step]

private theorem translate_lubMap_equivariant (hEquivariant8 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.placeImage S) = B.placeImage ((act4.hom g).app κ S))
    (g : Γ) {n : B.T.toMeasuredLattice.X} (hn : IsBoundedLattice B.T n.pt.1) (hn' : IsBoundedLattice B.T (a.actOnChains g n).pt.1)
    (y : M.F) (hy : (Set.range y.step).Finite) :
    translateWitt hn' ((B.absorb_shift (a.actOnChains g n).pt.1 hn').stageFactor.lubMap (act4.toFiltration3 g y)) =
      a.actOnChains g (translateWitt hn ((B.absorb_shift n.pt.1 hn).stageFactor.lubMap y)) := by
  set v₁ := (B.absorb_shift n.pt.1 hn).stageFactor with hv₁
  set v₂ := (B.absorb_shift (a.actOnChains g n).pt.1 hn').stageFactor with hv₂
  have hfy : (Set.range (act4.toFiltration3 g y).step).Finite := by
    have e : (act4.toFiltration3 g y).step = (act4.hom g).app Unit ∘ y.step := funext fun c => act4.toFiltration_step g y c
    rw [e, Set.range_comp]
    exact hy.image _
  have l₁ := v₁.lubMapSpec y hy
  have l₂ := v₂.lubMapSpec (act4.toFiltration3 g y) hfy
  have hmem : ∀ β : ℝ, B.T.scale2 (-β) (rebaseSub hn (B.placeImage (y.step β))) ∈ B.T.C Unit := fun β =>
    B.T.tensorPow_mem (-β) _ (v₁.pure (y.step β)).1
  have hTensorStepEq : ∀ β : ℝ, B.T.scale2 (-β) (rebaseSub hn' (B.placeImage ((act4.hom g).app Unit (y.step β)))) =
      a.app g (B.T.scale2 (-β) (rebaseSub hn (B.placeImage (y.step β)))) := by
    intro β
    have hX := (B.pure2 (y.step β)).1
    have hX' := (B.pure2 ((act4.hom g).app Unit (y.step β))).1
    set E := max (rowSchedule hn) (rowSchedule hn')
    rw [← inf_shift_eq_rebaseSub_of_le hn hX (le_max_left _ _), ← inf_shift_eq_rebaseSub_of_le hn' hX' (le_max_right _ _), ← hEquivariant8,
      AuxiliaryTheory.Closed2.pow_unit, AuxiliaryTheory.Closed2.pow_unit]
    have hXC : B.placeImage (y.step β) ∈ B.T.C Unit := hX.1
    have hTensorStepMem : B.T.scale2 (-E) (B.placeImage (y.step β)) ∈ B.T.C Unit := B.T.tensorPow_mem (-E) _ hXC
    have hPointMem : n.pt.1 ∈ B.T.C Unit := B.T.closure3 Unit n.pt.2
    rw [a.scale2 g (-β) _ ((B.T.C Unit).inf_mem hPointMem hTensorStepMem), a.inf2 g hPointMem hTensorStepMem, a.scale2 g (-E) _ hXC]
    rfl
  have hℓ₁ : (v₁.lubMap y).pt.1 ∈ B.T.C Unit := B.T.closure3 Unit (v₁.lubMap y).pt.2
  have hℓ₂ : (v₂.lubMap (act4.toFiltration3 g y)).pt.1 ∈ B.T.C Unit := B.T.closure3 Unit (v₂.lubMap (act4.toFiltration3 g y)).pt.2
  apply ImportedChain.ext
  apply Subtype.ext
  change (translateWitt hn' (v₂.lubMap (act4.toFiltration3 g y))).pt.1 = a.app g (translateWitt hn (v₁.lubMap y)).pt.1
  have e₁ : (translateWitt hn' (v₂.lubMap (act4.toFiltration3 g y))).pt.1 = (v₂.lubMap (act4.toFiltration3 g y)).pt.1 := rebaseIsometry_apply_pt hn' _
  have e₂ : (translateWitt hn (v₁.lubMap y)).pt.1 = (v₁.lubMap y).pt.1 := rebaseIsometry_apply_pt hn _
  rw [e₁, e₂]
  apply le_antisymm
  · apply l₂.2
    rintro _ ⟨β, rfl⟩
    change B.T.scale2 (-β) (rebaseSub hn' (B.placeImage ((act4.toFiltration3 g y).step β))) ≤ _
    rw [FiniteRankModel.GroupAction2.toFiltration_step, hTensorStepEq β]
    exact (a.app_le_app_iff g (hmem β) hℓ₁).mpr (l₁.1 ⟨β, rfl⟩)
  · have hLubMapLe : (v₁.lubMap y).pt.1 ≤ a.app g⁻¹ (v₂.lubMap (act4.toFiltration3 g y)).pt.1 := by
      apply l₁.2
      rintro _ ⟨β, rfl⟩
      change B.T.scale2 (-β) (rebaseSub hn (B.placeImage (y.step β))) ≤ _
      rw [← a.inv_app_app g (hmem β)]
      apply (a.app_le_app_iff g⁻¹ (a.mem g _ (hmem β)) hℓ₂).mpr
      rw [← hTensorStepEq β]
      have hβ := l₂.1 ⟨β, rfl⟩
      change B.T.scale2 (-β) (rebaseSub hn' (B.placeImage ((act4.toFiltration3 g y).step β))) ≤ _ at hβ
      rwa [FiniteRankModel.GroupAction2.toFiltration_step] at hβ
    have e := (a.app_le_app_iff g hℓ₁ (a.mem g⁻¹ _ hℓ₂)).mpr hLubMapLe
    rwa [a.app_inv_app g hℓ₂] at e

theorem actOnChains_upperRay (hEquivariant8 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.placeImage S) = B.placeImage ((act4.hom g).app κ S))
    (g : Γ) (n : B.T.toMeasuredLattice.X) (z : M.F) : a.actOnChains g (upperRay B n z) = upperRay B (a.actOnChains g n) (act4.toFiltration3 g z) := by
  by_cases hn : IsBoundedLattice B.T n.pt.1
  · have hn' : IsBoundedLattice B.T (a.actOnChains g n).pt.1 := bounded_lattice_act a g hn
    rw [upperRay_of_closed hn, upperRay_of_closed hn']
    have hFiltrationIsometry : Isometry (act4.toFiltration3 g) := FiniteRankModel.isometry_isoTransfer (act4.hom g) (act4.size2 g Unit)
    have hLubMapFunEq : (fun y => translateWitt hn' ((B.absorb_shift (a.actOnChains g n).pt.1 hn').stageFactor.lubMap (act4.toFiltration3 g y))) =
        fun y => a.actOnChains g (translateWitt hn ((B.absorb_shift n.pt.1 hn).stageFactor.lubMap y)) :=
      Continuous.ext_on Filtration2.dense_finite_step_range
        ((translateWitt hn').continuous.comp ((B.absorb_shift (a.actOnChains g n).pt.1 hn').stageFactor.lubContinuous.comp hFiltrationIsometry.continuous))
        ((a.isometry_actOnChains g).continuous.comp ((translateWitt hn).continuous.comp (B.absorb_shift n.pt.1 hn).stageFactor.lubContinuous))
        (fun y hy => translate_lubMap_equivariant B a act4 hEquivariant8 g hn hn' y hy)
    unfold IndexSet.nu2
    rw [centered_actOnFiltration act4 g z]
    exact (congrFun hLubMapFunEq z.center2).symm
  · have hn' : ¬ IsBoundedLattice B.T (a.actOnChains g n).pt.1 := fun h' =>
      hn (bounded_lattice_of_act a g (B.T.closure3 Unit n.pt.2) h')
    unfold upperRay
    rw [dif_neg hn, dif_neg hn']

end Block

end ZetaTheory.ScalarExtensionEquiv
