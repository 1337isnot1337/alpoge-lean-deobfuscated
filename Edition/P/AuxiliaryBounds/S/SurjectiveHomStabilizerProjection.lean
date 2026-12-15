/- Reading edition
Splits surjective additive homomorphisms into kernel and image coordinates and shows that
stabilizer projections and meet operations are compatible with pushing random variables
forward along such maps.
-/

module

public import P.AuxiliaryBounds.L.LiftStepsAndOrderedLevelTower

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (determined_comp factors_through_self)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
export _root_.AuxiliaryTheory.PrimeCoordinates.Indep (box_assoc2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (proj_box_eq_of_indep)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.FiniteBound
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem exists_section_kernel_coordinates (φ : Γ →+ Δ) (hφ : Function.Surjective φ) :
    ∃ (s : Δ → Γ) (ψ : Γ → φ.ker), (∀ x, s (φ x) + ψ x = x) ∧
      (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨t, hs⟩ := hφ.hasRightInverse
  refine ⟨t, fun x => ⟨x - t (φ x), by simp [hs _]⟩,
    fun x => add_sub_cancel _ _, fun x k => Subtype.ext ?_, fun x y h => ?_, fun ⟨k, d⟩ => ?_⟩
  · change x + (k : Γ) - _ = k + (x - _)
    rw [map_add, AddMonoidHom.mem_ker.1 k.2, add_zero]
    abel
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [h.2] at h
    exact sub_left_injective h.1
  · have hd : φ (t d + k) = d := by
      rw [map_add, AddMonoidHom.mem_ker.1 k.2, hs, add_zero]
    exact ⟨_, Prod.ext (Subtype.ext (by simp only [hd]; abel)) hd⟩
variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : SampleDomain → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem nondegenerate_indep_of_bijective_pair (hE : Uniform2 E) {ψ : Γ → Θ} {φ : Γ → Δ}
    (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : SampleDomain → Λ} (h : Indep Z E) : Uniform2 (ψ ∘ E) ∧ Indep (ψ ∘ E) (pair2 Z (φ ∘ E)) := by
  have u : Uniform2 (pair2 (ψ ∘ E) (φ ∘ E)) := Locality.nondegenerate_comp_equiv hE (Equiv.ofBijective _ bij)
  obtain ⟨u, -, i⟩ := nondegenerate_pair_iff.1 u
  exact ⟨u, (Indep.box_assoc2 (h.mono (Locality.factors_through_self Z)
    (Locality.determined_comp E fun x => (ψ x, φ x))) i).2⟩
variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]
theorem stabilizer_proj_eq_of_maps_kernel_onto {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ}
    (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (jet_block_map_eq_top : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y)
    (hE : Uniform2 (pair2 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : Invariant2 (χ ∘ E') y) : stabilizerProj E (c • partitionValue W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      stabilizerProj (φ ∘ E) (c • partitionValue W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  open Locality in
  classical
  obtain ⟨hENondegenerate, hEPrimeNondegenerate, hEIndep⟩ := nondegenerate_pair_iff.1 hE
  set Z := fun ω => E ω + μ (E' ω)
  obtain ⟨-, ψ, -, hψ, hPsiBijective⟩ := exists_section_kernel_coordinates φ hφ
  obtain ⟨s, ψ', hs, -, hPsiPrimeBijective⟩ := exists_section_kernel_coordinates χ hχ
  obtain ⟨hKernelNondegenerate, iK⟩ := nondegenerate_indep_of_bijective_pair hEPrimeNondegenerate hPsiPrimeBijective hEIndep
  let μ' := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x =>
    AddMonoidHom.mem_ker.2 (maps x (AddMonoidHom.mem_ker.1 x.2))
  have hMuSurjective : Function.Surjective μ' := fun k => by
    obtain ⟨x, hx, e⟩ := jet_block_map_eq_top k (AddMonoidHom.mem_ker.1 k.2)
    exact ⟨⟨x, AddMonoidHom.mem_ker.2 hx⟩, Subtype.ext e⟩
  have hPsiZIndep : Indep (ψ ∘ Z) (pair2 E (χ ∘ E')) := by
    convert (Indep.shearMatrix (hKernelNondegenerate.comp (uniform_fibers_surjective_add_hom μ' hMuSurjective)) (iK.mono (determined_comp _ μ') (factors_through_self _))
      fun t => Equiv.addRight (ψ (t.1 + μ (s t.2)))).2 using 1
    funext ω
    show ψ (E ω + μ (E' ω)) = _
    simp only [Equiv.coe_addRight, ← hψ]
    conv_lhs => rw [← hs (E' ω)]
    rw [map_add, add_assoc]
    rfl
  have hPhiMuEqOfChiEq : ∀ a b, χ a = χ b → φ (μ a) = φ (μ b) := fun a b h => by
    have := maps (a - b) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at this
  have hFactorThrough : ∀ {Λ : Type} (f : Γ → Λ) (hf : ∀ a b, f a = f b → φ a = φ b),
      determinedBy (φ ∘ Z) (pair2 (f ∘ E) (χ ∘ E')) := fun f hf ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    change φ (E ω + μ (E' ω)) = φ (E ω' + μ (E' ω'))
    rw [map_add, map_add, hf _ _ e₁, hPhiMuEqOfChiEq _ _ e₂]
  have loc : Loc Z := hE.1.comp fun p => p.1 + μ p.2
  have fix : ∀ {Λ : Type} (f : Γ → Λ), Invariant2 (f ∘ Z) (c • partitionValue W (f ∘ Z)) :=
    fun f => (stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer (loc.comp f))
  have n := (polar_partitionElement (W := W) (loc.comp ψ)).smul c
  have f₀ := hFactorThrough id fun _ _ => congrArg φ
  have hFixMono := (fix φ).mono f₀
  have hT := hy.mono (snd_factors_through_pair E (χ ∘ E'))
  rw [((partitionElement_eq_of_refines (determined_comp Z fun x => (ψ x, φ x)) fun _ _ e => hPsiBijective.1 e).symm.trans
    (partitionElement_pair_of_indep (hPsiZIndep.mono (factors_through_self _) f₀)).1), smul_box, ← (dist_box_and_assoc_of_indep hPsiZIndep n (fix ψ) hFixMono hT).2,
    proj_box_eq_of_indep hPsiZIndep (fst_factors_through_pair _ _) n (fix ψ)
      ((stabilizer_fixed_closed_subcone _).1.box _ hFixMono _ hT)]
  have key := pair_proj_box_of_indep (nondegenerate_indep_of_bijective_pair hENondegenerate hPsiBijective (hEIndep.symm.mono (determined_comp _ χ) (factors_through_self E))).2
    (snd_factors_through_pair _ _) (fun q _ => (gram_zero_left4 q).le)
    (stabilizer_fixed_closed_subcone _).1.zero (((stabilizer_fixed_closed_subcone _).1.box _ ((fix φ).mono (hFactorThrough φ fun _ _ => id))
      _ (hy.mono (snd_factors_through_pair _ _))).mono (determined_comp _ Prod.swap))
  rw [zero_box, zero_box] at key
  rw [← stabilizer_proj_eq_of_mutual_dep (determined_comp E fun x => (ψ x, φ x)) fun _ _ e => hPsiBijective.1 e]
  exact key
theorem meet_comp_surjective {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (SampleDomain → Δ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) (hE : Uniform2 E) : meet2 W c (fun E => y (φ ∘ E)) E = meet2 W c y (φ ∘ E) := by
  obtain ⟨E', u', i⟩ := exists_nondegenerate_indep Γ hE.1
  have b := uniform_fibers_surjective_add_hom φ hφ
  have u := nondegenerate_pair_iff.2 ⟨hE, u', i.symm⟩
  have key := stabilizer_proj_eq_of_maps_kernel_onto hφ hφ (μ := AddMonoidHom.id Γ) (fun _ h => h)
    (fun x hx => ⟨x, hx, rfl⟩) u c (hy.perm_apply_eq_of_fixes_torsion (u'.comp b))
  simp only [AddMonoidHom.id_apply, map_add] at key
  rw [projected_shift_eq_of_pair (hy.comp b) c u, projected_shift_eq_of_pair hy c (nondegenerate_pair_iff.2
    ⟨hE.comp b, u'.comp b, i.symm.mono (Locality.determined_comp _ _)
      (Locality.determined_comp _ _)⟩), box_comm _ (c • _), box_comm _ (c • _)]
  exact key
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.FiniteBound
