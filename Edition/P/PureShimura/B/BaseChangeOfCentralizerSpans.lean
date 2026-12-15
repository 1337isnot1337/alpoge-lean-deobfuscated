/- Reading edition
Proves that commuting with adjoint operators, spanning by centralizer orbits and subspace
invariance are preserved under extension of scalars along a field extension.
-/

import P.PureShimura.S.SemisimpleElementsAndEngelSubspaces

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix Polynomial Module

variable {ι k K F : Type} [Fintype ι] [DecidableEq ι] [Field k] [Field K] [Field F] [Algebra F K] {c : ι → Matrix ι ι ℤ}
  {U : Submodule F (ι → F)}
theorem map_genericFiberMap {ω : Matrix ι ι F} (a : ∀ x, ω * structureMatrix3 c F x = structureMatrix3 c F x * ω) (x) :
    ω.map (algebraMap F K) * structureMatrix3 c K x = structureMatrix3 c K x * ω.map (algebraMap F K) :=
  extend_le (K := F) (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft K (ω.map _) ∘ₗ structureMatrixLinear c K) (LinearMap.mulRight K (ω.map _) ∘ₗ structureMatrixLinear c K))
    (fun x _ => show _ * structureMatrix3 c K _ = structureMatrix3 c K _ * _ by
      simpa only [Matrix.map_mul, ad_map_ringHom] using congrArg (Matrix.map · (algebraMap F K)) (a x)) (mem_extension_iff_dual_comp_mem.2 fun _ => trivial)
theorem orbitSpan_base_change (h : ⊤ ≤ orbitSpan {ω | ∀ x, ω * structureMatrix3 c F x = structureMatrix3 c F x * ω} U) : ⊤ ≤ orbitSpan {ω | ∀ x, ω * structureMatrix3 c K x = structureMatrix3 c K x * ω} (ex K U) := by
  refine fun v _ => extend_le (K := F) (U := ⊤) (fun x a => ?_) (mem_extension_iff_dual_comp_mem.2 fun _ => trivial)
  exact orbitSpan_le (W := ((orbitSpan {ω | ∀ x, ω * structureMatrix3 c K x = structureMatrix3 c K x * ω} (ex K U)).restrictScalars F).comap ((Algebra.linearMap F K).compLeft ι))
    (fun ω a x b => Submodule.subset_span ⟨_, map_genericFiberMap a, _, mem_extend b, map_comp_mulVec2 _ ω x⟩) (h a)
theorem invariant_of_base_invariant {A : Matrix ι ι K} (h : ∀ x ∈ U, A *ᵥ (algebraMap F K ∘ x) ∈ ex K U) : ∀ x ∈ ex K U, A *ᵥ x ∈ ex K U :=
  extend_le (W := (ex K U).comap A.mulVecLin) h
theorem IsLieStructure.hundred_le_lam (h : IsLieStructure c) [CharZero k] [CharZero K] [Algebra K k] [IsAlgClosed k] [IsGalois K k]
    (sp : ⊤ ≤ orbitSpan {ω | ∀ x, ω * structureMatrix3 c F x = structureMatrix3 c F x * ω} U) (sub : ∀ x ∈ U, ∀ y ∈ U, structureMatrix3 c F x *ᵥ y ∈ U) {ω : Matrix ι ι F}
    (cm : ∀ x, ω * structureMatrix3 c F x = structureMatrix3 c F x * ω) {m : F[X]} (m1 : m.Separable) (hRoot17 : aeval ω m = 0)
    (exists_iterated_contraction : ∀ (μ : k) (v : ι → k), v ≠ 0 → (ω.map (algebraMap F K)).map (algebraMap K k) *ᵥ v = μ • v → ∀ f : K[X], f.Monic →
      f.natDegree ≤ finrank F U → ∀ α, aeval α f = 0 → ∃ p : K[X], aeval μ p = α)
    (a : ι → K) (s : (minpoly K (structureMatrix3 c K a)).Separable) (st : ∀ x ∈ U, structureMatrix3 c K a *ᵥ (algebraMap F K ∘ x) ∈ ex K U) :
    ∃ y y', (∃ s : Finset ℤ, aeval (structureMatrix3 c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧
      (∃ s : Finset ℤ, aeval (structureMatrix3 c K y') (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ structureMatrix3 c K y *ᵥ a = 0 ∧
      (∀ b b', structureMatrix3 c K y *ᵥ b = 0 → structureMatrix3 c K y *ᵥ b' = 0 → structureMatrix3 c K b *ᵥ b' = 0) ∧ ∀ b, structureMatrix3 c K a *ᵥ b = 0 ↔ structureMatrix3 c K y' *ᵥ b = 0 := by
  have q := fun a (st : ∀ x ∈ ex K U, structureMatrix3 c K a *ᵥ x ∈ ex K U) (s : IsSemisimpleMatrix ((structureMatrix3 c K a).map (algebraMap K k))) =>
    (exists_monic_annihilating (orbitSpan_base_change sp) (fun _ c => c a) st).elim fun f hf => h.exists_integral_semisimple_same_kernel (map_genericFiberMap cm)
      (isSemisimple_of_separable ((m1.map (f := algebraMap F K)).map (f := algebraMap K k)) (by
        rw [← aeval_map, ← aeval_map, hRoot17, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)])) s hf.2.2
      fun μ α v v0 e => exists_iterated_contraction μ v v0 e f hf.1 (hf.2.1.trans_le (finrank_extension_le U)) α
  obtain ⟨x, x1, hxMem, hxNe, hxMinimal⟩ := h.hMin2 (k := k) (orbitSpan_base_change sp) (fun _ => id) (fun x p => invariant_of_base_invariant fun y r => by
    rw [h.alt]
    exact neg_mem (invariant_of_base_invariant (fun x p => by rw [← ad_map_ringHom, ← map_comp_mulVec2]; exact mem_extend (sub y r x p)) x p)) (semisimple_map_of_separable_minpoly (RingHom.id _) s) (invariant_of_base_invariant st)
  obtain ⟨y, h1, h2⟩ := q x x1 hxNe
  obtain ⟨y', h3, h4⟩ := q a (invariant_of_base_invariant st) (semisimple_map_of_separable_minpoly _ s)
  exact ⟨y, y', h1, h3, (h2 a).1 hxMem, fun b b' c c' => hxMinimal b b' ((h2 b).2 c) ((h2 b').2 c'), h4⟩

end PureShimura2.BinaryField
