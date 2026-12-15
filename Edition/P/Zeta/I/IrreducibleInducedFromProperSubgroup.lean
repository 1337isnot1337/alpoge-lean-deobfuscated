/- Reading edition
Proves that a faithful irreducible finite-dimensional complex representation of a finite
group with a noncentral normal abelian subgroup has its character induced from a proper
subgroup.
-/

module

public import P.Zeta.I.InducedCharacterPredicates
public import P.Zeta.C.CharactersOfPermutedSummands
public import P.Zeta.N.NormalAbelianWeightSpaces

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module

theorem exists_proper_induced_character {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hirr : isIrreducibleRep τ) (hFaithful : Function.Injective τ)
    (A : Subgroup H) (hA : A.Normal) (hComm7 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hnc : ¬ A ≤ Subgroup.center H) :
    ∃ (S : Subgroup H) (W' : Type) (_ : AddCommGroup W') (_ : Module ℂ W')
      (_ : FiniteDimensional ℂ W') (τ' : Representation ℂ S W'),
      S ≠ ⊤ ∧ ∀ h : H, τ.character h = inducedFunction2 S τ'.character h := by
  haveI := hirr.1
  have hind : iSupIndep (NormalAbelianWeights.jointEigenspace τ A) := NormalAbelianWeights.iSupIndep_weightSpace τ hComm7
  have htop : ⨆ χ, NormalAbelianWeights.jointEigenspace τ A χ = ⊤ := NormalAbelianWeights.iSup_weightSpace_eq_top τ hComm7
  letI : Fintype {χ : A → ℂ // NormalAbelianWeights.jointEigenspace τ A χ ≠ ⊥} :=
    hind.fintypeNeBotOfFiniteDimensional
  letI : MulAction H {χ : A → ℂ // NormalAbelianWeights.jointEigenspace τ A χ ≠ ⊥} := NormalAbelianWeights.weightSpaceAction τ hA
  set V : {χ : A → ℂ // NormalAbelianWeights.jointEigenspace τ A χ ≠ ⊥} → Submodule ℂ W :=
    fun i => NormalAbelianWeights.jointEigenspace τ A i.1
  have hIndepV2 : iSupIndep V := hind.comp Subtype.val_injective
  have hSupVTop : ⨆ i, V i = ⊤ := by
    rw [← htop]
    exact iSup_ne_bot_subtype (NormalAbelianWeights.jointEigenspace τ A)
  have hCharacterAction : ∀ (g : H) (i : {χ : A → ℂ // NormalAbelianWeights.jointEigenspace τ A χ ≠ ⊥}),
      ∀ v ∈ V i, τ g v ∈ V (g • i) :=
    fun g i v hWitness => NormalAbelianWeights.rep_mem_weightSpace_conjChar τ hA g i.1 v hWitness
  obtain ⟨i₀⟩ : Nonempty {χ : A → ℂ // NormalAbelianWeights.jointEigenspace τ A χ ≠ ⊥} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hb : ⨆ i, V i = ⊥ := iSup_of_empty _
    exact bot_ne_top (hb.symm.trans hSupVTop)
  have hOrbitSurjective : ∀ i, ∃ x : H, x • i₀ = i :=
    PermutedSummands.transitive_of_irreducible V hIndepV2 τ hCharacterAction i₀ hirr (fun i => i.2)
  refine ⟨MulAction.stabilizer H i₀, V i₀, inferInstance, inferInstance, inferInstance,
    PermutedSummands.stabilizerRep V τ hCharacterAction i₀, ?_,
    PermutedSummands.character_eq_induced_of_transitive V hIndepV2 hSupVTop τ hCharacterAction i₀ hOrbitSurjective⟩
  intro hS
  apply hnc
  have hAllEqBase : ∀ i, i = i₀ := fun i => by
    obtain ⟨x, rfl⟩ := hOrbitSurjective i
    have hx : x ∈ MulAction.stabilizer H i₀ := by
      rw [hS]
      exact Subgroup.mem_top x
    exact MulAction.mem_stabilizer_iff.mp hx
  have hV : ∀ v : W, v ∈ V i₀ := fun v => by
    have hWitness : v ∈ ⨆ i, V i := hSupVTop ▸ Submodule.mem_top
    rwa [show (⨆ i, V i) = V i₀ from
      le_antisymm (iSup_le fun i => by rw [hAllEqBase i]) (le_iSup V i₀)] at hWitness
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  apply hFaithful
  refine LinearMap.ext fun v => ?_
  have h1 : ∀ w : W, τ a w = i₀.1 ⟨a, ha⟩ • w := fun w =>
    (NormalAbelianWeights.mem_weightSpace_iff4 τ A).mp (hV w) ⟨a, ha⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h1, map_smul]

end ZetaTheory
