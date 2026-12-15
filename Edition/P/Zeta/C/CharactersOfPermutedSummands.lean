/- Reading edition
Constructs projections onto independent spanning summands, decomposes traces into diagonal
blocks, and identifies the character under a transitive action with the induced stabilizer
character.
-/

module

public import P.Zeta.I.InducedCharacterPredicates
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace ZetaTheory.PermutedSummands

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {I : Type} [Fintype I]

variable (V : I → Submodule ℂ W) (hind : iSupIndep V) (htop : ⨆ i, V i = ⊤)

include hind htop in
theorem isCompl_summand_iSup_others (i : I) :
    IsCompl (LinearMap.range (V i).subtype) (⨆ j, ⨆ (_ : j ≠ i), V j) := by
  rw [Submodule.range_subtype]
  refine ⟨hind i, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  rw [← htop]
  refine iSup_le fun j => ?_
  by_cases h : j = i
  · subst h
    exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le j h le_rfl)

noncomputable def proj (i : I) : W →ₗ[ℂ] V i :=
  LinearMap.linearProjOfIsCompl _ (V i).subtype (V i).injective_subtype
    (isCompl_summand_iSup_others V hind htop i)

theorem proj_of_mem {i : I} {v : W} (hWitness : v ∈ V i) : proj V hind htop i v = (⟨v, hWitness⟩ : V i) := by
  unfold proj
  exact LinearMap.linearProjOfIsCompl_apply_left (q := ⨆ j, ⨆ (_ : j ≠ i), V j)
    (i := (V i).subtype) (hi := (V i).injective_subtype) (h := isCompl_summand_iSup_others V hind htop i)
    (x := ⟨v, hWitness⟩)

theorem proj_eq_zero_of_mem_other {i j : I} (hij : j ≠ i) {v : W} (hWitness : v ∈ V j) :
    proj V hind htop i v = 0 := by
  unfold proj
  exact LinearMap.linearProjOfIsCompl_apply_right' (q := ⨆ j, ⨆ (_ : j ≠ i), V j)
    (i := (V i).subtype) (hi := (V i).injective_subtype) (h := isCompl_summand_iSup_others V hind htop i)
    (x := v) (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hij hWitness))

theorem sum_subtype_comp_proj_eq_id :
    ∑ i, (V i).subtype ∘ₗ proj V hind htop i = LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.id_apply]
  have hw : w ∈ ⨆ i, V i := htop ▸ Submodule.mem_top
  refine Submodule.iSup_induction V
    (motive := fun w => (∑ i, (V i).subtype ∘ₗ proj V hind htop i) w = w) hw ?_ ?_ ?_
  · intro j v hWitness
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp [proj_of_mem V hind htop hWitness]
    · intro i _ hij
      simp [proj_eq_zero_of_mem_other V hind htop (Ne.symm hij) hWitness]
    · simp
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy]

noncomputable def diagonalBlock (i : I) (f : W →ₗ[ℂ] W) : V i →ₗ[ℂ] V i :=
  proj V hind htop i ∘ₗ f ∘ₗ (V i).subtype

theorem trace_eq_sum_diagonalBlock (f : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ W f = ∑ i, LinearMap.trace ℂ (V i) (diagonalBlock V hind htop i f) := by
  conv_lhs => rw [← LinearMap.comp_id f, ← sum_subtype_comp_proj_eq_id V hind htop]
  rw [show f ∘ₗ ∑ i, (V i).subtype ∘ₗ proj V hind htop i =
      ∑ i, f ∘ₗ ((V i).subtype ∘ₗ proj V hind htop i) from
    LinearMap.ext fun w => by simp [LinearMap.sum_apply], map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  rfl

section Action

variable [MulAction H I] (τ : Representation ℂ H W)
  (hActionMapsTo : ∀ (g : H) (i : I), ∀ v ∈ V i, τ g v ∈ V (g • i))

include hActionMapsTo in
theorem diagonalBlock_eq_zero_of_moved {g : H} {i : I} (hg : g • i ≠ i) :
    diagonalBlock V hind htop i (τ g) = 0 := by
  refine LinearMap.ext fun v => ?_
  simp [diagonalBlock, proj_eq_zero_of_mem_other V hind htop hg (hActionMapsTo g i v v.2)]

include hActionMapsTo in
theorem proj_smul_apply (x : H) (i : I) (w : W) :
    (proj V hind htop (x • i) (τ x w) : W) = τ x (proj V hind htop i w) := by
  have hw : w ∈ ⨆ j, V j := htop ▸ Submodule.mem_top
  refine Submodule.iSup_induction V (motive := fun w =>
    (proj V hind htop (x • i) (τ x w) : W) = τ x (proj V hind htop i w)) hw ?_ ?_ ?_
  · intro j v hWitness
    by_cases h : j = i
    · subst h
      rw [proj_of_mem V hind htop (hActionMapsTo x j v hWitness), proj_of_mem V hind htop hWitness]
    · rw [proj_eq_zero_of_mem_other V hind htop (fun e => h (MulAction.injective x e)) (hActionMapsTo x j v hWitness),
        proj_eq_zero_of_mem_other V hind htop h hWitness]
      simp
  · simp
  · intro a b ha hb
    simp only [map_add, Submodule.coe_add, ha, hb]

include hActionMapsTo in
theorem trace_diagonalBlock_smul (x g : H) (i : I) :
    LinearMap.trace ℂ (V (x • i)) (diagonalBlock V hind htop (x • i) (τ g)) =
      LinearMap.trace ℂ (V i) (diagonalBlock V hind htop i (τ (x⁻¹ * g * x))) := by
  have hb : ∀ v ∈ V (x • i), τ x⁻¹ v ∈ V i := fun v hWitness => by
    have := hActionMapsTo x⁻¹ (x • i) v hWitness
    rwa [inv_smul_smul] at this
  set a : V i →ₗ[ℂ] V (x • i) := (τ x).restrict (hActionMapsTo x i)
  set b : V (x • i) →ₗ[ℂ] V i := (τ x⁻¹).restrict hb
  have hba : b ∘ₗ a = LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show τ x⁻¹ (τ x v) = v
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hc : diagonalBlock V hind htop (x • i) (τ g) =
      a ∘ₗ diagonalBlock V hind htop i (τ (x⁻¹ * g * x)) ∘ₗ b := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show (proj V hind htop (x • i) (τ g v) : W) =
      τ x (proj V hind htop i (τ (x⁻¹ * g * x) (τ x⁻¹ v)))
    rw [← proj_smul_apply V hind htop τ hActionMapsTo]
    congr 2
    show τ g v = (τ x * τ (x⁻¹ * g * x) * τ x⁻¹) v
    rw [← map_mul, ← map_mul]
    congr 2
    group
  rw [hc, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hba,
    LinearMap.id_comp]

variable (i₀ : I)

include hActionMapsTo in
theorem stabilizer_preserves_summand (s : MulAction.stabilizer H i₀) : ∀ v ∈ V i₀, τ s v ∈ V i₀ := by
  intro v hWitness
  have := hActionMapsTo s i₀ v hWitness
  rwa [MulAction.mem_stabilizer_iff.mp s.2] at this

noncomputable def stabilizerRep : Representation ℂ (MulAction.stabilizer H i₀) (V i₀) where
  toFun s := (τ s).restrict (stabilizer_preserves_summand V τ hActionMapsTo i₀ s)
  map_one' := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp
  map_mul' s t := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp [Module.End.mul_apply]

theorem stabilizerRep_eq_diagonalBlock (s : MulAction.stabilizer H i₀) :
    stabilizerRep V τ hActionMapsTo i₀ s = diagonalBlock V hind htop i₀ (τ s) := by
  refine LinearMap.ext fun v => ?_
  exact (proj_of_mem V hind htop (stabilizer_preserves_summand V τ hActionMapsTo i₀ s v v.2)).symm

include hind htop in
theorem character_eq_induced_of_transitive (hTransitive : ∀ i, ∃ x : H, x • i₀ = i) (g : H) :
    τ.character g = inducedFunction2 (MulAction.stabilizer H i₀) (stabilizerRep V τ hActionMapsTo i₀).character g := by
  set S := MulAction.stabilizer H i₀
  set T : I → ℂ := fun i => LinearMap.trace ℂ (V i) (diagonalBlock V hind htop i (τ g))
  have hF : ∀ x : H, ∀ h : x⁻¹ * g * x ∈ S,
      (stabilizerRep V τ hActionMapsTo i₀).character ⟨_, h⟩ = T (x • i₀) := by
    intro x h
    show LinearMap.trace ℂ (V i₀) (stabilizerRep V τ hActionMapsTo i₀ ⟨x⁻¹ * g * x, h⟩) =
        LinearMap.trace ℂ (V (x • i₀)) (diagonalBlock V hind htop (x • i₀) (τ g))
    rw [stabilizerRep_eq_diagonalBlock V hind htop, trace_diagonalBlock_smul V hind htop τ hActionMapsTo]
  have hF0 : ∀ x : H, x⁻¹ * g * x ∉ S → T (x • i₀) = 0 := by
    intro x h
    have hg : g • (x • i₀) ≠ x • i₀ := by
      intro e
      apply h
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, e, inv_smul_smul]
    simp only [T, diagonalBlock_eq_zero_of_moved V hind htop τ hActionMapsTo hg, map_zero]
  have hcard : ∀ i : I, (Finset.univ.filter fun x : H => x • i₀ = i).card = Nat.card S := by
    intro i
    obtain ⟨y, rfl⟩ := hTransitive i
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x => ⟨y⁻¹ * x.1, by
          rw [MulAction.mem_stabilizer_iff, mul_smul, x.2, inv_smul_smul]⟩
        invFun := fun s => ⟨y * s.1, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.2]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun s => Subtype.ext (by simp) }
  have hsum : ∑ x : H, T (x • i₀) = (Nat.card S : ℂ) * ∑ i, T i := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : H => x • i₀), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => T i)
      (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, hcard, nsmul_eq_mul]
  have hS : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold inducedFunction2
  trans (Nat.card S : ℂ)⁻¹ * ∑ x : H, T (x • i₀)
  · rw [hsum, ← mul_assoc, inv_mul_cancel₀ hS, one_mul]
    exact trace_eq_sum_diagonalBlock V hind htop (τ g)
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    exacts [(hF x h).symm, hF0 x h]

include hind hActionMapsTo in
theorem transitive_of_irreducible (hirr : isIrreducibleRep τ) (hNonzero : ∀ i, V i ≠ ⊥) (i : I) :
    ∃ x : H, x • i₀ = i := by
  by_contra hx
  push_neg at hx
  set U := ⨆ x : H, V (x • i₀)
  have hinv : ∀ g : H, ∀ u ∈ U, τ g u ∈ U := by
    intro g u hu
    refine Submodule.iSup_induction _ (motive := fun u => τ g u ∈ U) hu ?_ ?_ ?_
    · intro x v hWitness
      have := hActionMapsTo g (x • i₀) v hWitness
      rw [smul_smul] at this
      exact Submodule.mem_iSup_of_mem (g * x) this
    · simp
    · intro a b ha hb
      rw [map_add]
      exact U.add_mem ha hb
  have h1 : V i₀ ≤ U := by simpa using le_iSup (fun x : H => V (x • i₀)) 1
  have hU : U = ⊤ := by
    rcases hirr.2 U hinv with h | h
    · exact absurd (eq_bot_iff.mpr (h ▸ h1)) (hNonzero i₀)
    · exact h
  have hle : U ≤ ⨆ j, ⨆ (_ : j ≠ i), V j :=
    iSup_le fun x => le_iSup₂_of_le (x • i₀) (hx x) le_rfl
  have hd := (hind i).mono_right hle
  rw [hU, disjoint_top] at hd
  exact hNonzero i hd

end Action

end ZetaTheory.PermutedSummands
