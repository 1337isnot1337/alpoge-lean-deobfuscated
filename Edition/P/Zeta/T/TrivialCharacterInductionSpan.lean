/- Reading edition
Shows that integer-valued permutation characters induced from trivial characters of
quasi-elementary subgroups span an additive subgroup closed under products and containing
1, giving an integer combination equal to 1. The names `subgroup2` and
`of_surjective2` are shared.
-/

module

public import P.Zeta.P.PermutationCharacterIdentities
public import P.Zeta.I.IntegerFunctionSubringPrimeDivisor
public import P.Zeta.I.InducedTrivialCharacterNatural
public import P.Zeta.Q.QuasiElementaryIndexCover
public import P.Zeta.Q.QuasiElementaryClosure

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module

namespace TrivialCharacterSpan

variable {G : Type*} [Group G] [Fintype G]

noncomputable def inducedTrivialInt (H : Subgroup G) (g : G) : ℤ :=
  ((inducedTrivial_natural H g).choose : ℤ)

theorem inducedTrivialInt_cast (H : Subgroup G) (g : G) : ((inducedTrivialInt H g : ℤ) : ℂ) = inducedCharacter H 1 g := by
  rw [inducedTrivialInt, Int.cast_natCast]
  exact (inducedTrivial_natural H g).choose_spec.symm

def subgroupCharacters (G : Type*) [Group G] [Fintype G] : Set (G → ℤ) :=
  {f | ∃ H : Subgroup G, isQuasiElementary H ∧ f = inducedTrivialInt H}

theorem special_of_le {H L : Subgroup G} (hH : isQuasiElementary H) (hL : L ≤ H) :
    isQuasiElementary L :=
  isQuasiElementary.of_surjective2 (hH.subgroup2 (L.subgroupOf H))
    (Subgroup.subgroupOfEquivOfLe hL).toMonoidHom (Subgroup.subgroupOfEquivOfLe hL).surjective

theorem sum_mem_closure {ι : Type} [Fintype ι] (L : ι → Subgroup G)
    (hL : ∀ i, isQuasiElementary (L i)) : (∑ i, inducedTrivialInt (L i)) ∈ AddSubgroup.closure (subgroupCharacters G) :=
  sum_mem fun i _ => AddSubgroup.subset_closure ⟨L i, hL i, rfl⟩

theorem mul_mem_closure_of_mem {a b : G → ℤ} (ha : a ∈ subgroupCharacters G) (hb : b ∈ subgroupCharacters G) :
    a * b ∈ AddSubgroup.closure (subgroupCharacters G) := by
  obtain ⟨H, hH, rfl⟩ := ha
  obtain ⟨K, -, rfl⟩ := hb
  obtain ⟨ι, _, L, hLSpec, hLDecomposition⟩ := inducedTrivial_mul_decompose H K
  have key : inducedTrivialInt H * inducedTrivialInt K = ∑ i, inducedTrivialInt (L i) := by
    funext g
    apply Int.cast_injective (α := ℂ)
    simp only [Pi.mul_apply, Finset.sum_apply, Int.cast_mul, Int.cast_sum, inducedTrivialInt_cast]
    exact hLDecomposition g
  rw [key]
  exact sum_mem_closure L fun i => special_of_le hH (hLSpec i)

theorem mul_mem_closure {a b : G → ℤ} (ha : a ∈ AddSubgroup.closure (subgroupCharacters G))
    (hb : b ∈ AddSubgroup.closure (subgroupCharacters G)) : a * b ∈ AddSubgroup.closure (subgroupCharacters G) := by
  have hgen : ∀ x ∈ subgroupCharacters G, ∀ y ∈ AddSubgroup.closure (subgroupCharacters G),
      x * y ∈ AddSubgroup.closure (subgroupCharacters G) := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact mul_mem_closure_of_mem hx hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact hgen x hx b hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem one_mem_closure : (1 : G → ℤ) ∈ AddSubgroup.closure (subgroupCharacters G) := by
  by_contra h1
  obtain ⟨x, p, hp, hdvd⟩ :=
    exists_prime_dvd_eval_of_one_not_mem (AddSubgroup.closure (subgroupCharacters G)) (fun a ha b hb => mul_mem_closure ha hb) h1
  obtain ⟨H, m, hH, hm, hHEvalSpec⟩ := exists_quasiElementary_index_not_dvd x p hp
  have hmem : inducedTrivialInt H ∈ AddSubgroup.closure (subgroupCharacters G) :=
    AddSubgroup.subset_closure ⟨H, hH, rfl⟩
  have hHEvalEqM : inducedTrivialInt H x = m := by
    apply Int.cast_injective (α := ℂ)
    rw [inducedTrivialInt_cast, hm]
    exact (Int.cast_natCast m).symm
  have hpx := hdvd _ hmem
  rw [hHEvalEqM] at hpx
  exact hHEvalSpec (Int.natCast_dvd_natCast.mp hpx)

theorem exists_induced_character_sum_of_mem_closure {f : G → ℤ} (hf : f ∈ AddSubgroup.closure (subgroupCharacters G)) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, isQuasiElementary (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * inducedCharacter (H i) 1 g = f g := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨H, hH, rfl⟩ := hf
    exact ⟨Unit, inferInstance, fun _ => H, fun _ => 1, fun _ => hH,
      fun g => by simp [inducedTrivialInt_cast]⟩
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun g => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨ι₁, _, H₁, a₁, hq₁, hs₁⟩ := h₁
    obtain ⟨ι₂, _, H₂, a₂, hq₂, hs₂⟩ := h₂
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim H₁ H₂, Sum.elim a₁ a₂, fun i => ?_, fun g => ?_⟩
    · rcases i with i | i
      exacts [hq₁ i, hq₂ i]
    · rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (hs₁ g) (hs₂ g)).trans ?_
      rw [Pi.add_apply, Int.cast_add]
  | neg f _ h =>
    obtain ⟨ι, _, H, a, hq, hs⟩ := h
    refine ⟨ι, inferInstance, H, fun i => -a i, hq, fun g => ?_⟩
    rw [Pi.neg_apply, Int.cast_neg, ← hs g, ← Finset.sum_neg_distrib]
    simp

end TrivialCharacterSpan

theorem exists_inducedTrivial_combination_eq_one (G : Type*) [Group G] [Fintype G] :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, isQuasiElementary (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * inducedCharacter (H i) 1 g = 1 := by
  obtain ⟨ι, hι, H, a, hq, hs⟩ :=
    TrivialCharacterSpan.exists_induced_character_sum_of_mem_closure (TrivialCharacterSpan.one_mem_closure (G := G))
  exact ⟨ι, hι, H, a, hq, fun g => by rw [hs g]; simp⟩

end ZetaTheory
