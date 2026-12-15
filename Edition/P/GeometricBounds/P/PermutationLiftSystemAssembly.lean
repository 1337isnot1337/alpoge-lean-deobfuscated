/- Reading edition
Assembles a permutation lift system from automorphisms fixing the full word and preserving
weight, acting on elements outside its cyclic subgroup, with conjugation by the full word
as shift.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

open Equiv Filter

private def weightPreservingAuts (d : ℕ) : Subgroup (MulAut (InvolutionGroup d)) where
  carrier := {φ | φ (subsetWord Finset.univ) = subsetWord Finset.univ ∧ ∀ g, reducedWordWeight (φ g) = reducedWordWeight g}
  mul_mem' := by
    rintro φ ψ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨by simp [MulAut.mul_apply, h₁, h₃], fun g => by simp [MulAut.mul_apply, h₂, h₄]⟩
  one_mem' := ⟨rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro φ ⟨h₁, h₂⟩
    refine ⟨?_, fun g => ?_⟩
    · conv_lhs => rw [← h₁]
      exact MulAut.inv_apply_self _ φ _
    · rw [← h₂ (φ⁻¹ g), MulAut.apply_inv_self]

private def NonPowerElements2 (d : ℕ) : Type :=
  {g : InvolutionGroup d // g ∉ Subgroup.zpowers (subsetWord (d := d) Finset.univ)}

private lemma aut_preserves_non_power {d : ℕ} {φ : MulAut (InvolutionGroup d)} (hφ : φ ∈ weightPreservingAuts d)
    {g : InvolutionGroup d} (hg : g ∉ Subgroup.zpowers (subsetWord (d := d) Finset.univ)) :
    φ g ∉ Subgroup.zpowers (subsetWord (d := d) Finset.univ) := by
  rintro ⟨k, hk⟩
  apply hg
  refine ⟨k, ?_⟩
  have h₁ : φ⁻¹ (subsetWord Finset.univ) = subsetWord Finset.univ :=
    ((weightPreservingAuts d).inv_mem hφ).1
  simp only at hk ⊢
  rw [← MulAut.inv_apply_self _ φ g, ← hk, map_zpow, h₁]

@[instance_reducible] private def nonPowerAction (d : ℕ) : MulAction (weightPreservingAuts d) (NonPowerElements2 d) where
  smul φ t := ⟨φ.1 t.1, aut_preserves_non_power φ.2 t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] nonPowerAction

private lemma coe_smul3 {d : ℕ} (φ : weightPreservingAuts d) (t : NonPowerElements2 d) : (φ • t).1 = φ.1 t.1 :=
  rfl

private lemma conj_pow_not_mem_zpowers {d : ℕ} {g : InvolutionGroup d} (k : ℤ)
    (hg : g ∉ Subgroup.zpowers (subsetWord (d := d) Finset.univ)) :
    (subsetWord Finset.univ) ^ k * g * (subsetWord Finset.univ) ^ (-k) ∉
      Subgroup.zpowers (subsetWord (d := d) Finset.univ) := by
  intro h
  apply hg
  have hδ : ∀ m : ℤ, (subsetWord (d := d) Finset.univ) ^ m ∈ Subgroup.zpowers (subsetWord Finset.univ) :=
    fun m => Subgroup.zpow_mem_zpowers _ m
  have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hδ (-k)) h) (hδ k)
  simpa [mul_assoc, ← zpow_add] using this

private def conjFullWordPerm (d : ℕ) : Perm (NonPowerElements2 d) where
  toFun t := ⟨(subsetWord Finset.univ)⁻¹ * t.1 * subsetWord Finset.univ, by
    simpa using conj_pow_not_mem_zpowers (-1) t.2⟩
  invFun t := ⟨subsetWord Finset.univ * t.1 * (subsetWord Finset.univ)⁻¹, by
    simpa using conj_pow_not_mem_zpowers 1 t.2⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])

private def singletonSubsetWord (d : ℕ) (wordProps : SubsetWordProperties) : NonPowerElements2 (d + 2) :=
  ⟨subsetWord {0}, (wordProps (d + 2) {0}).1 (Finset.singleton_nonempty 0) (by
    intro h
    have : (1 : Fin (d + 2)) ∈ ({0} : Finset (Fin (d + 2))) := h ▸ Finset.mem_univ _
    simp at this)⟩

private noncomputable def toNonPower (d : ℕ) (wordProps : SubsetWordProperties) (g : InvolutionGroup (d + 2)) : NonPowerElements2 (d + 2) :=
  if h : g ∈ Subgroup.zpowers (subsetWord (d := d + 2) Finset.univ) then singletonSubsetWord d wordProps else ⟨g, h⟩

private lemma to_non_power_of_not_mem {d : ℕ} {wordProps : SubsetWordProperties} {g : InvolutionGroup (d + 2)}
    (hg : g ∉ Subgroup.zpowers (subsetWord (d := d + 2) Finset.univ)) : (toNonPower d wordProps g).1 = g := by
  simp [toNonPower, hg]

private lemma map_perm_ne_univ {d : ℕ} {P : Finset (Fin d)} (hP : P ≠ Finset.univ) (π : Perm (Fin d)) :
    P.map π.toEmbedding ≠ Finset.univ := by
  intro h
  apply hP
  rw [← Finset.card_eq_iff_eq_univ] at h ⊢
  simpa using h

private lemma compl_map_perm {d : ℕ} (P : Finset (Fin d)) (π : Perm (Fin d)) :
    (P.map π.toEmbedding)ᶜ = Pᶜ.map π.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

theorem permutation_lift_system_assembly : PermutationLiftSystemAssembly := by
  intro hW hC wordProps hL hR d
  obtain ⟨c, hc, hcz, hcSpec⟩ := hW (InvolutionGroup (d + 2)) reducedWordWeight (subsetWord Finset.univ) (hC d)
  obtain ⟨lift, hmul, hLift, hLiftBound⟩ := hL (d + 2)
  obtain ⟨N, hN, hsep⟩ := hR (d + 2)
  have hfix : ∀ π : Perm (Fin (d + 2)), lift π ∈ weightPreservingAuts (d + 2) := fun π =>
    ⟨by simpa [Finset.map_univ_equiv] using hLiftBound π Finset.univ (by simp), hLift π⟩
  have hnp : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      subsetWord P ∉ Subgroup.zpowers (subsetWord (d := d + 2) Finset.univ) := fun P h₁ h₂ =>
    (wordProps (d + 2) P).1 h₁ h₂
  have hPartialProper : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      (subsetWord Pᶜ)⁻¹ * subsetWord Finset.univ ∉ Subgroup.zpowers (subsetWord (d := d + 2) Finset.univ) := by
    intro P h₁ h₂ h
    refine hnp Pᶜ ((Finset.compl_ne_univ_iff_nonempty Pᶜ).1 (by rwa [compl_compl])) (Finset.compl_ne_univ_iff_nonempty _ |>.2 h₁) ?_
    have := Subgroup.mul_mem _ (Subgroup.mem_zpowers (subsetWord (d := d + 2) Finset.univ))
      (Subgroup.inv_mem _ h)
    simpa using this
  refine ⟨{
    G := weightPreservingAuts (d + 2)
    N := fun j => (N j).comap (weightPreservingAuts (d + 2)).subtype
    residual := ⟨fun j => ⟨(hN j).1.comap _, by have := (hN j).2; infer_instance⟩,
      fun g hg => (hsep g.1 fun h => hg (Subtype.ext h)).mono fun j hj h => hj h⟩
    T := NonPowerElements2 (d + 2)
    c := c
    orderLaws := hc
    compose2 := fun g s t => hcSpec g.1 g.2.1 g.2.2 s t _ _ rfl rfl
    z := conjFullWordPerm (d + 2)
    equivariant2 := fun g t => Subtype.ext (by
      change _ * _ * _ = g.1 (_ * _ * _)
      simp [map_mul, map_inv, g.2.1, coe_smul3])
    shiftLaw := fun s t => hcz s t _ rfl
    lift := fun π => ⟨lift π, hfix π⟩
    lift_mul := fun π π' h => Subtype.ext (hmul π π' h)
    low := fun P => toNonPower d wordProps (subsetWord P)
    high := fun P => toNonPower d wordProps ((subsetWord Pᶜ)⁻¹ * subsetWord Finset.univ)
    lift_low := fun P h₁ h₂ => ⟨fun π hπ => Subtype.ext ?_, fun π hπ => Subtype.ext ?_,
      fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩ }⟩
  · have hm := hnp _ (h₁.map) (map_perm_ne_univ h₂ π)
    change lift π (toNonPower d wordProps (subsetWord P)).1 = _
    rw [to_non_power_of_not_mem (hnp P h₁ h₂), to_non_power_of_not_mem hm, hLiftBound π P hπ]
  · have hm := hPartialProper _ (h₁.map) (map_perm_ne_univ h₂ π)
    change lift π (toNonPower d wordProps _).1 = _
    rw [to_non_power_of_not_mem (hPartialProper P h₁ h₂), to_non_power_of_not_mem hm, map_mul, map_inv, (hfix π).1,
      compl_map_perm, hLiftBound π Pᶜ (fun p hp q hq hlt => by
        simp only [Finset.mem_compl, not_not] at hp hq
        exact hπ q hq p hp hlt)]
  · have hs := (wordProps (d + 2) Pᶜ).2 (fun p hp q hq => by
      simp only [Finset.mem_compl, not_not] at hp hq
      exact h q hq p hp)
    rw [to_non_power_of_not_mem (hPartialProper P h₁ h₂), to_non_power_of_not_mem (hnp P h₁ h₂), hs, compl_compl]
    group
  · have hs := (wordProps (d + 2) P).2 h
    change _ = (subsetWord Finset.univ)⁻¹ * (toNonPower d wordProps (subsetWord P)).1 * subsetWord Finset.univ
    rw [to_non_power_of_not_mem (hPartialProper P h₁ h₂), to_non_power_of_not_mem (hnp P h₁ h₂), hs]
    group

end ArithmeticCore.MilnorWood2.Order
