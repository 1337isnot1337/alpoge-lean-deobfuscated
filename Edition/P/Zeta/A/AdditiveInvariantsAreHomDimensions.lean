/- Reading edition
Shows that dimension of invariant homomorphisms into a fixed representation is additive,
and that every additive invariant arises this way from some finite-dimensional
representation.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import P.Zeta.F.FiniteIrreducibleRepresentatives
public import P.Zeta.H.HomInvariantsOfDirectSums
public import P.Zeta.H.HomIntoProductRepresentation
public import P.Zeta.S.SchurDimensionOfHomInvariants
public import P.Zeta.A.AdditiveInvariantsDeterminedByIrreducibles

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem isAdditive_finrank_hom {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G W) :
    isAdditiveRepInvariant (G := G) (fun (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) => Module.finrank ℂ (ρ.linHom τ).invariants) := by
  refine ⟨?_, ?_⟩
  · intro V V' _ _ _ _ _ _ ρ ρ' h
    obtain ⟨e⟩ := h
    exact finrank_hom_invariants_of_equiv ρ ρ' τ e
  · intro V V' _ _ _ _ _ _ ρ σ
    exact finrank_hom_prod_invariants ρ σ τ

open Classical in
theorem exists_representing_rep {N : RepInvariant G} (hN : isAdditiveRepInvariant N) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ G W),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants := by
  obtain ⟨k, E, _, _, _, σ, hirr, hcov⟩ := exists_finite_irreducible_list (G := G)
  obtain ⟨a, hADef⟩ : ∃ a : Fin k → ℕ, ∀ j, a j =
      if ∃ i < j, Nonempty ((σ i).Equiv (σ j)) then 0 else N (E j) (σ j) := ⟨_, fun _ => rfl⟩
  refine ⟨∀ j, Fin (a j) → E j, inferInstance, inferInstance, inferInstance,
    piRepresentation fun j => piRepresentation fun _ : Fin (a j) => σ j, ?_⟩
  intro V _ _ _ ρ
  refine additiveInvariant_eq_of_irreducible_eq hN (isAdditive_finrank_hom _) ?_ ρ
  intro U _ _ _ π hπ
  show N U π = Module.finrank ℂ (π.linHom (piRepresentation fun j => piRepresentation fun _ : Fin (a j) => σ j)).invariants
  simp only [finrank_hom_pi_invariants, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨j₁, hj₁⟩ := hcov U π hπ
  set S : Finset (Fin k) := Finset.univ.filter fun j => Nonempty (π.Equiv (σ j)) with hS
  have hSNonempty : S.Nonempty := ⟨j₁, by simp [S, hj₁]⟩
  obtain ⟨j₀, hMinIndexMem, hMinIndexLe⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
    ⟨S.min' hSNonempty, S.min'_mem hSNonempty, fun j hj => S.min'_le j hj⟩
  have hEquivAtMin : Nonempty (π.Equiv (σ j₀)) := by simpa [S] using hMinIndexMem
  have hMinLeOfEquiv : ∀ j, Nonempty (π.Equiv (σ j)) → j₀ ≤ j := fun j hj => hMinIndexLe j (by simp [S, hj])
  obtain ⟨f₀⟩ := hEquivAtMin
  have ha₀ : a j₀ = N (E j₀) (σ j₀) := by
    rw [hADef, if_neg]
    rintro ⟨i, hi, ⟨e⟩⟩
    exact absurd (hMinLeOfEquiv i ⟨f₀.trans e.symm⟩) (not_le.mpr hi)
  have ha : ∀ j, j ≠ j₀ → Nonempty (π.Equiv (σ j)) → a j = 0 := by
    intro j hIndexLt hn
    obtain ⟨f⟩ := hn
    have hlt : j₀ < j := lt_of_le_of_ne (hMinLeOfEquiv j ⟨f⟩) (Ne.symm hIndexLt)
    rw [hADef, if_pos ⟨j₀, hlt, ⟨f₀.symm.trans f⟩⟩]
  have key : ∀ j, a j * Module.finrank ℂ (π.linHom (σ j)).invariants =
      if j = j₀ then N (E j₀) (σ j₀) else 0 := by
    intro j
    rw [finrank_hom_invariants_irreducible π (σ j) hπ (hirr j)]
    by_cases hJEqBase : j = j₀
    · subst hJEqBase
      rw [if_pos ⟨f₀⟩, if_pos rfl, ha₀, mul_one]
    · rw [if_neg hJEqBase]
      by_cases hn : Nonempty (π.Equiv (σ j))
      · rw [ha j hJEqBase hn, zero_mul]
      · rw [if_neg hn, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hN.1 U (E j₀) π (σ j₀) ⟨f₀⟩

end

end ZetaTheory.ArtinHolomorphy3
