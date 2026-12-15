/- Reading edition
Proves vanishing and injectivity facts for embedded vectors and forms, defines diagonal
copy actions of the finitary linear group over disjoint embeddings, and shows such actions
exist and intertwine embedded forms.
-/

module

public import P.PrimeCoordinates.F.FinitaryGLOnFiniteSequences

@[expose] public section

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.LogCircle

variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem linearMap_ext_basis {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : CoordSpace p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem embedForm_eq_zero_of_vanish_on_range (φ : CoordDual p) {x : CoordSpace p} (hx : ∀ m, x (ι m) = 0) : embedForm ι φ x = 0 :=
  (congrArg φ
    (Finsupp.ext hx : Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) ι ι.injective x = 0)).trans
    (map_zero φ)

theorem embedForm_basis_zero_of_notMem_range (φ : CoordDual p) {n : ℕ} (h : n ∉ Set.range ι) : embedForm ι φ (e p n) = 0 :=
  embedForm_eq_zero_of_vanish_on_range φ fun m => by simp [e, show n ≠ ι m from fun k => h ⟨m, k.symm⟩]

theorem embedForm_embedVector_of_disjoint (h : Disjoint (Set.range ι) (Set.range ι')) (φ : CoordDual p) (v : CoordSpace p) :
    embedForm ι φ (embedVector ι' v) = 0 :=
  embedForm_eq_zero_of_vanish_on_range φ fun m => Finsupp.mapDomain_of_notMem_range _ _ (Set.disjoint_left.1 h ⟨m, rfl⟩)

theorem embedVector_ne_zero {v : CoordSpace p} (h : v ≠ 0) : embedVector ι v ≠ 0 := fun h0 =>
  h (Finsupp.mapDomain_injective ι.injective (h0.trans Finsupp.mapDomain_zero.symm))

theorem fix_embedVector_of_fix_basis {g : finitaryGL p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n))
    (v : CoordSpace p) : g.1 (embedVector ι v) = embedVector ι v :=
  LinearMap.congr_fun (linearMap_ext_basis (f := g.1.toLinearMap ∘ₗ embedVector ι) (g := embedVector ι) fun n => by
    simp [embedVector_e, h]) v

def IsDiagonalCopyAction (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : finitaryGL p →* finitaryGL p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (embedVector (t l) v) = embedVector (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev IsSeparatedSupport (t : L → ℕ ↪ ℕ) : Prop :=
  Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem exists_nat_cutoff_of_le_atTop {t : L → ℕ ↪ ℕ} (ht : IsSeparatedSupport t) (s : Finset L) :
    ∃ δ : finitaryGL p →* finitaryGL p, IsDiagonalCopyAction t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun n _ => rfl⟩⟩
  | insert a s has_transfer ih =>
    obtain ⟨δ, hδ⟩ := ih
    obtain ⟨ρ, hρ⟩ := exists_reindex_hom (p := p) (t a)
    have hDeltaFixesEmbed : ∀ g v, (δ g).1 (embedVector (t a) v) = embedVector (t a) v := fun g =>
      fix_embedVector_of_fix_basis fun k => (hδ g).2 _ fun l hl =>
        Set.disjoint_right.1 (ht (ne_of_mem_of_not_mem hl has_transfer)) ⟨k, rfl⟩
    have hRhoFixesEmbed : ∀ g, ∀ l ∈ s, ∀ v, (ρ g).1 (embedVector (t l) v) = embedVector (t l) v := fun g l hl =>
      fix_embedVector_of_fix_basis fun k => (hρ g).2 _ (Set.disjoint_left.1 (ht (ne_of_mem_of_not_mem hl has_transfer)) ⟨k, rfl⟩)
    have hcomm : ∀ g h, ρ h * δ g = δ g * ρ h := by
      intro g h
      refine Subtype.ext (LinearEquiv.toLinearMap_injective (linearMap_ext_basis fun n => ?_))
      change (ρ h).1 ((δ g).1 _) = (δ g).1 ((ρ h).1 _)
      by_cases hna : n ∈ Set.range (t a)
      · obtain ⟨m, rfl⟩ := hna
        rw [← embedVector_e, hDeltaFixesEmbed, (hρ h).1, hDeltaFixesEmbed]
      · by_cases hns : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := hns
          rw [(hρ h).2 _ hna, ← embedVector_e, (hδ g).1 l hl, hRhoFixesEmbed h l hl]
        · push Not at hns
          rw [(hδ g).2 _ hns, (hρ h).2 _ hna, (hδ g).2 _ hns]
    refine ⟨{ toFun := fun g => ρ g * δ g, map_one' := by simp, map_mul' := fun g h => ?_ },
      fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · simp only [map_mul, mul_assoc, ← mul_assoc (ρ h), hcomm g h]
    · change (ρ g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [hDeltaFixesEmbed, (hρ g).1]
      · rw [(hδ g).1 l hl, hRhoFixesEmbed g l hl]
    · change (ρ g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl),
        (hρ g).2 n (hn a (Finset.mem_insert_self a s))]

theorem IsDiagonalCopyAction.dualAction [Fintype L] {t : L → ℕ ↪ ℕ} (ht : IsSeparatedSupport t) {δ : finitaryGL p →* finitaryGL p}
    (h : IsDiagonalCopyAction t Finset.univ δ)
    (g : finitaryGL p) (l : L) (φ : CoordDual p) : dualAction (δ g) (embedForm (t l) φ) = embedForm (t l) (dualAction g φ) := by
  refine linearMap_ext_basis fun n => ?_
  show embedForm (t l) φ ((δ g)⁻¹.1 (e p n)) = embedForm (t l) (AuxiliaryTheory.PrimeCoordinates.dualAction g φ) (e p n)
  rw [← map_inv]
  by_cases hb : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := hb
    rw [← embedVector_e, (h g⁻¹).1 l' (Finset.mem_univ l')]
    by_cases hl : l = l'
    · subst hl; rw [embedForm_embedVector, embedForm_embedVector]; rfl
    · rw [embedForm_embedVector_of_disjoint (ht hl), embedForm_embedVector_of_disjoint (ht hl)]
  · push Not at hb
    rw [(h g⁻¹).2 n fun l' _ => hb l']; simp [embedForm_basis_zero_of_notMem_range _ (hb l)]

end AuxiliaryTheory.PrimeCoordinates.LogCircle
