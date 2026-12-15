/- Reading edition
Shows that a subgroup of GL2(𝔽ₚ) with order prime to p either normalizes a traceless
invertible matrix up to sign, or has index 12, 24 or 60 over the center with every element
having a small central power.
-/

module

public import P.Consequences.P.ProjectiveLineFixedPointsOverFp2
public import P.Consequences.Q.QuadraticProjectiveActionKernel
public import P.Consequences.F.FiniteActionsWithTwoFixedPoints
public import P.Consequences.P.ProjectivePairTraceFreeCommutation

@[expose] public section

namespace ArithmeticResults

open scoped LinearAlgebra.Projectivization

theorem coprime_gl2_subgroup_cartan_or_exceptional (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ¬ p ∣ Nat.card G) :
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  classical
  have hcard : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G =
      Nat.card (G.map (quadraticProjectiveAction p)) := by
    rw [← quadratic_projective_ker_eq_center, Subgroup.relIndex_ker]
  have hCenterIff (g : GL (Fin 2) (ZMod p)) :
      quadraticProjectiveAction p g = 1 ↔ g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    rw [← quadratic_projective_ker_eq_center, MonoidHom.mem_ker]
  have hNotDvdOrder (g) (hg : g ∈ G) : ¬ p ∣ orderOf g := fun hd ↦
    hG (hd.trans (Subgroup.orderOf_dvd_natCard G hg))
  have h2 : ∀ h : G.map (quadraticProjectiveAction p), h ≠ 1 →
      {x : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2) | h • x = x}.ncard = 2 := by
    rintro ⟨h, hmem⟩ hNonzero
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    exact card_fixed_points_noncentral_eq_two (fun hc ↦ hNonzero (Subtype.ext ((hCenterIff g).2 hc))) (hNotDvdOrder g hg)
  rcases trichotomy_of_two_fixed_points h2 with
    h1 | ⟨x, y, hxy, hfix, ⟨h, hmem⟩, hNonzero, hx, hy⟩ | ⟨hmem, h5⟩
  · refine Or.inl ⟨!![1, 0; 0, -1], by simp [Matrix.trace_fin_two], by simp [Matrix.det_fin_two],
      fun g hg ↦ Or.inl ?_⟩
    have : Subsingleton (G.map (quadraticProjectiveAction p)) := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
      ((hCenterIff g).mp (congrArg Subtype.val
        (Subsingleton.elim (⟨_, Subgroup.mem_map_of_mem _ hg⟩ : G.map (quadraticProjectiveAction p)) 1)))
    rw [← hc]
    exact Matrix.scalar_commute c (fun _ ↦ Commute.all _ _) _
  · obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    refine Or.inl ⟨2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1, ?_,
      det_twice_sub_trace_ne_zero (fun hc ↦ hNonzero (Subtype.ext ((hCenterIff g).2 hc)))
        (hNotDvdOrder g hg),
      fun g' hg' ↦ trace_free_commute_or_neg_of_pair hxy hx hy
        (hfix ⟨_, Subgroup.mem_map_of_mem _ hg'⟩)⟩
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp only [nsmul_eq_mul, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
    ring
  · refine Or.inr ⟨hcard ▸ hmem, fun g hg ↦ ?_⟩
    obtain ⟨e, he, heSpec⟩ := h5 ⟨_, Subgroup.mem_map_of_mem _ hg⟩
    exact ⟨e, he, (hCenterIff _).mp (by rw [map_pow]; exact congrArg Subtype.val heSpec)⟩

end ArithmeticResults
