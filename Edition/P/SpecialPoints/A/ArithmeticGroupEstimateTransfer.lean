/- Reading edition
Uses an auxiliary environment hypothesis to transfer estimates for arithmetic subgroups
and derives the corresponding general statement from finite representative data.
-/

import P.SpecialPoints.I.IntersectionCountingAndHeightBounds
import P.PureShimura.W.WeaklySpecialOrbitHullStructure
import P.SpecialPoints.T.TensorSeparationAndSpecialDefect

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.G
open PureShimura2 PureShimura2.HasLocalProductExpansion PureShimura2.BoundedEquationFamily Set
open Siegel4.FiniteIndexZilberPink (subset_of_closed3)

theorem transfer_arithmetic_group_estimate (v : Environment) {D : Datum2} {Γ} (ar : IsArithmeticSubgroup D.L D.y₀ Γ) {C : ℕ → ℕ} (h : HasComponentBounds D.L D.y₀ Γ C) : intersectionBounds D.L D.y₀ Γ C :=
    fun δ V u => by
  classical
  have a := grading_rep v ar
  obtain ⟨c1, c2, hConstants⟩ := (h V (u.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ => And.right, t.2⟩)).2 δ u
  have k : ∀ 𝒲 ⊆ {W | Optimal2 D.L D.y₀ Γ V W}, boundedFamily D.L D.y₀ Γ (C δ) 𝒲 := fun 𝒲 l =>
    ⟨c1.subset l, (ncard_le_ncard l c1).trans c2, fun W w => hConstants W (l w)⟩
  unfold Optimal2 sectionMassDefect at k
  unfold dim chains2 Subvariety2 at k ⊢
  rw [a.e] at k ⊢
  change ∀ 𝒲 ⊆ {W | Siegel2.F.Optimal2 D.X (adjugateTracePairing D Γ) (IsSpecialSet D.L D.y₀ Γ) V W}, _ at k
  refine ⟨k _ fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩, fun S (w : Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Γ) V) s => ?_⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := defect_le_dim_sub2 (X := D.X) (𝓕 := adjugateTracePairing D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨eq_of_subset_dim_le v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [massDefect_eq_dim_sub v.n1 a.n t]
    omega
  have f := k {W | Siegel2.F.Optimal2 D.X (adjugateTracePairing D Γ) (IsSpecialSet D.L D.y₀ Γ) V W ∧ W ⊂ V} fun _ => And.left
  have o : ∀ T, IsSpecialSet D.L D.y₀ Γ T → Siegel2.F.dim D.X (adjugateTracePairing D Γ) V + Siegel2.F.dim D.X (adjugateTracePairing D Γ) T < Siegel2.F.dim D.X (adjugateTracePairing D Γ) S →
      V ∩ T ⊆ ⋃₀ {W | Siegel2.F.Optimal2 D.X (adjugateTracePairing D Γ) (IsSpecialSet D.L D.y₀ Γ) V W ∧ W ⊂ V} := fun T t d J j => by
    obtain ⟨W, x1, hWCondition, hWProperty⟩ := U.TensorSeparationAndDefect.exists_optimal_superset_le_defect v.n1 a.n (IsSpecialSet D.L D.y₀ Γ) (a.point2 (subset_of_closed3 w.1 j.1)).1
      (a.orbit_hull_subset_closed w.1 (singleton_subset_iff.2 j.1))
    refine ⟨W, ⟨hWCondition, hWCondition.2.1, fun z => ?_⟩, x1 (subset_arithmetic_saturation _ _ rfl)⟩
    have := defect_le_dim_sub2 (X := D.X) (𝓕 := adjugateTracePairing D Γ) t (a.orbit_hull_subset_closed ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [hWCondition.2.1.antisymm z, massDefect_eq_dim_sub v.n1 a.n s] at hWProperty
    omega
  refine ⟨⟨_, f, fun _ => And.right, o⟩, fun (d : Siegel2.F.dim D.X (adjugateTracePairing D Γ) V = 1) => ⟨f.1.toFinset.image fun Y => Classical.epsilon (· ∈ Y),
    Finset.card_image_le.trans ((ncard_eq_toFinset_card _ f.1).ge.trans f.2.1),
    fun T t (l : Siegel2.F.dim D.X (adjugateTracePairing D Γ) T + 2 ≤ Siegel2.F.dim D.X (adjugateTracePairing D Γ) S) J j => ?_⟩⟩
  obtain ⟨Y, y, m⟩ := o T t (by omega) j
  have := ((v.n1 _ _ _ a.n).2.2.2.2 Y y.1.1).2 V w y.2
  obtain ⟨γ, g, _, rfl, z⟩ := (eq_of_subset_dim_le v.n1 a.n (a.point2 (subset_of_closed3 w.1 j.1)).1 y.1.1
    (a.orbit_hull_subset_closed y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
  exact ⟨γ, g, Finset.mem_image.2 ⟨Y, f.1.mem_toFinset.2 y, z⟩⟩
theorem closing_condition (v : Environment) (h : AckermannComponentBoundsForm) : CountingAndHeightBounds := fun n L J Γ s m a i =>
  transfer_arithmetic_group_estimate (D := ⟨n, L, J, m⟩) v ⟨i.1, i.2.elim fun T t => ⟨T, T.finite_toSet, t.2⟩⟩ (h n L J Γ s m a i)

end PureShimuraBounds2.G
