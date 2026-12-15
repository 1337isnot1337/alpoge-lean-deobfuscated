/- Reading edition
Shows that embedding residues modulo q into larger moduli Q by offsets is injective and
bijective on pairs. It then proves prefix, tail and paired families correspond exactly
under this offset action.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.OffsetEmbeddingComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

private theorem le_congr_families {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ compositeMap : StructuralData w Γ} {y y' : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = compositeMap.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act compositeMap y' δ := by
  refine ⟨h.1, fun A X hAX => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X hAX

private theorem offset_injective {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => liftAdd a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [liftAdd] at h'
  exact add_right_cancel h'

omit [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
private theorem pair_offset_bijective (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) =>
      (liftAdd p.1 d.1, liftAdd p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (offset_injective d.1 h.1) (offset_injective d.2 h.2)

private theorem prefix_reweight_offset_le (i : ℕ) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (liftAdd p.1 d.1, liftAdd p.2 d.2))
      (reweight 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => prefixRestrict i a.2) (topPath : StructuralData w _))
      (reweight 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => prefixRestrict i d.2) (topPath : StructuralData w _)) 0 :=
  le_reweight_zero pair_offset_bijective 1 _ _ (fun e x => liftAdd x e) (fun e => offset_injective e)
    (fun _ _ => rfl)

private theorem tail_reweight_offset_le (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (liftAdd p.1 d.1, liftAdd p.2 d.2))
      (reweight ρ₀ (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => a.2) (topPath : StructuralData w _))
      (reweight ρ₀ (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => d.2) (topPath : StructuralData w _)) 0 :=
  le_reweight_zero pair_offset_bijective ρ₀ _ _ (fun e x => liftAdd x e) (fun e => offset_injective e)
    (fun _ _ => rfl)

private theorem exists_prefix_fold_offset_le (L : List ℕ) :
    ∃ (ξ : StructuralData w ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))))
      (y : StructuralData w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))),
      (∀ A, ξ.Y A = (L.map fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (A o).2).foldr (· ⊞₂ ·) 0) ∧
      (∀ X, y.Y X = (L.map fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2).foldr (· ⊞₂ ·) 0) ∧
      Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (liftAdd p.1 d.1, liftAdd p.2 d.2)) ξ y 0 := by
  induction L with
  | nil =>
    refine ⟨topPath, topPath, fun _ => rfl, fun _ => rfl, pair_offset_bijective, fun A X _ => ?_⟩
    show dist ((0 : w.A.M.F) ⊞₂ 0) (0 ⊞₂ 0) ≤ 0
    rw [dist_self]
  | cons i L ih =>
    obtain ⟨ξ, y, hξ, hy, hle⟩ := ih
    refine ⟨add (reweight 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => prefixRestrict i a.2) topPath) ξ,
      add (reweight 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => prefixRestrict i d.2) topPath) y,
      fun A => ?_, fun X => ?_, ?_⟩
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ ξ.Y A = _
      rw [hξ, zero_box, one_smul]
      rfl
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ y.Y X = _
      rw [hy, zero_box, one_smul]
      rfl
    · have h := add_le_two_pow (prefix_reweight_offset_le (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') i) hle
      rwa [add_zero] at h

theorem paired_family_offset_le (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (liftAdd p.1 d.1, liftAdd p.2 d.2))
      (pairedFamily (q' := Q') v ρ₀ (topPath : StructuralData w (∀ α, ZMod (Q α))))
      (pairedFamily (q' := q') v ρ₀ (topPath : StructuralData w (∀ α, ZMod (q α)))) 0 := by
  obtain ⟨ξ, y, hξ, hy, hle⟩ := exists_prefix_fold_offset_le (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q')
    (Finset.range r).toList
  have h := add_le_two_pow hle (tail_reweight_offset_le (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') ρ₀)
  rw [add_zero] at h
  refine le_congr_families h (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hξ, zero_box, zero_box]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hy, zero_box, zero_box]
    rfl

end ZetaTheory.GradedFlag.OffsetEmbeddingComparison
