/- Reading edition
Records monotonicity of uniformizer data, shows field places give normalized valuations
satisfying the identity Gauss condition, and constructs discretely valued extension data.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {s : FinitePlace5} {v : Valuation F ℝ≥0} {K K' : Subfield F} {π : AlgebraicNumbers3}

public theorem RepresentsWithOpposite.mono (h : RepresentsWithOpposite s v K π) (le : K' ≤ K) (hπ : algebraMap AlgebraicNumbers3 F π ∈ K') : RepresentsWithOpposite s v K' π :=
  ⟨hπ, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (le hx)⟩

public theorem valuation_extension_of_frame_condition (h : IsLocallyDiscreteExtension s v) : isValueCompatible s v := ⟨h.const, fun x => by
  obtain rfl | x₀ := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨K, π, h₁, -, -, -, h₂⟩ := h.level {x}
  obtain ⟨n, e⟩ := h₂ x (h₁ (by simp)) x₀
  exact ⟨π ^ n, by rw [map_zpow₀, e]⟩⟩

public theorem gaussProduct_id_ofId (h : isValueCompatible s v) : PreservesOrthonormality s v (AlgHom.id AlgebraicNumbers3 F) (Algebra.ofId AlgebraicNumbers3 F) := fun n x hx e => by
  simpa [Algebra.smul_def, mul_comm, h.1] using hx e

public theorem discrete_valuation_extension_holds : DiscreteValuationExtensionStep := by
  classical
  intro K₀ hC hU F _ _ s v v' S C hv2 hv'
  obtain ⟨L₀, full, un⟩ := hU s
  obtain ⟨K₁, π₁, s₁, l₁⟩ := hv2.level S
  obtain ⟨K₂, π₂, s₂, l₂⟩ := hv'.level S
  obtain ⟨L₁, π, s₃, l₃⟩ := (K₀.dual_core_input s).1.level (insert π₁ (insert π₂ C))
  have lv := un AlgebraicNumbers3 s.v L₁ π (fun _ => rfl) l₃
  generalize hL : Subfield.closure ((L₁ : Set AlgebraicNumbers3) ∪ algebraMap AlgebraicNumbers3 AlgebraicNumbers3 '' L₀) = L at lv
  have hLZeroLe : L₀ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inr ⟨c, hc, rfl⟩)
  have le₁ : L₁ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inl hc)
  have key : ∀ {u : Valuation F ℝ≥0} {K : Subfield F} {ρ}, IsLocallyDiscreteExtension s u → (S : Set F) ⊆ K → RepresentsWithOpposite s u K ρ → ρ ∈ L →
      RepresentsWithOpposite s u (Subfield.closure (S ∪ algebraMap AlgebraicNumbers3 F '' L)) π := fun {u K ρ} hu sub l hρ => by
    have l' := un F u K ρ hu.const l
    have w := valuation_extension_of_frame_condition hu
    have e : segmentPoint u (Algebra.ofId AlgebraicNumbers3 F) = s.v := Valuation.ext hu.const
    refine (hC F AlgebraicNumbers3 F (AlgHom.id _ _) (Algebra.ofId _ _) s u w (L ⊓ Subfield.comap (algebraMap AlgebraicNumbers3 F)
      (Subfield.closure (K ∪ algebraMap AlgebraicNumbers3 F '' L₀))) _ L ρ π
      (gaussProduct_id_ofId w) (fun c hc => (full c hc).imp fun d hd => ⟨⟨hLZeroLe hd.1, Subfield.subset_closure (.inr ⟨d, hd.1, rfl⟩)⟩,
        hd.2⟩) ⟨hρ, l'.1⟩ (fun _ h => h.2) (fun _ h => h.1) l' (e ▸ lv)).1.mono (Subfield.closure_mono
        (Set.union_subset_union (fun x hx => ⟨x, Subfield.subset_closure (.inl (sub hx)), rfl⟩) subset_rfl))
      (Subfield.subset_closure (.inr ⟨π, lv.1, rfl⟩))
  exact ⟨L, π, fun c hc => (full c hc).imp fun d hd => ⟨hLZeroLe hd.1, hd.2⟩, lv.1, fun c hc => le₁ (s₃ (by simp [show c ∈ C from hc])),
    key hv2 s₁ l₁ (le₁ (s₃ (by simp))), key hv' s₂ l₂ (le₁ (s₃ (by simp)))⟩

end ArithmeticCore.AbelianHeights2.Semistable2
