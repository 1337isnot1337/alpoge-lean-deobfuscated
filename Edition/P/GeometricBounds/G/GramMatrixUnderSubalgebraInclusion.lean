/- Reading edition
Proves that the Gram matrix of a family computed in a larger subalgebra agrees with the
one computed in the smaller subalgebra for all but finitely many values T.
-/

import P.GeometricBounds.P.PolynomialFiberGramDeterminants

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : WeightedPlaneAndMonicCoefficients k d}

theorem gram_inclusion_eventually_eq (hF : PlaneEquationFacts) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B) (hA : HasGapCount A γ)
    (hB : HasGapCount B γ') (hk : 0 < k) (hφ : IsMonicPole k φ.1) (hf : IsMonicPole (k + 1) f.1) (h : Fin k → A) :
    ∀ᶠ T in cofinite, traceGramDet (Subalgebra.inclusion i φ) (fun a => Subalgebra.inclusion i (h a)) T = traceGramDet φ h T := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := hF A γ k φ f hA hk hφ hf
  obtain ⟨-, -, -, hu'⟩ := hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf
  have hc' : residualTerm c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 :=
    Subtype.ext ((coe_curveRelation c _ _).trans ((coe_curveRelation c φ f).symm.trans (congrArg Subtype.val hc)))
  obtain ⟨hsep, hT⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hs => ?_
  have h₁ := (hT T).2.2 hs
  have h₂ := ((hu' 0 (c, Fin.elim0) hc').2 T).2.2 hs
  have hr : BijOn (fun w : B →ₐ[ℂ] ℂ => w.comp (Subalgebra.inclusion i)) (periodPoints2 (Subalgebra.inclusion i φ) T)
      (periodPoints2 φ T) := by
    refine ⟨fun _ hw => hw, fun w hw w' hw' e => h₂.injOn hw hw' (DFunLike.congr_fun e f), fun x hx => ?_⟩
    obtain ⟨w, hw, e⟩ := h₂.surjOn (h₁.mapsTo hx)
    exact ⟨w, hw, h₁.injOn hw hx e⟩
  unfold traceGramDet
  congr 1
  ext a a'
  exact finsum_mem_eq_of_bijOn _ hr fun _ _ => rfl

end ArithmeticCore.MilnorWood2.LaurentBasics
