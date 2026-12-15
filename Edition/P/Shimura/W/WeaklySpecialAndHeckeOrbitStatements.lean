/- Reading edition
Defines weakly special subsets, Hecke-type translates and graph-special sets in a period
domain, and states graph Zilber–Pink, finiteness of maximal atypical sets, and that
Hecke-dense subvarieties are weakly special.
-/

import P.Shimura.M.MixedPeriodDomainsAndIndexedForms

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix PureShimura2

variable {n : ℕ} (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def isWeaklySpecial (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), ∃ μ₁ ∈ hermitianDomain2 D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ splitting_map ℂ x ∈ MixedShimura2.spanOver2 ℂ (U : Set (Fin n → ℚ))) ∧
    S = MixedShimura2.hull2 (Eqv D Γ) {μ ∈ hermitianDomain2 D μ₀ | μ - μ₁ ∈ MixedShimura2.spanOver2 ℂ (U : Set (Fin n → ℚ))}

def heckeTranslates (μ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {μ' ∈ hermitianDomain2 D μ₀ | ∃ (U : Submodule ℚ (Fin n → ℚ)) (φ : Matrix (Fin n) (Fin n) ℚ), D.u ≤ U ∧ μ ∈ domain2 D μ₀ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U ∧ φ *ᵥ ad D.L ℚ x *ᵥ y - ad D.L ℚ (φ *ᵥ x) *ᵥ φ *ᵥ y ∈ D.u) ∧
    (∀ s ∈ D.u, φ *ᵥ s ∈ D.u) ∧ μ' - φ.map (Rat.cast : ℚ → ℂ) *ᵥ μ ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Fin n → ℚ))}

def isGraphSpecial (a : Fin n → ℂ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ G : Submodule ℚ (Fin n ⊕ Fin n → ℚ),
    (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
    (∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G) ∧ S.Nonempty ∧
    S = MixedShimura2.hull2 (Eqv D Γ) {μ ∈ hermitianDomain2 D μ₀ | Sum.elim a μ ∈ MixedShimura2.spanOver2 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}

def graphZilberPink : Prop :=
  ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ periodPoints2 D → IsArithmeticSubgroup D μ₀ Γ → ∀ a ∈ hermitianDomain2 D μ₀,
    MixedShimura2.ZilberPinkHolds2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) (isGraphSpecial D μ₀ Γ a) (Eqv D Γ) (complexDimension2 D μ₀ - Module.finrank ℚ D.u)

def maximalAtypicalFinite : Prop :=
  ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ periodPoints2 D → IsArithmeticSubgroup D μ₀ Γ →
    ∀ V, MixedShimura2.Subvariety2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) V → {Q | Maximal (fun S => IsSpecialSet D μ₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, IsSpecialSet D μ₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => IsSpecialSet D μ₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

def heckeDenseIsWeaklySpecial : Prop :=
  ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ periodPoints2 D → IsArithmeticSubgroup D μ₀ Γ →
    ∀ V μ, MixedShimura2.Subvariety2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) V →
      (∀ F ∈ forms2 D μ₀ Γ, (∀ p ∈ V ∩ heckeTranslates D μ₀ μ, F p = 0) → ∀ p ∈ V, F p = 0) → isWeaklySpecial D μ₀ Γ V

end MixedShimura3
