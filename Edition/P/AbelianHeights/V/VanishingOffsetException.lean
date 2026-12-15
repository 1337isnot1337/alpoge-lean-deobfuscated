/- Reading edition
Proves that when an offset polynomial is nonzero at a reference point but vanishes at a
related point, the selected coordinates obey an exceptional iterated size bound.
-/

module
public import P.AbelianHeights.P.ProjectionLiftConeConstruction
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta

public theorem exceptional_of_vanishing_offset_holds : exceptional_of_vanishing_offset := by
  intro G E s s' ι _ w T off F _ x hG hS hS2 hy hoff hw hx h0
  have hmono : ∀ {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ}, e ≤ e' → Bounded2 e P → Bounded2 e' P :=
    fun he hP => ⟨hP.1.trans he, hP.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  have hw' : ∀ l, AlgOfSize2 (s + s') E.y (w l) := fun l => by
    obtain ⟨H, hH, hb, h⟩ := hS2.2.2 l
    exact ⟨H, hH, hmono (Nat.le_add_right _ _) hb, h⟩
  obtain ⟨H, hH, hb, hBound⟩ := hS.1.2.2.2.2.2.2.2.2.1 E (s + s') ι w T off hy hw'
    (hmono (Nat.le_add_left _ _) hoff) hw
  exact ⟨H, hH, hmono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) hb, hBound F x hx h0⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
