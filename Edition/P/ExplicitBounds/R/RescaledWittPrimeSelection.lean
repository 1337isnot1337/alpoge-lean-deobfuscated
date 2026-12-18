/- Reading edition
Defines a prime selection condition for vanishing at integer Witt points and derives it by
rescaling weights and enlarging the complexity bound.
-/

import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.PrimeSelection.U.UniformSelectionStatement

noncomputable section

namespace ArithBounds.Construction6

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def WittVanishingPrimeSelection (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) :
    Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, ArithmeticCore.integerLogHeight (z l) ≤ τ l * J ∧ τ l ≤
        k) →
    (∀ i, ArithmeticCore.PolynomialBound k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, ArithmeticCore.PolynomialBound k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        ArithmeticCore.integerLogHeight (eval z (u j f)) ≤ k * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (ArithmeticCore.integerLogHeight (eval z (u j f)) / J)) →
    M ≠ 0 → ArithmeticCore.integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ ArithmeticCore.null p (PrimeCoordinates.PrimeFieldClosure p) n k
          (fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)) τ γ
          (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) F = 0

theorem null_mono_of_rescale2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') {c : ℝ} (hc : 0 < c) (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial K fun _ : ι => n) (j : ℕ) :
    ArithmeticCore.null p K n k r τ γ U j ≤
      ArithmeticCore.null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, weightAtMost p (fun _ : ν => n) K 1 k ≤ weightAtMost p (fun _ : ν => n) K 1 k' :=
    fun h => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ,
      weightAtMost p (fun _ : ι => n) K τ x ≤ weightAtMost p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    have e : indexWeight p (fun l => τ l / c) a = indexWeight p τ a / c := by
      simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mem_weightAtMost_iff.1 h a ha) hc.le
  have base : ArithmeticCore.relationSpace p K n k r ≤ ArithmeticCore.relationSpace p K n k' r := Submodule.map_mono
      (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left base _) ih) one))

theorem witt_vanishing_of_prime_selection {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q : ℕ} (hk : 0 < k) (h : ArithmeticCore.PrimeSelectionVanishing ι κ φ n s (4 * k ^ 2) J₀ Q) :
    WittVanishingPrimeSelection ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M hBound hz hρ hu hM hParamSpec
  have hc : (0 : ℝ) < 4 * k := by positivity
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg J₀).trans hBound
  have hKLeFourSq : k ≤ 4 * k ^ 2 := by nlinarith
  have hJLeScaled : J ≤ 4 * k * J := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hk]
  have hEnlargeBound {F : MvPolynomial ι ℤ} (hF : ArithmeticCore.PolynomialBound k Q J F) : ArithmeticCore.PolynomialBound (4 * k ^ 2)
      Q (4 * k * J) F :=
    ⟨hF.1.trans hKLeFourSq, fun a => (hF.2 a).trans hJLeScaled⟩
  obtain ⟨p, hp, hPSpec, hkp, hF⟩ :=
    h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M (hBound.trans hJLeScaled)
      (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
      (fun i => ⟨hEnlargeBound (hρ i).1, (hρ i).2⟩)
      (fun j hj => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
        refine ⟨fun f => ⟨hEnlargeBound (h₁ f).1, (h₁ f).2.1.trans hKLeFourSq, (h₁ f).2.2.1,
          by linarith [(h₁ f).2.2.2]⟩, h₂, div_nonneg h₃ hc.le, ?_⟩
        have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
          push_cast
          field_simp
        have e₂ : ∑ f, (g j f : ℝ) * (ArithmeticCore.integerLogHeight (eval z (u j f)) / (4 * k * J)) =
            (∑ f, (g j f : ℝ) * (ArithmeticCore.integerLogHeight (eval z (u j f)) / J)) / (4 * k) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ => by
            rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right h₄ hc.le)
      hM (hParamSpec.trans (mul_le_mul (Nat.cast_le.2 hKLeFourSq) hJLeScaled hJNonneg (Nat.cast_nonneg _)))
  exact ⟨p, hp, hPSpec, hKLeFourSq.trans_lt hkp,
    fun F hF' => hF F (null_mono_of_rescale2 p _ n hKLeFourSq hc _ τ γ _ s hF')⟩

end ArithBounds.Construction6
