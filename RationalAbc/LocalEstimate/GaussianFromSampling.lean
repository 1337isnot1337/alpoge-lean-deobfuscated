import RationalAbc.LocalEstimate.PrimeCuts
import Mathlib.Probability.Independence.InfinitePi

/-!
# Recovering the Gaussian laws for unpaired labels

The local estimate assumes Gaussian data for every uniform sample on
paired labels σ × Bool. The prime cuts need the law for a sample on σ.
Add an independent copy of the label space, give it zero coefficients,
then restrict along the injection α ↦ (α, false). The subfamily law in
P.M46990:37–45 identifies the two evaluations.

This is a bridge between two projections of the arithmetic hypotheses.
The only use of positive variance is to ensure that the zero level is
available when requesting the Gaussian data.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace RationalAbcReading.Preliminary.ResidueSampling.Coordinates

/-- Extend a finite uniform observation by an independent uniform draw
on coordinates disjoint from its support (compare P.M70893:42–46). -/
theorem Uniform.with_fresh {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : Outcome → Γ}
    (hu : Uniform E) : ∃ F : Outcome → Γ, Uniform (fun ω => (E ω, F ω)) := by
  obtain ⟨I, hI⟩ := hu.1
  obtain ⟨J, hd, card⟩ := fresh_support I (Fintype.card_pos (α := Γ))
  let e : Values J ≃ Γ := Fintype.equivOfCardEq card
  let F := e ∘ read J
  have hF : Uniform F := (read_uniform J).equiv e
  have hi : iIndepFun (fun (i : Index) (ω : Outcome) => ω i) measure :=
    iIndepFun_infinitePi (P := fun i : Index => (PMF.uniformOfFintype (Fin (i.1 + 2))).toMeasure)
      (X := fun i (x : Fin (i.1 + 2)) => x) (fun _ => measurable_id)
  have hij : IndepFun (read I) (read J) measure :=
    hi.indepFun_finset I J hd (fun i => measurable_pi_apply i)
  obtain ⟨K, h₁, h₂⟩ := common_support hu.1 hF.1
  refine ⟨F, ⟨K, fun _ _ h => Prod.ext (h₁ h) (h₂ h)⟩, ?_⟩
  rintro ⟨x, y⟩
  have h := hij.measure_inter_preimage_eq_mul {v | E (extend I v) = x} {w | e w = y}
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hx : read I ⁻¹' {v | E (extend I v) = x} = {ω | E ω = x} := by
    ext ω
    exact (congrArg (· = x) (extend_read hI ω)).to_iff
  rw [hx] at h
  have hp : probability (fun ω => E ω = x ∧ F ω = y) =
      probability (fun ω => E ω = x) * probability (fun ω => F ω = y) := by
    have hr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul] at hr
    exact hr
  simp only [Prod.mk.injEq, hp, hu.2, hF.2, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv]

variable {σ Γ : Type}

private def interleave : (σ → Γ) × (σ → Γ) ≃ (σ × Bool → Γ) where
  toFun X i := if i.2 then X.2 i.1 else X.1 i.1
  invFun Y := (fun i => Y (i, false), fun i => Y (i, true))
  left_inv _ := rfl
  right_inv Y := by
    funext ⟨i, b⟩
    cases b <;> rfl

/-- Recover the original tuple exactly on the false labels. -/
theorem Uniform.paired [Fintype σ] [DecidableEq σ] [Fintype Γ] [Nonempty Γ] (E : σ → Outcome → Γ)
    (hu : Uniform (fun ω α => E α ω)) :
    ∃ F : σ × Bool → Outcome → Γ, Uniform (fun ω α => F α ω) ∧
      ∀ i, F (i, false) = E i := by
  obtain ⟨Z, hZ⟩ := hu.with_fresh
  exact ⟨fun α ω => interleave ((fun i => E i ω), Z ω) α, hZ.equiv interleave, fun _ => rfl⟩

end RationalAbcReading.Preliminary.ResidueSampling.Coordinates

namespace RationalAbcReading.LocalGeometry
open LinearSystems Preliminary

namespace PrimeGeometry.Estimates.PrimeArithmetic

local instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.property⟩

/-- Both laws used in the prime cut estimates follow from the sampling
clause alone. The approximation witnesses are not used here. -/
theorem gaussian_laws (A : PrimeArithmetic) : A.GaussianLaws := by
  intro P n ζ κ exactFamily σ _ _ E a hE hv
  have hn : 0 < n := by
    by_contra h
    have : IsEmpty (σ × Fin n) := ⟨fun i => h (Nat.zero_le _ |>.trans_lt i.2.isLt)⟩
    simp [Selection.gramVariance] at hv
  obtain ⟨F, hF, agrees⟩ := ResidueSampling.Coordinates.Uniform.paired
    (Γ := ZMod ((P : ℕ) ^ n)) E hE
  have samples : HasSamples A.W P (n := n) ζ κ := exactFamily.2
  obtain ⟨d, _⟩ := samples (fun _ : σ => 0) F (fun _ => hn) hF
  refine ⟨?_, d.linear.gram E a a hE⟩
  let i : σ ↪ σ × Bool := ⟨fun s => (s, false), fun _ _ h => congrArg Prod.fst h⟩
  let b : (σ × Bool) × Fin n → ℝ≥0 := fun x => if x.1.2 then 0 else a (x.1.1, x.2)
  have restrict : ζ F b = ζ E a := by
    have h := d.linear.sub F i b hF (by
      rintro ⟨⟨s, flag⟩, k⟩ h
      cases flag
      · exact False.elim (h ⟨s, rfl⟩)
      · rfl)
    have left : F ∘ i = E := funext agrees
    exact h.trans (congrArg (fun Y => ζ Y a) left)
  rw [← restrict]
  exact d.normal b

end PrimeGeometry.Estimates.PrimeArithmetic
end RationalAbcReading.LocalGeometry
