/- Reading edition
Establishes a lower bound on the prime support scale and derives properties of copy moduli
for ordered levels under sphere cap input assumptions.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem one_le_scaling_Y (sc : InfiniteDepthScaling) : 1 ≤ sc.Y := by
  obtain ⟨P, hPMem⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hPMem
  have hle := (sc.bounded2 P hPMem).2
  have : ((P : ℕ) : ℝ) ≤ sc.Y := hle
  linarith

open Classical in
theorem copy_modulus_of_sphere_cap_input : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ γ : CopyIndex2 κ Ps sc.n, copyModulus (Ps := Ps) g sc.T sc.n q γ ≠ 0 := by
  refine ⟨16, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hH γ
  rcases γ with α | ⟨⟨p, hp⟩, α, j⟩
  · exact NeZero.ne (q α)
  show stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) (j.1 + 1) ≠ 0
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hH.hGood14.1.2.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hTPowLeBeta
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hOneLtBetaT : 1 < g.β * sc.T := by linarith
  have hx : 1 < copyScale g sc.T := one_lt_pow₀ hOneLtBetaT (by norm_num)
  have hP2 : 2 ≤ underlyingPrime p := p.1.P.2.two_le
  have hD : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := w.ω.index_nonempty
    exact Fintype.card_pos
  have hPrimeLeT : ((underlyingPrime p : ℕ) : ℝ) ≤ sc.T := by
    have h1 := (hH.primeDivisors p hp).2.2.1
    have hP1 : (1 : ℝ) ≤ ((underlyingPrime p : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ underlyingPrime p := by omega
      exact_mod_cast this
    exact (le_self_pow₀ hP1 (by omega)).trans h1
  obtain ⟨hCountLower, hCountUpper, -⟩ := power_ceiling_bounds_and_dvd hP2 hx
  have hOneLeCount : (1 : ℝ) ≤ (powerCeiling (underlyingPrime p) (copyScale g sc.T) : ℝ) := by linarith
  have hCountLePow : (powerCeiling (underlyingPrime p) (copyScale g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
    have h3 : (0 : ℝ) ≤ copyScale g sc.T := by linarith
    have h5 : ((underlyingPrime p : ℕ) : ℝ) * copyScale g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 :=
      mul_le_mul (hPrimeLeT.trans hTLeBetaT) le_rfl h3 (by linarith)
    have h4 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
    linarith
  have hj : j.1 ≤ 2 * sc.n := Nat.lt_succ_iff.mp j.2
  have hle : stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (j.1 + 1) ≤ q α := by
    have hR : ((stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) ≤
        (q α : ℝ) := by
      have e1 : ((stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) =
          (powerCeiling (underlyingPrime p) (copyScale g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) := by
        unfold stageDivisor; push_cast; ring
      rw [e1]
      have s1 : (powerCeiling (underlyingPrime p) (copyScale g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) ≤
          (powerCeiling (underlyingPrime p) (copyScale g sc.T) : ℝ) ^ (3 * sc.n + 4) := pow_le_pow_right₀ hOneLeCount (by omega)
      have s2 : (powerCeiling (underlyingPrime p) (copyScale g sc.T) : ℝ) ^ (3 * sc.n + 4) ≤ ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) :=
        pow_le_pow_left₀ (by linarith) hCountLePow _
      have hPowCompare : ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hOneLtBetaT.le (by nlinarith)
      have hLeYMul : (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_scaling_Y sc))
      exact s1.trans (s2.trans (hPowCompare.trans (hLeYMul.trans (hH.side α))))
    exact_mod_cast hR
  exact (stage_divisor_le_and_modulus_pos hP2 hx sc.n (q α) (j.1 + 1) hle).2.ne'

open Classical in
theorem ordered_level_copy_modulus_estimate (w : Setup2 L) (g : ExtendedGridPoint) (T : ℝ) (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ps : Finset (Place2 L)) (q : κ → ℕ) [∀ α, NeZero (q α)]
    [∀ γ : CopyIndex2 κ Ps n, NeZero (copyModulus (Ps := Ps) g T n q γ)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α)
    (hNondegPair15 : Uniform2 (fun o α => (X α o, V α o))) :
    ∃ (targetType : Type) (_ : Fintype targetType) (_ : DecidableEq targetType) (Z : SampleDomain → targetType)
      (copyPoints : ∀ γ : CopyIndex2 κ Ps n, SampleDomain → ResidueVector w.D (copyModulus (Ps := Ps) g T n q γ)),
      Uniform2 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ (∀ α, copyPoints (Sum.inl α) = X α) ∧
      (∀ x, ∃ f : targetType → ResidueVector w.D (copyModulus (Ps := Ps) g T n q (Sum.inr x)), ∀ o, copyPoints (Sum.inr x) o = f (Z o)) ∧
      Uniform2 (fun o => ((fun γ => copyPoints γ o), (fun α => V α o))) := by
  haveI hNonzero : Nonempty (∀ x : Ps × κ × Fin (2 * n + 1), ResidueVector w.D (copyModulus (Ps := Ps) g T n q (Sum.inr x))) :=
    ⟨fun _ _ => 0⟩
  obtain ⟨Z, hZNondeg, hind⟩ :=
    exists_nondegenerate_indep (∀ x : Ps × κ × Fin (2 * n + 1), ResidueVector w.D (copyModulus (Ps := Ps) g T n q (Sum.inr x))) hNondegPair15.1
  have hPairNondeg : Uniform2 (pair2 (fun o α => (X α o, V α o)) Z) := nondegenerate_pair_iff.mpr ⟨hNondegPair15, hZNondeg, hind.symm⟩
  let copyPoints : ∀ γ : CopyIndex2 κ Ps n, SampleDomain → ResidueVector w.D (copyModulus (Ps := Ps) g T n q γ) := fun γ =>
    Sum.rec (motive := fun γ => SampleDomain → ResidueVector w.D (copyModulus (Ps := Ps) g T n q γ)) (fun α => X α)
      (fun x o => Z o x) γ
  let e : ((∀ α, ResidueVector w.D (q α) × Θ α) ×
      (∀ x : Ps × κ × Fin (2 * n + 1), ResidueVector w.D (copyModulus (Ps := Ps) g T n q (Sum.inr x)))) ≃
      ((∀ γ : CopyIndex2 κ Ps n, ResidueVector w.D (copyModulus (Ps := Ps) g T n q γ)) × (∀ α, Θ α)) :=
    { toFun := fun r => (fun γ => Sum.rec (motive := fun γ => ResidueVector w.D (copyModulus (Ps := Ps) g T n q γ))
          (fun α => (r.1 α).1) (fun x => r.2 x) γ, fun α => (r.1 α).2)
      invFun := fun r => (fun α => (r.1 (Sum.inl α), r.2 α), fun x => r.1 (Sum.inr x))
      left_inv := fun r => rfl
      right_inv := fun r => by
        refine Prod.ext ?_ rfl
        funext γ
        rcases γ with α | x <;> rfl }
  refine ⟨_, inferInstance, inferInstance, Z, copyPoints, hPairNondeg, fun α => rfl, fun x => ⟨fun z => z x, fun o => rfl⟩, ?_⟩
  have hu := Locality.nondegenerate_comp_equiv hPairNondeg e
  have hFunEq : (fun o => ((fun γ => copyPoints γ o), (fun α => V α o))) =
      fun o => e (pair2 (fun o α => (X α o, V α o)) Z o) := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    rcases γ with α | x <;> rfl
  rw [hFunEq]
  convert hu using 1

end ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
