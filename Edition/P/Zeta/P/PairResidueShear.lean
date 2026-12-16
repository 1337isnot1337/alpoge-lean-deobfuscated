/- Reading edition
Constructs joint residues approximating two conjugated lifts simultaneously, and shows
that shearing the first by ±1 times the second preserves the approximation. The new
error is δ + 2ε, where δ bounds how often the sheared lift differs from the exact shear.
-/

module

public import P.Zeta.C.ConeSumShearInvariance
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.P.PrimePowerReductionAndNonvanishing

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.PairResidueShear
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem.ConeShear

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroEstimates.Field.Quantitative2.Setup2 L)

theorem exists_pair_residues {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) {q q' : ℕ} [NeZero q] [NeZero q'] (Q : ℕ)
    (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : Q ≤ q) (hQ' : Q ≤ q') {X : SampleDomain → ResidueVector w.D q} {Y : SampleDomain → ResidueVector w.D q'}
    (hXY : Uniform2 (pair2 X Y)) :
    ∃ E : Fin 2 × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E ![w.galoisIntegerLift 1 X, w.galoisIntegerLift 1 Y] := by
  classical
  let moduli : Fin 2 → ℕ := ![q, q']
  haveI : ∀ α, NeZero (moduli α) := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact ‹NeZero q›
    · exact ‹NeZero q'›
  let e := (piFinTwoEquiv fun α => ResidueVector w.D (moduli α)).symm
  let coordMap : ∀ α, SampleDomain → ResidueVector w.D (moduli α) := fun α o => e (X o, Y o) α
  have hCoordNondeg : Uniform2 fun o α => coordMap α o := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hXY e
  have hQf : ∀ α, Q ≤ moduli α := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact hQ
    · exact hQ'
  obtain ⟨E, hE⟩ := w.exists_conjugates_near_residues hP n (ν := Fin 2) (q := moduli) Q hPQ hQf coordMap hCoordNondeg
  refine ⟨E, ?_⟩
  have hV : (fun α => w.galoisIntegerLift 1 (coordMap α)) = ![w.galoisIntegerLift 1 X, w.galoisIntegerLift 1 Y] := by
    funext α
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · rfl
    · rfl
  rw [← hV]
  exact hE

theorem nearResidues_shear {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} {ε δ : ℝ}
    {E : Fin 2 × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)} {V W V' : SampleDomain → 𝓞 L}
    (hE : w.conjugatesNearResidues P n ε E ![V, W]) (s : 𝓞 L) (hs : s = 1 ∨ s = -1)
    (hMismatchProb : prob (fun o => V' o ≠ V o + s * W o) ≤ δ) :
    w.conjugatesNearResidues P n (δ + 2 * ε) (shearResidues (w.evalOrZero P n s) E) ![V', W] := by
  classical
  unfold ZeroEstimates.Field.Quantitative2.Setup2.conjugatesNearResidues at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  have hε : 0 ≤ ε := le_trans measureReal_nonneg (hpr 0 1)
  have hδ : 0 ≤ δ := le_trans measureReal_nonneg hMismatchProb
  refine ⟨?_, fun α τ' => ?_⟩
  · let F : ZMod ((P : ℕ) ^ n) → (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      fun σ e i => if i.1 = 0 then e i + σ * e (1, i.2) else e i
    have hF : ∀ σ e, F (-σ) (F σ e) = e := by
      intro σ e
      funext i
      by_cases hi : i.1 = 0
      · simp only [F, hi, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
        ring
      · simp only [F, hi, if_false]
    let eqv : (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := F (w.evalOrZero P n s)
        invFun := F (-w.evalOrZero P n s)
        left_inv := hF _
        right_inv := fun e => by simpa using hF (-w.evalOrZero P n s) e }
    have hU' : Uniform2 (fun o i => E i o) := by convert hU
    convert AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hU' eqv
    rfl
  · have hTauFixesS : τ' • s = s := by
      rcases hs with rfl | rfl
      · exact smul_one τ'
      · rw [smul_neg, smul_one]
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · have h0 := hpr 0 τ'
      have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 ⊢
      have hsub : {o | shearResidues (w.evalOrZero P n s) E (0, τ') o ≠ w.evalOrZero P n (τ' • V' o)} ⊆
          ({o | E (0, τ') o ≠ w.evalOrZero P n (τ' • V o)} ∪ {o | E (1, τ') o ≠ w.evalOrZero P n (τ' • W o)}) ∪
            {o | V' o ≠ V o + s * W o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, hShearEq⟩ := hn
        simp only [shearResidues, if_true]
        rw [e0, e1, hShearEq, smul_add, smul_mul', hTauFixesS, map_add, w.primePowerReduction_mul hP]
      calc prob (fun o => shearResidues (w.evalOrZero P n s) E (0, τ') o ≠ w.evalOrZero P n (τ' • V' o))
          ≤ pairConsistencyIndicator.real (({o | E (0, τ') o ≠ w.evalOrZero P n (τ' • V o)} ∪
              {o | E (1, τ') o ≠ w.evalOrZero P n (τ' • W o)}) ∪ {o | V' o ≠ V o + s * W o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ hMismatchProb)
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_one, Matrix.head_cons] at h1 ⊢
      have hShearFixesSecond : ∀ o, shearResidues (w.evalOrZero P n s) E (1, τ') o = E (1, τ') o := fun o => by
        simp only [shearResidues, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      simp only [hShearFixesSecond]
      linarith

end ZetaTheory.RealizationSystem.PairResidueShear
