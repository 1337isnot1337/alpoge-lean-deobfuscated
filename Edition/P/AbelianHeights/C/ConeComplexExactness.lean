/- Reading edition
Shows the cone homotopy vanishes on the zero cochain and every supported exponent has a
nonnegative coordinate, then assembles exactness of the homogeneous Laurent cone complex.
-/

module
public import P.AbelianHeights.S.SmallIndexCechStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

universe u

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma coneHomotopy_zero (vertex : (ι → ℤ) → ι) :
    cechHomotopy vertex (0 : Finset ι → κ → LaurentRing ι B) = 0 := by
  funext K l
  ext a
  simp [cechHomotopy]

private lemma exists_nonneg_coord_of_support {n : ℕ} {μ : κ → ℤ}
    {c : Finset ι → κ → LaurentRing ι B} (hc : IsCochainSupported n c) (hμ : isCochainHomogeneous μ c)
    (htop : n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) (J : Finset ι) (l : κ)
    (a : ι → ℤ) (ha : a ∈ (c J l).coeff.support) : ∃ i, 0 ≤ a i := by
  by_cases hIndexJ : ∃ i, i ∉ J
  · obtain ⟨i, hi⟩ := hIndexJ
    exact ⟨i, hc.hLift38 J l a ha i hi⟩
  push Not at hIndexJ
  have hcJNeZero : c J ≠ 0 := fun h => by simp [h] at ha
  have hn : n = Fintype.card ι := by
    rw [← hc.card_eq J hcJNeZero, Finset.eq_univ_iff_forall.2 hIndexJ, Finset.card_univ]
  by_contra hneg
  push Not at hneg
  have hle : ∑ i, a i ≤ ∑ _i : ι, (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by linarith [hneg i]
  have := htop hn l
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hle
  linarith [hμ J l a ha]

theorem cone_complex_exactness : CechAcyclicityFromHomotopySmall.{u} := by
  intro hcone hcc ι B κ _ _ _ _ n μ c hc hμ hδ htop
  obtain ⟨hb, hcProp⟩ := hcc ι B κ (Classical.arbitrary ι) n μ c hc hμ
    (exists_nonneg_coord_of_support hc hμ htop)
  refine ⟨_, hb, hcProp, ?_⟩
  have h := hcone ι B κ (firstNonnegIndex (Classical.arbitrary ι)) c
  rwa [hδ, coneHomotopy_zero, add_zero] at h

end ArithmeticCore.AbelianHeights2.AlgebraicTools
