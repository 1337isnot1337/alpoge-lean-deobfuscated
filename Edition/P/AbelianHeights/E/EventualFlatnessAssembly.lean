/- Reading edition
Combines eventual Čech vanishing, flatness of supported cokernels and chart gluing to
obtain eventual flatness of graded cokernels, and records the top-level assembly
statement.
-/

module
public import P.AbelianHeights.T.TwistedCechLiftStatements
public import P.AbelianHeights.C.CechVanishingFromDescent

@[expose] public section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial GradedFreeComplex

theorem eventually_flat_of_vanishing (hUniform20 : EventualCechVanishing.{u})
    (hSupported14 : SupportedCokernelFlat.{u}) (hFromCharts : CokernelFlatFromCharts.{u}) :
    EventuallyFlatCokernel.{u} := by
  intro ι B _ _ _ _ C 𝔞 d₀ hTwistLt hRankFree hex hloc
  obtain ⟨n₀, hn₀⟩ := hUniform20 ι B C d₀ hex
  exact ⟨n₀, fun d hd => hFromCharts ι B C d (fun n hn => hn₀ d hd n hn)
    (fun J hIndexJ => hSupported14 ι B C 𝔞 hTwistLt hRankFree hloc J hIndexJ d)⟩

theorem descent_trivial_above_card {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B]
    (C : GradedFreeComplex ι B) (q : ℕ) (m : ℤ) (hq : Fintype.card ι < q) :
    C.hasCechLift 0 q m := by
  intro c e hc _ _ _
  have hc0 : c = 0 := by
    funext J
    by_contra hIndexJ
    have := hc.card_eq J hIndexJ
    have := J.card_le_univ
    omega
  refine ⟨0, 0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hc0, cechDiff, resolutionDiff]

theorem main_flatness_of_components (huni : UniformCechVanishingBaseChange.{0})
    (hEventualFlat : EventuallyFlatCokernel.{0}) (hpres : ExistsGradedResolution.{0})
    (hBaseChange17 : ExactnessBaseChangeOfFlat.{0}) (hbc : PresentationBaseChange.{0})
    (hCechLift : CechLiftFromResolution.{0}) (hTensorTransfer : CechLiftTensorTransfer.{0})
    (hempty : CechLiftEmptyVariables.{0}) : EventualCechLiftOfFlat := by
  intro B ι _ _ _ _ 𝔞 hhom hloc
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, fun B' ν _ _ q m hm => hempty ι B B' ν 𝔞 q m hm⟩
  obtain ⟨C, hrank, hTwistLt, hRankFree, hex⟩ := hpres ι B 𝔞 hhom
  obtain ⟨n₁, hn₁⟩ := hEventualFlat ι B C 𝔞 0 hTwistLt hRankFree (fun j _ => hex j 0) hloc
  obtain ⟨n₀, hn₀⟩ := huni ι B C
  refine ⟨n₀.toNat, fun B' ν _ _ q m hm => ?_⟩
  apply hTensorTransfer ι B B' ν 𝔞 q m
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι → (C.baseChange2 (algebraMap B B')).isExactAbove j n₁ :=
    fun j hj => hBaseChange17 ι B B' C n₁ (Fintype.card ι) (fun j' _ => hex j' n₁) hn₁ j (by omega)
  have hBaseChange6 : (C.baseChange2 (algebraMap B B')).hasCechLift 0 q m := by
    rcases le_or_gt q (Fintype.card ι) with hq | hq
    · exact hn₀ B' (algebraMap B B') n₁ hex' m (by omega) q hq
    · exact descent_trivial_above_card _ q m hq
  exact hCechLift ι B' (C.baseChange2 (algebraMap B B')) (𝔞.map (MvPolynomial.map (algebraMap B B')))
    hrank hTwistLt (hbc ι B B' (algebraMap B B') C 𝔞 hRankFree) q m hBaseChange6

end ArithmeticCore.AbelianHeights2.AlgebraicTools
