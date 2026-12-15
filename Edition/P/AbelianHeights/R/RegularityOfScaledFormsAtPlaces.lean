/- Reading edition
Shows a valuation ring over a number field is trivial or comes from a finite place, then
proves scaled top forms are regular at every such place.
-/

module
public import P.AbelianHeights.R.RegularTopFormFromSpans
public import P.AbelianHeights.C.ChartsFromTranscendenceBases
public import P.AbelianHeights.P.PlaceValuationSubringCharacterization
public import P.AbelianHeights.P.PlaceOrderArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open NumberField IsDedekindDomain Neron2 Dual
open scoped NNReal ENNReal nonZeroDivisors

namespace RegularFormAtPlaces

theorem valuation_ring_trivial_or_place {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : Subalgebra (𝓞 L) K) (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) :
    (∀ c : L, algebraMap L K c ∈ O) ∨
      ∃ w : HeightOneSpectrum (𝓞 L), ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
  classical
  by_cases h : ∀ c : L, algebraMap L K c ∈ O
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨c₀, hc₀⟩ := h
  let V : ValuationSubring L := (faltingsComparisonAssembly.toValuationSubring2 O hO).comap (algebraMap L K)
  have hV : ∀ c, c ∈ V ↔ algebraMap L K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap]
    exact Iff.rfl
  have hint : ∀ r : 𝓞 L, (r : L) ∈ V := fun r => by
    rw [hV, ← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  let p : Ideal (𝓞 L) :=
    { carrier := {r | V.valuation (algebraMap (𝓞 L) L r) < 1}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢
        exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at hx ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hint c))) hx }
  have hp : ∀ r : 𝓞 L, r ∈ p ↔ V.valuation (r : L) < 1 := fun r => Iff.rfl
  have hCoeMul : ∀ x y : 𝓞 L, ((x * y : 𝓞 L) : L) = (x : L) * (y : L) := fun x y => map_mul (algebraMap (𝓞 L) L) x y
  have hprime : p.IsPrime := by
    refine ⟨fun h1 => ?_, fun {x y} hxy => ?_⟩
    · have := (hp 1).1 (h1 ▸ Submodule.mem_top)
      simp at this
    · rw [hp, hCoeMul, map_mul] at hxy
      by_contra hNonzero
      push_neg at hNonzero
      rw [hp, hp, not_lt, not_lt] at hNonzero
      have hx1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint x)) hNonzero.1
      have hy1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint y)) hNonzero.2
      rw [hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have hNonzero : p ≠ ⊥ := by
    intro hbot
    apply hc₀
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ c₀
    dsimp only at hrd
    rw [← hrd, ← hV, IsFractionRing.mk'_eq_div]
    have hdNeZero : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have hValD : V.valuation ((d : 𝓞 L) : L) = 1 := by
      refine le_antisymm ((V.valuation_le_one_iff _).2 (hint _)) (not_lt.1 fun hlt => hdNeZero ?_)
      have : (d : 𝓞 L) ∈ p := (hp _).2 hlt
      rw [hbot] at this
      exact this
    rw [div_eq_mul_inv]
    refine V.mul_mem _ _ (hint r) ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, hValD, inv_one]
  let w : HeightOneSpectrum (𝓞 L) := ⟨p, hprime, hNonzero⟩
  refine ⟨w, fun c => ?_⟩
  rw [← hV]
  refine Neron2.chartBaseChangeStable.valuation_subring_eq_place_ring L w V hint (fun r hr x hx hrx => ?_) c
  have h1 : V.valuation ((r : L) * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hx)) ((hp r).1 hr)
  rw [hrx, map_one] at h1
  exact lt_irrefl _ h1

theorem scaled_form_regular_at_place (hF : DistanceBounds) {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra AlgebraicNumbers3 F] (a : L →+* AlgebraicNumbers3) (ψ : K →+* F) (hCompat56 : IsScalarExtensionCompositum a ψ) {g : ℕ} (m : ImportedTopFormModel L K g)
    (n : ℕ) (hn : ∀ s : FinitePlace5, s.v n * localFormNorm s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1)
    (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (hO : IsSmoothPlace2 L O)
    (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) :
    RegularOn2 L (O : Set K) (algebraMap L K (n : L) • m.formIn2 L K) := by
  obtain ⟨hxb, -⟩ := (hF.dual_points_input L K g).1 m
  obtain ⟨T, hT⟩ := faltingsComparisonAssembly.exists_chart_of_transcendence_basis L K g w O (fun j => (m.coord j : K))
    m.isTranscendenceBasis hO hw
  have hIndepT : IsFiniteTranscendenceBasis2 L T := ((hF.dual_foundation L K g (fun j => (m.coord j : K))).2.2 hxb).2.1 T hT.indep
  obtain ⟨newCoeff, hCoeffSpec, -⟩ := ((hF.dual_foundation L K g T).2.2 hIndepT).1 (m.formIn2 L K)
  obtain ⟨s, hs⟩ := (hF.dual_auxiliary_reduction L a).1 w
  obtain ⟨v, hvp, hvf, hvLast⟩ := hF.dual_reduction_package L K F a ψ hCompat56 g s w O T hs hT hIndepT
  have hFormEq : m.formIn2 L K = tripleForm L (m.coeff : K) (fun j => (m.coord j : K)) := by
    simp [ImportedTopFormModel.formIn2, tripleForm]
  have hrel := (hF.dual_foundation_step L K AlgebraicNumbers3 F a ψ g 2 ![(m.coeff : K), -newCoeff] ![fun j => (m.coord j : K), T] hCompat56.1).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hFormEq, hCoeffSpec]
    simp [tripleForm, neg_smul])
  rw [Fin.sum_univ_two] at hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hrel
  have hFormMapEq : tripleForm AlgebraicNumbers3 (ψ m.coeff) (fun j => ψ (m.coord j)) = tripleForm AlgebraicNumbers3 (ψ newCoeff) (ψ ∘ T) := by
    rw [← sub_eq_zero, ← hrel]
    simp [tripleForm, neg_smul, sub_eq_add_neg]
  have hnorm : isFormNormAt s v (tripleForm AlgebraicNumbers3 (ψ m.coeff) (fun j => ψ (m.coord j))) (v (ψ newCoeff)) :=
    ⟨hvp, ψ ∘ T, ψ newCoeff, hvf, hFormMapEq, rfl⟩
  have hle : ((v (ψ newCoeff) : ℝ≥0) : ℝ≥0∞) ≤ localFormNorm s (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    unfold localFormNorm
    exact le_iSup_of_le v (le_iSup_of_le (v (ψ newCoeff)) (le_iSup_of_le hnorm le_rfl))
  have hmul : ((s.v n * v (ψ newCoeff) : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.coe_mul]
    exact (mul_le_mul' le_rfl hle).trans (hn s)
  have hv1 : v (ψ (algebraMap L K (n : L) * newCoeff)) ≤ 1 := by
    have hNatCast : ψ (algebraMap L K (n : L)) = algebraMap AlgebraicNumbers3 F (n : AlgebraicNumbers3) := by simp
    rw [map_mul, hNatCast, map_mul, hvp.const]
    exact_mod_cast hmul
  have hmem : algebraMap L K (n : L) * newCoeff ∈ O := (hvLast _).2 hv1
  rw [hCoeffSpec, tripleForm, smul_smul]
  refine ⟨1, ![algebraMap L K (n : L) * newCoeff], ![T], fun j => ⟨?_, fun i => ?_⟩, by simp⟩
  · fin_cases j
    simpa using hmem
  · fin_cases j
    simpa using hT.mem i

theorem smul_of_mem {L K S : Type} [Field L] [Field K] [Algebra L K] [CommRing S] [Algebra S K] {g : ℕ}
    {O : Subalgebra S K} {t : K}
    (ht : t ∈ O) {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOn2 L (O : Set K) ω) : RegularOn2 L (O : Set K) (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨mul_mem ht (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem regular_form_places_of_generic (hgen : RegularOnSmoothSubalgebra) : RegularFormPlaceStep := by
  intro hF hAux L K F _ _ _ _ _ _ a ψ hCompat56 g m hcov
  have hGenApplied := fun O hO hc => hgen hF L K F a ψ hCompat56 g m O hcov hO hc
  by_cases hs : Nonempty FinitePlace5
  · obtain ⟨s⟩ := hs
    obtain ⟨n, hn, hnb⟩ := (hAux F s g (ψ m.coeff) (fun j => ψ (m.coord j))).2 hcov
    refine ⟨(n : L), fun O hO _ => ?_, by exact_mod_cast hn.ne'⟩
    rcases valuation_ring_trivial_or_place O hO.1 with hc | ⟨w, hw⟩
    · exact smul_of_mem (hc n) (hGenApplied O hO hc)
    · exact scaled_form_regular_at_place hF a ψ hCompat56 m n hnb w O hO hw
  · refine ⟨1, fun O hO _ => ?_, one_ne_zero⟩
    rcases valuation_ring_trivial_or_place O hO.1 with hc | ⟨w, _⟩
    · rw [map_one, one_smul]
      exact hGenApplied O hO hc
    · exact absurd ⟨((hF.dual_auxiliary_reduction L a).1 w).choose⟩ hs

end RegularFormAtPlaces

public theorem regular_form_places_holds : RegularFormPlaceStep :=
  RegularFormAtPlaces.regular_form_places_of_generic RegularFormAtPlaces.regular_top_form_holds

end ArithmeticCore.AbelianHeights2.Semistable2
