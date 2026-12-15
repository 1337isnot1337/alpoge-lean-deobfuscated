/- Reading edition
Proves that the count of a principal fractional ideal at a place equals the order and that
ideal counts are bounded by member orders. Deduces count bounds for ideals of multipliers
making a top form regular.
-/

module
public import P.AbelianHeights.P.PlaceOrderArithmetic
public import P.AbelianHeights.P.PlaceValuationSubringCharacterization

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly
open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

section Count
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem count_spanSingleton_eq_placeOrder {x : L} (hx : x ≠ 0) :
    count L w (spanSingleton (𝓞 L)⁰ x) = placeOrder2 w x := by
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ x
  have hd : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hn : n ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  have h : spanSingleton (𝓞 L)⁰ (IsLocalization.mk' L n d) =
      spanSingleton (𝓞 L)⁰ ((algebraMap (𝓞 L) L d)⁻¹) * ((Ideal.span {n} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, IsFractionRing.mk'_eq_div, div_eq_mul_inv,
      mul_comm]
  rw [count_well_defined L w (spanSingleton_ne_zero_iff.2 hx) h]
  unfold placeOrder2
  rw [HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
    WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero, WithZero.log_exp, WithZero.log_exp]
  ring

theorem count_le_placeOrder_of_mem {I : FractionalIdeal (𝓞 L)⁰ L} {x : L} (hx : x ∈ I) (hx0 : x ≠ 0) :
    count L w I ≤ placeOrder2 w x := by
  rw [← count_spanSingleton_eq_placeOrder w hx0]
  exact count_mono L w (spanSingleton_ne_zero_iff.2 hx0) (spanSingleton_le_iff_mem.2 hx)

end Count

section Regular
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {O : Subalgebra (𝓞 L) K}

theorem add5 {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOn2 L O ω₁) (h₂ : RegularOn2 L O ω₂) :
    RegularOn2 L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem smul_of_mem {x : K} {ω : ⋀[K]^g Ω[K⁄L]} (hx : x ∈ O) (h : RegularOn2 L O ω) :
    RegularOn2 L O (x • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => x * a j, f, fun j => ⟨mul_mem hx (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

end Regular

theorem multiplier_count_le_order : MultiplierIdealCountBound := by
  intro L K _ _ _ _ g ω I hI0 hWMem w
  classical
  by_contra hcon
  push_neg at hcon
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have hWNe : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have hIWNe : I * W⁻¹ ≠ 0 := mul_ne_zero hI0 (inv_ne_zero hWNe)
  have hCountMulInv : count L w (I * W⁻¹) = count L w I - 1 := by
    rw [count_mul L w hI0 (inv_ne_zero hWNe), count_inv, count_self]
    ring
  have hIJ : I ≤ I * W⁻¹ := by
    have h1 : (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ W⁻¹ := by
      simpa using inv_anti_mono hWNe one_ne_zero coeIdeal_le_one
    calc I = I * 1 := (mul_one I).symm
      _ ≤ I * W⁻¹ := mul_right_mono h1
  have hIWNeI : I * W⁻¹ ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [hCountMulInv] at this
    omega
  obtain ⟨c', hcPrimeMem3, hcNotMem⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ hIWNeI.symm)
  apply hcNotMem
  have hmem : c' ∈ (I : Set L) := by
    rw [hWMem]
    intro O hOVal hint
    by_cases hO : ∀ y ∈ W⁻¹, algebraMap L K y ∈ O
    · refine FractionalIdeal.mul_induction_on hcPrimeMem3 ?_ ?_
      · intro x hx y hy
        have hxI : x ∈ smoothMultipliers2 L (𝓞 L) ω := by
          rw [← hWMem]
          exact hx
        rw [map_mul, mul_comm, mul_smul]
        exact smul_of_mem (hO y hy) (hxI O hOVal hint)
      · intro a b ha hb
        rw [map_add, add_smul]
        exact add5 ha hb
    · push_neg at hO
      obtain ⟨y, hy, hyNotMem⟩ := hO
      have hMemIff : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
        have key := chartBaseChangeStable.valuation_subring_eq_place_ring L w ((toValuationSubring2 O hOVal.1).comap (algebraMap L K))
          (fun r => hint r) (fun r hr x hx hrx => hyNotMem ?_)
        · exact fun c => key c
        · have hyr := (mem_inv_iff hWNe).1 hy (r : L) ((mem_coeIdeal _).2 ⟨r, hr, rfl⟩)
          obtain ⟨s, hs⟩ := (mem_one_iff _).1 hyr
          have : y = (y * r) * x := by rw [mul_assoc, hrx, mul_one]
          rw [this, map_mul, ← hs]
          exact mul_mem (hint s) hx
      obtain ⟨hOEq, hWitness15, hreg, hlt⟩ := hcon O hOVal hMemIff
      have hcNe : c' ≠ 0 := fun h => hcNotMem (h ▸ zero_mem _)
      have hle := count_le_placeOrder_of_mem w hcPrimeMem3 hcNe
      have hq : algebraMap L K (c' / hOEq) ∈ O := (hMemIff _).2 ((valuation_le_one_iff_order_nonneg4 w (div_ne_zero hcNe hWitness15)).2
        (by rw [div_eq_mul_inv, placeOrder_mul _ hcNe (inv_ne_zero hWitness15), placeOrder_inv]; omega))
      have heq : algebraMap L K c' • ω = algebraMap L K (c' / hOEq) • (algebraMap L K hOEq • ω) := by
        rw [smul_smul, ← map_mul, div_mul_cancel₀ _ hWitness15]
      rw [heq]
      exact smul_of_mem hq hreg
  exact hmem

end ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly
