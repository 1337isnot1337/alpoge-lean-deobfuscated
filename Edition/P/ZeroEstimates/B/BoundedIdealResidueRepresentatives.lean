/- Reading edition
Constructs representatives in a two-generator ideal for every residue vector modulo a
coprime modulus, with coordinate bounds controlled by the ideal norm.
-/

module
public import P.ZeroEstimates.W.WeightedDigitsAndTopResidues
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.DisjointSwapHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem exists_bounded_ideal_representatives {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.totalLift, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ rep : ResidueVector D N₀ → 𝓞 L, ∀ r, rep r ∈ Ideal.span {G.totalLift, (G.S : 𝓞 L)} ∧ coordReduce b N₀ (rep r) = r ∧
      (maxCoordAbs b (rep r) : ℝ) ≤ c * A * N₀ := by
  classical
  set 𝔞 : Ideal (𝓞 L) := Ideal.span {G.totalLift, (G.S : 𝓞 L)} with hIdealADef
  set 𝔫 : Ideal (𝓞 L) := Ideal.span {((N₀ : ℕ) : 𝓞 L)} with hNDef3
  have hd : Fintype.card D ≠ 0 := by
    haveI := b.index_nonempty
    exact Fintype.card_ne_zero
  have hN0NeZero : ((N₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₀)
  have hSCastNeZero : ((G.S : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
  have hSCastMemIdeal : ((G.S : ℕ) : 𝓞 L) ∈ 𝔞 := Ideal.subset_span (by simp)
  have hANeBot : 𝔞 ≠ ⊥ := fun h => hSCastNeZero ((Submodule.eq_bot_iff _).1 h _ hSCastMemIdeal)
  have hNNeBot : 𝔫 ≠ ⊥ := by
    rw [hNDef3, Ne, Ideal.span_singleton_eq_bot]
    exact hN0NeZero
  have hProdNeBot : 𝔞 * 𝔫 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  have hcop : Nat.Coprime N₀ G.S := Nat.Coprime.pow_right _ hN₀
  have hBezoutEqOne : (N₀ : ℤ) * Nat.gcdA N₀ G.S + (G.S : ℤ) * Nat.gcdB N₀ G.S = 1 := by
    have h := Nat.gcd_eq_gcd_ab N₀ G.S
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have h1 : ((N₀ : ℕ) : 𝓞 L) * ((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L)
      + ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) = 1 := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 L)) hBezoutEqOne
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact h
  obtain ⟨x, hxa, hxd⟩ : ∃ x : ResidueVector D N₀ → 𝓞 L, (∀ r, x r ∈ 𝔞) ∧ ∀ r, lift2 b r - x r ∈ 𝔫 := by
    refine ⟨fun r => ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * lift2 b r, fun r => ?_, fun r => ?_⟩
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hSCastMemIdeal)
    · have he : lift2 b r - ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * lift2 b r
          = ((N₀ : ℕ) : 𝓞 L) * (((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L) * lift2 b r) := by
        linear_combination (-(lift2 b r)) * h1
      rw [he, hNDef3]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  obtain ⟨measurableRep, hRepMeasurable, hsize⟩ := G.law.exists_measurable_rep hProdNeBot
  have hAbsNormLe : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ≤ (A * N₀) ^ Fintype.card D := by
    rw [map_mul, hNDef3, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis b, Nat.cast_mul,
      Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hnorm (by positivity)
  have hAbsNormRootLe : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ A * N₀ := by
    calc (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D)
        ≤ ((A * N₀) ^ Fintype.card D) ^ ((1 : ℝ) / Fintype.card D) :=
          Real.rpow_le_rpow (by positivity) hAbsNormLe (by positivity)
      _ = A * N₀ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hd
  have hc : 0 ≤ c := le_trans zero_le_one G.law.one_le
  have hProdLeA : 𝔞 * 𝔫 ≤ 𝔞 := Ideal.mul_le_left
  have hProdLeN : 𝔞 * 𝔫 ≤ 𝔫 := Ideal.mul_le_right
  refine ⟨fun r => measurableRep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)), fun r => ⟨?_, ?_, ?_⟩⟩
  · have hy := (Ideal.Quotient.eq).1 (hRepMeasurable (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have h := Ideal.add_mem 𝔞 (hProdLeA hy) (hxa r)
    rwa [sub_add_cancel] at h
  · have hy := (Ideal.Quotient.eq).1 (hRepMeasurable (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have hmem := Ideal.sub_mem 𝔫 (hProdLeN hy) (hxd r)
    rw [sub_sub_sub_cancel_right] at hmem
    have hz := (coordReduce_eq_zero_iff b N₀ _).2 hmem
    calc coordReduce b N₀ (measurableRep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
        = coordReduce b N₀ ((measurableRep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)) - lift2 b r) + lift2 b r) := by
          rw [sub_add_cancel]
      _ = r := by rw [coordReduce_add, hz, coordReduce_integerLift, zero_add]
  · calc (maxCoordAbs b (measurableRep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r))) : ℝ)
        ≤ c * (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) := hsize _
      _ ≤ c * (A * N₀) := mul_le_mul_of_nonneg_left hAbsNormRootLe hc
      _ = c * A * N₀ := by ring

end ZeroEstimates.Field.DisjointSwapHelpers
