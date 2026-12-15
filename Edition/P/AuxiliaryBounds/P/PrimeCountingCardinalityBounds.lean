/- Reading edition
Bounds the number of primes above each rational prime by the degree, then estimates sizes
of prime families and index types by powers of the scale parameter T.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → RectangleRepresentation g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, SampleDomain → ResidueVector w.D (q α)} {V : ∀ α, SampleDomain → Θ α} {Ps : Finset (Place2 L)}
  {s : κ → Place2 L → ℝ}

theorem card_primesOver_le_finrank (Ps : Finset (Place2 L)) (P : Nat.Primes) (hP : Good L P) :
    (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcard : Nat.card (𝓞 L →+* algClosureZMod P) = Module.finrank ℚ L :=
    card_hom_algClosure_eq_finrank (L := L) (P : ℕ) hP
  haveI : Finite (𝓞 L →+* algClosureZMod P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  let F : (Ps.filter fun p => p.1.P = P) → (𝓞 L →+* algClosureZMod P) := fun x =>
    cast (congrArg (fun Q => 𝓞 L →+* algClosureZMod Q) (Finset.mem_filter.1 x.2).2) x.1.1.ι
  have hF : Function.Injective F := by
    rintro ⟨⟨⟨leftBase, leftEmbedding⟩, g1⟩, m1⟩ ⟨⟨⟨rightBase, ι2⟩, g2⟩, rightMultiplicity⟩ he
    have h1 : leftBase = P := (Finset.mem_filter.1 m1).2
    have h2 : rightBase = P := (Finset.mem_filter.1 rightMultiplicity).2
    subst h1
    subst h2
    have hι : leftEmbedding = ι2 := (cast_inj _).1 he
    subst hι
    rfl
  calc (Ps.filter fun p => p.1.P = P).card = Nat.card (Ps.filter fun p => p.1.P = P) :=
        (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (𝓞 L →+* algClosureZMod P) := Nat.card_le_card_of_injective F hF
    _ = Module.finrank ℚ L := hcard

theorem card_le_finrank_mul_bound (Ps : Finset (Place2 L)) (T : ℝ) (hTPos4 : 0 ≤ T) (hT : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ T) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * T := by
  classical
  have hForImagePrimes : ∀ P ∈ Ps.image (fun p : Place2 L => p.1.P),
      (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
    intro P hP
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 hP
    exact card_primesOver_le_finrank Ps p0.1.P p0.2
  have h1 := Finset.card_le_mul_card_image (f := fun p : Place2 L => p.1.P) Ps (Module.finrank ℚ L) hForImagePrimes
  have h2 : (Ps.image fun p : Place2 L => p.1.P).card ≤ ⌊T⌋₊ := by
    calc (Ps.image fun p : Place2 L => p.1.P).card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
          · intro P hP
            have hP' : P ∈ Ps.image (fun p : Place2 L => p.1.P) := hP
            obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hP'
            show ((p0.1.P : ℕ)) ∈ Finset.Icc 1 ⌊T⌋₊
            exact Finset.mem_Icc.2 ⟨p0.1.P.2.one_lt.le, Nat.le_floor (hT p0 hp0)⟩
          · intro a _ b _ hab
            exact Subtype.ext hab
      _ = ⌊T⌋₊ := by simp
  have h3 : ((Ps.image fun p : Place2 L => p.1.P).card : ℝ) ≤ T :=
    (Nat.cast_le.2 h2).trans (Nat.floor_le hTPos4)
  calc (Ps.card : ℝ) ≤ ((Module.finrank ℚ L * (Ps.image fun p : Place2 L => p.1.P).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = Module.finrank ℚ L * ((Ps.image fun p : Place2 L => p.1.P).card : ℝ) := by push_cast; ring
    _ ≤ Module.finrank ℚ L * T := by gcongr

theorem SphereCapInput.prime_le_T (h : SphereCapInput w c sc g σ iA tA S q X V Ps s) : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T := by
  intro p hp
  obtain ⟨-, -, hPrimeBound, -⟩ := h.primeDivisors p hp
  have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  haveI : Nonempty w.D := w.b.index_nonempty
  exact (le_self_pow₀ h1 Fintype.card_ne_zero).trans hPrimeBound

theorem SphereCapInput.card_le_finrank_mul_T (h : SphereCapInput w c sc g σ iA tA S q X V Ps s) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * sc.T := by
  exact card_le_finrank_mul_bound Ps sc.T ((Nat.cast_nonneg _).trans h.card) h.prime_le_T

theorem card_indexType_eq (κ : Type) [Fintype κ] (Ps : Finset (Place2 L)) (n : ℕ) :
    Fintype.card (CopyIndex2 κ Ps n) = Fintype.card κ + Ps.card * (Fintype.card κ * (2 * n + 1)) := by
  simp only [CopyIndex2, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

theorem SphereCapInput.card_indexType_le_T_pow_four (h : SphereCapInput w c sc g σ iA tA S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Fintype.card (CopyIndex2 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTPos4 : (0 : ℝ) ≤ sc.T := zero_le_one.trans hOneLeT5
  have hPowDvdPow : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hFinrankLe8 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4]; norm_num
    have hPowerLowerBound : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ hPowDvdPow hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have hFinrankLarge : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have hTenPowNineLe : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) hFinrankLarge 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hTenPowNineLe hPowDvdPow
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  rw [card_indexType_eq]
  push_cast
  have hk := h.card
  have hCardKappaNonneg : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hm' : (Ps.card : ℝ) ≤ sc.T / 100 * sc.T := h.card_le_finrank_mul_T.trans (mul_le_mul_of_nonneg_right hFinrankLe8 hTPos4)
  have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hA : (Fintype.card κ : ℝ) * (2 * sc.n + 1) ≤ sc.T * (2 * sc.T + 1) :=
    mul_le_mul hk (by linarith) (by positivity) hTPos4
  have hB : (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * sc.n + 1)) ≤
      (sc.T / 100 * sc.T) * (sc.T * (2 * sc.T + 1)) :=
    mul_le_mul hm' hA (by positivity) (by positivity)
  have hTenLeT : (10 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTenMulTCubeLe : 10 * sc.T ^ 3 ≤ sc.T ^ 4 := by
    have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hTenLeT (by positivity)
  have hTenMulTLe : 10 * sc.T ≤ sc.T ^ 4 := by
    have hTLeCube : sc.T ≤ sc.T ^ 3 := le_self_pow₀ hOneLeT5 (by norm_num)
    linarith
  nlinarith

theorem SphereCapInput.finrank_mul_card_le_T_pow_five (h : SphereCapInput w c sc g σ iA tA S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Module.finrank ℚ L : ℝ) * Fintype.card (CopyIndex2 κ Ps sc.n) ≤ sc.T ^ 5 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTPos4 : (0 : ℝ) ≤ sc.T := zero_le_one.trans hOneLeT5
  have hPowDvdPow : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hFinrankLe8 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4]; norm_num
    have hPowerLowerBound : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ hPowDvdPow hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have hFinrankLarge : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have hTenPowNineLe : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) hFinrankLarge 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hTenPowNineLe hPowDvdPow
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  have hN := h.card_indexType_le_T_pow_four hT hd hn
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card (CopyIndex2 κ Ps sc.n) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
  calc (Module.finrank ℚ L : ℝ) * Fintype.card (CopyIndex2 κ Ps sc.n) ≤ (sc.T / 100) * (sc.T ^ 4 / 2) :=
        mul_le_mul hFinrankLe8 hN hCardNonneg (by positivity)
    _ = sc.T ^ 5 / 200 := by ring
    _ ≤ sc.T ^ 5 := by linarith

end ZeroEstimates.Field.Quantitative2.LowerBound
