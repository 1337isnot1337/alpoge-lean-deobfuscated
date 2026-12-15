/- Reading edition
Computes the growth rate of each component of an idempotent family as the residue degree
times the index cardinality under p-adic scaling and determinant distance hypotheses.
-/

module
public import P.ZeroEstimates.S.SplittingSublatticeScaling
public import P.ZeroEstimates.I.IdempotentFamilySplittingProperties
public import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems
public import P.ZeroEstimates.R.RegularScalarMatrixDeterminant
public import P.ZeroEstimates.N.NormValuationAtSinglePrime

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem growthRate_idempotentFamily_eq [IsDedekindDomain O] {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hValEq14 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal O), ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (hDetNonzero2 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ))
    (κ : Type) [Fintype κ] : T.growthRate (u κ) = f * Fintype.card κ := by
  classical
  haveI := Module.Free.of_basis ω
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hε' : IsApproxIdempotentSeq P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]; exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]; exact (Ideal.neg_mem_iff _).2 h2
  obtain ⟨u', hu'⟩ := exists_idempotentFamily T ω hT hε'
  have hP0 : ((P : ℕ) : O) ≠ 0 := by
    have e : ((P : ℕ) : O) = ((P : ℕ) : ℤ) • (1 : O) := by rw [zsmul_eq_mul, mul_one]; norm_cast
    rw [e]
    exact smul_ne_zero (by exact_mod_cast P.2.ne_zero) one_ne_zero
  have hP1 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (hValEq14 _ hP0 1).2 (by rw [hP])
    rwa [pow_one] at h
  have hP2 : ((P : ℕ) : O) ∉ 𝔓 ^ 2 := fun h => by
    have := (hValEq14 _ hP0 2).1 h
    omega
  set a : O := ε 2 * ((P : ℕ) : O) + (1 - ε 2) with hAEq6
  have hε2 : ε 2 - 1 ∈ 𝔓 := Ideal.pow_le_self two_ne_zero (hkAux4 2)
  have haMem : a ∈ 𝔓 := by
    have e : a = ε 2 * ((P : ℕ) : O) - (ε 2 - 1) := by rw [hAEq6]; ring
    rw [e]
    exact 𝔓.sub_mem (𝔓.mul_mem_left _ hP1) hε2
  have haNotMemSq : a ∉ 𝔓 ^ 2 := fun h => by
    have e : ((P : ℕ) : O) = a - (ε 2 - 1) * (((P : ℕ) : O) - 1) := by rw [hAEq6]; ring
    exact hP2 (e ▸ (𝔓 ^ 2).sub_mem h ((𝔓 ^ 2).mul_mem_right _ (hkAux4 2)))
  have ha' : ∀ ideal2 : Ideal O, ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → a ∉ ideal2 := by
    intro ideal2 hIdealPrime hP' hPowNe h
    have h2 : ε 2 ∈ ideal2 := Ideal.pow_le_self two_ne_zero (hε0 2 ideal2 hIdealPrime hP' hPowNe)
    have e : (1 : O) = a - ε 2 * (((P : ℕ) : O) - 1) := by rw [hAEq6]; ring
    exact hIdealPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ ideal2.sub_mem h (ideal2.mul_mem_right _ h2)))
  have ha0 : a ≠ 0 := fun h => haNotMemSq (h ▸ (𝔓 ^ 2).zero_mem)
  have hva : val a = 1 := by
    have h1 : 1 ≤ val a := (hValEq14 a ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val a := fun h => haNotMemSq ((hValEq14 a ha0 2).2 h)
    omega
  have hmem : u κ ∈ T.C (κ × D) := (hu κ).1
  have huMem : u' κ ∈ T.C (κ × D) := (hu' κ).1
  have hpu := idempotentFamily_sat_and_invariant T ω hT hε hu (κ := κ)
  have hKappaAux5 := idempotentFamily_sat_and_invariant T ω hT hε' hu' (κ := κ)
  have hA : regSmul T ω a (u κ) = T.scale2 1 (u κ) := by
    have h := regSmul_eq_tensorPow_val_on_factor T ω hT hε 𝔓 val hValEq14 hP hkAux4 hε0 hu (u κ) hmem hpu.2 0
      (le_of_eq (by rw [neg_zero, Closed2.shift_zero hmem])) a ha0
    rw [h, hva, Nat.cast_one]
  have hB : regSmul T ω a (u' κ) = u' κ :=
    regSmul_eq_self_on_compl_factor T ω hT hε 𝔓 hkAux4 hε0 hu' (u' κ) huMem hKappaAux5.2 0
      (le_of_eq (by rw [neg_zero, Closed2.shift_zero huMem])) a ha'
  obtain ⟨hsup, hinf⟩ := idempotentFamily_sup_inf_compl T ω hT hε hu hu' (κ := κ)
  have hPowLe : T.scale2 1 (u κ) ≤ u κ := T.pow_le_pow_of_le 1 zero_le_one _ hmem
  have hao : (T.o.pow (κ × D)).map (reg2 ω (a • (1 : Matrix κ κ O))) = T.scale2 1 (u κ) ⊔ u' κ := by
    rw [← hsup, SubmoduleModel.Sub.map_sup2]
    exact congrArg₂ (· ⊔ ·) hA hB
  have hInfEq : u κ ⊓ (T.scale2 1 (u κ) ⊔ u' κ) = T.scale2 1 (u κ) := by
    rw [inf_comm, sup_inf_assoc_of_le _ hPowLe, inf_comm, hinf, sup_bot_eq]
  have hRelEq : T.rel (u κ) (T.scale2 1 (T.o.pow (κ × D))) = T.rel (u κ) (T.scale2 1 (u κ) ⊔ u' κ) :=
    MeasuredSystem2.rel_eq_of_inf_eq _ ((hpu.1.2.2 1 zero_le_one).trans hInfEq.symm)
  have hRelTopEq : T.rel (T.o.pow (κ × D)) (T.scale2 1 (u κ) ⊔ u' κ) = T.rel (u κ) (T.scale2 1 (u κ) ⊔ u' κ) := by
    have e : T.o.pow (κ × D) = u κ ⊔ (T.scale2 1 (u κ) ⊔ u' κ) := by
      rw [← sup_assoc, sup_eq_left.2 hPowLe, hsup]
    rw [e, MeasuredSystem2.rel_sup_left]
  have hPadicAux := NormValuation.padicValInt_norm_eq_residue_degree ω P 𝔓 f hcard a haMem haNotMemSq ha'
  have hN : Algebra.norm ℤ a ≠ 0 := fun h => by rw [h, padicValInt.zero] at hPadicAux; omega
  have hd := NormValuation.det_reg_smul_one ω (κ := κ) a
  have hDetNe : (reg2 ω (a • (1 : Matrix κ κ O))).det ≠ 0 := by rw [hd]; exact pow_ne_zero _ hN
  have hPadicVal : padicValInt P (reg2 ω (a • (1 : Matrix κ κ O))).det = Fintype.card κ * f := by
    rw [hd, padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [padicValInt] at hPadicAux
    rw [hPadicAux]
  have key := hDetNonzero2 (reg2 ω (a • (1 : Matrix κ κ O))) hDetNe
  rw [hao, hRelTopEq, hPadicVal] at key
  unfold Closed2.growthRate
  rw [hRelEq, key, ENNReal.toReal_natCast]
  push_cast
  ring

end ZeroEstimates.Field
