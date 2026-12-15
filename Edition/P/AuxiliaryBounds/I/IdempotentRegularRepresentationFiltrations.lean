/- Reading edition
Studies scalar multiplication through the regular representation matrix over a basis,
proving congruence, zero and multiplicativity rules, and relating growth rates of
Frobenius lifts under approximate idempotents to residue degree times a growth rate.
-/

module
public import P.AuxiliaryBounds.R.ResidueLiftOfSubobjectsViaIdempotents
public import P.AuxiliaryBounds.E.EmbeddingBlockDimensionTransfer
public import P.AuxiliaryBounds.R.ReductionOfSubobjectsModuloPrimes
public import P.AuxiliaryBounds.S.ScalarStableSubobjectDescent
public import P.ZeroEstimates.I.IdempotentSplittingDistributivity
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
public import P.Auxiliary.S.ShiftedLatticeJoinUnitLemmas
public import P.Auxiliary.T.TwistedRelativeRankIdentities
public import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field.IdempotentSplitting
open AuxiliaryTheory ZeroEstimates.Field

section Closed
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)

theorem reg_smul_entries_dvd_of_sub_mem_span {κ : Type} [Fintype κ] [DecidableEq κ] {P N : ℕ} {a b : O}
    (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ reg2 ω (a • (1 : Matrix κ κ O)) k i - reg2 ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [reg2, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem regSmul_zero_eq_bot {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)) :
    regSmul T ω (0 : O) S = ⊥ := by
  have e : reg2 ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [reg2]
  simp only [regSmul, regMap, e, SubmoduleModel.Sub.map_zero2]

theorem regSmul_regSmul_eq_mul {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    regSmul T ω a (regSmul T ω b S) = regSmul T ω (a * b) S := by
  classical
  have e : reg2 ω (a • (1 : Matrix κ κ O)) * reg2 ω (b • (1 : Matrix κ κ O)) =
      reg2 ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← reg_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [regSmul, regMap, SubmoduleModel.Sub.map_map2, e]

theorem padicValInt_prime_pow_self (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem regSmul_le_of_mul_idempotent_mem_span {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.isPadicScaling P)
    {η : ℕ → O} {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hWitness : IsIdempotentFamily2 T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    regSmul T ω a (v κ) ≤ T.scale2 N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ regSmul T ω (η N) (T.o.pow (κ × D)) ⊔ T.scale2 N (T.o.pow (κ × D)) := by
    rw [← ((hWitness κ).2 N)]; exact le_sup_left
  refine (SubmoduleModel.Sub.map_mono2 _ h1).trans ?_
  rw [SubmoduleModel.Sub.map_sup2]
  change regSmul T ω a (regSmul T ω (η N) (T.o.pow (κ × D))) ⊔ _ ≤ _
  rw [regSmul_regSmul_eq_mul]
  refine sup_le ?_ (ClosedSubmoduleTheory.map_shifted_unit_le (T := T) (N : ℝ) (reg2 ω (a • (1 : Matrix κ κ O))))
  have h2 := EvaluationDefects.map_le_sup_of_entrywise_dvd_sub (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := reg2 ω ((a * η N) • (1 : Matrix κ κ O))) (t' := reg2 ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => reg_smul_entries_dvd_of_sub_mem_span ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padicValInt_prime_pow_self] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := regSmul_zero_eq_bot T ω (T.o.pow (κ × D))
  simp only [regSmul, regMap] at h3
  rw [h3]
  exact bot_le

theorem rel_map_reg_eq_rel_regMap_inf [IsDedekindDomain O] {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O}
    (hε : IsApproxIdempotentSeq P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hValEq14 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal O), ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u)
    (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u') {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] (t : Matrix κ' κ O) (B : T.Sub (κ × D)) (hB : B ∈ T.C (κ × D)) (hBs : IsScalarInvariant T ω B)
    (hBLe12 : B ≤ T.o.pow (κ × D)) :
    T.rel (B.map (reg2 ω (ε 1 • t))) (T.scale2 1 (T.o.pow (κ' × D))) =
      T.rel (regMap T ω t (B ⊓ u κ)) (T.scale2 1 (u κ')) := by
  classical
  have hε' : IsApproxIdempotentSeq (P : ℕ) (fun N => 1 - ε N) := by
    intro N
    refine ⟨?_, ?_⟩
    · convert (hε N).1 using 1; ring
    · convert neg_mem (hε N).2 using 1; ring
  have hOneNotMem : (1 : O) ∉ 𝔓 := fun h1 => (inferInstance : 𝔓.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have he1 : ε 1 - 1 ∈ 𝔓 := by simpa using hkAux4 1
  have hEpsilonOneNotMem : ε 1 ∉ 𝔓 := fun hm => hOneNotMem (by have := 𝔓.sub_mem hm he1; rwa [sub_sub_cancel] at this)
  have hEpsilonOneNeZero : ε 1 ≠ 0 := fun h0 => hEpsilonOneNotMem (h0 ▸ 𝔓.zero_mem)
  have hValEpsilonOneZero : val (ε 1) = 0 := by
    by_contra hWitness
    exact hEpsilonOneNotMem (by simpa using (hValEq14 _ hEpsilonOneNeZero 1).2 (Nat.one_le_iff_ne_zero.2 hWitness))
  have hAtKappa := idempotentFamily_sat_and_invariant T ω hT hε hu (κ := κ)
  have hvp := idempotentFamily_sat_and_invariant T ω hT hε hu (κ := κ')
  have hcompl := idempotentFamily_sup_inf_compl T ω hT hε hu hu' (κ := κ')
  have hInfMem : B ⊓ u κ ∈ T.C (κ × D) := Sublattice.inf_mem hB hAtKappa.1.1
  have hs : regSmul T ω (ε 1) (B ⊓ u κ) = B ⊓ u κ := by
    rw [regSmul_eq_tensorPow_val_on_factor T ω hT hε 𝔓 val hValEq14 hP hkAux4 hε0 hu (B ⊓ u κ) hInfMem (scalarStable_inf hBs hAtKappa.2) 0
      (by rw [neg_zero, Closed2.shift_zero hAtKappa.1.1]; exact inf_le_right) (ε 1) hEpsilonOneNeZero, hValEpsilonOneZero, Nat.cast_zero,
      Closed2.shift_zero hInfMem]
  have hX1 : (B ⊓ u κ).map (reg2 ω (ε 1 • t)) = regMap T ω t (B ⊓ u κ) := by
    have e1 : ε 1 • t = t * (ε 1 • (1 : Matrix κ κ O)) := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [e1, reg_mul, ← SubmoduleModel.Sub.map_map2]
    change regMap T ω t (regSmul T ω (ε 1) (B ⊓ u κ)) = _
    rw [hs]
  have hImageLeUPrimeIndex : regMap T ω t (B ⊓ u κ) ≤ u κ' :=
    (SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (regMap_idempotentFamily_le T ω hT hε hu t)
  have hMappedInfLeUPrime : (B ⊓ u' κ).map (reg2 ω (ε 1 • t)) ≤ u' κ' :=
    (SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (regMap_idempotentFamily_le T ω hT hε' hu' (ε 1 • t))
  have hMappedInfLeTensor : (B ⊓ u' κ).map (reg2 ω (ε 1 • t)) ≤ T.scale2 1 (T.o.pow (κ' × D)) := by
    have e2 : ε 1 • t = (ε 1 • (1 : Matrix κ' κ' O)) * t := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [e2, reg_mul, ← SubmoduleModel.Sub.map_map2]
    refine (SubmoduleModel.Sub.map_mono2 _ ((SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans
      (regMap_idempotentFamily_le T ω hT hε' hu' t))).trans ?_
    have hEpsilonProductMem : ε 1 * (1 - ε 1) ∈ Ideal.span {((P : ℕ) : O) ^ 1} := by
      convert neg_mem (hε 1).1 using 1; ring
    have := regSmul_le_of_mul_idempotent_mem_span T ω (κ := κ') hT hu' (ε 1) 1 hEpsilonProductMem
    rw [Nat.cast_one] at this
    exact this
  have hX : B.map (reg2 ω (ε 1 • t)) = regMap T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (reg2 ω (ε 1 • t)) := by
    conv_lhs => rw [eq_sup_inf_complementary_projections T ω hT hε hu hu' B hB hBs hBLe12]
    rw [SubmoduleModel.Sub.map_sup2, hX1]
  have hMappedBMem : B.map (reg2 ω (ε 1 • t)) ∈ T.C (κ' × D) := T.mapMem _ B hB
  have hXs : IsScalarInvariant T ω (B.map (reg2 ω (ε 1 • t))) := scalarStable_matrixMap (ε 1 • t) hBs
  have hMappedBLePow : B.map (reg2 ω (ε 1 • t)) ≤ T.o.pow (κ' × D) :=
    (SubmoduleModel.Sub.map_mono2 _ hBLe12).trans (pow_map_int_matrix_le _)
  have hTensorMem : T.scale2 1 (T.o.pow (κ' × D)) ∈ T.C (κ' × D) := T.tensorPow_mem 1 _ Closed2.base_pow_mem_closed
  have hPs : IsScalarInvariant T ω (T.scale2 1 (T.o.pow (κ' × D))) := fun a =>
    ClosedSubmoduleTheory.map_shifted_unit_le (T := T) 1 _
  have hTensorLePow : T.scale2 1 (T.o.pow (κ' × D)) ≤ T.o.pow (κ' × D) := T.pow_le_pow_of_le 1 zero_le_one _ Closed2.base_pow_mem_closed
  have hm1 : (regMap T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (reg2 ω (ε 1 • t))) ⊓ u κ' = regMap T ω t (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ hImageLeUPrimeIndex]
    have e : (B ⊓ u' κ).map (reg2 ω (ε 1 • t)) ⊓ u κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans hMappedInfLeUPrime)
    rw [e, sup_bot_eq]
  have hSupInfEq : (regMap T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (reg2 ω (ε 1 • t))) ⊓ u' κ' =
      (B ⊓ u' κ).map (reg2 ω (ε 1 • t)) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hMappedInfLeUPrime]
    have e : regMap T ω t (B ⊓ u κ) ⊓ u' κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans hImageLeUPrimeIndex) inf_le_right
    rw [e, sup_bot_eq]
  have hp1 : T.scale2 1 (T.o.pow (κ' × D)) ⊓ u κ' = T.scale2 1 (u κ') := by
    rw [inf_comm]; exact hvp.1.2.2 1 zero_le_one
  have hRelZero : T.rel ((B ⊓ u' κ).map (reg2 ω (ε 1 • t))) (T.scale2 1 (T.o.pow (κ' × D)) ⊓ u' κ') = 0 := by
    have hle : (B ⊓ u' κ).map (reg2 ω (ε 1 • t)) ≤ T.scale2 1 (T.o.pow (κ' × D)) ⊓ u' κ' := le_inf hMappedInfLeTensor hMappedInfLeUPrime
    rw [MeasuredSystem2.rel_eq_of_inf_eq _ (show (B ⊓ u' κ).map (reg2 ω (ε 1 • t)) ⊓ (T.scale2 1 (T.o.pow (κ' × D)) ⊓ u' κ') =
      (B ⊓ u' κ).map (reg2 ω (ε 1 • t)) ⊓ (B ⊓ u' κ).map (reg2 ω (ε 1 • t)) by rw [inf_idem, inf_eq_left.2 hle]),
      MeasuredSystem2.rel_self]
  rw [rel_eq_add_inf_idempotent T ω hT hε hu hu' _ _ hMappedBMem hXs hMappedBLePow hTensorMem hPs hTensorLePow, hX, hm1, hSupInfEq, hp1, hRelZero, add_zero]

end Closed

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : Place2 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (placeData : ScalarStableDescent (h.A.pl p.1.P).T h.ω p.1.P p.1.kernelIdeal2 u f)

theorem growthRate_frobeniusLift_eq_degree_mul (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.growthRate ((h.A.placeImage p.1.P (h.e κ S)).map (reg2 h.ω (ε 1 • t))) =
      (f : ℝ) * placeData.T'.growthRate (placeData.iso κ' (((placeData.iso κ).symm (h.liftSub p placeData S)).map t)) := by
  classical
  haveI : p.1.kernelIdeal2.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.isPadicScaling p.1.P := h.isPadicScaling_place p.1.P
  have hExtension := Ext.j_lift_sub_eq_of_idempotents h p placeData ε hε hkAux4 hε0 hu hu' hcard S
  have hPure := (h.A.pure2 p.1.P (h.e κ S)).1
  have hBs := h.scalarStable_frobeniusLift p.1.P S
  have hScaledMapEq : (f : ℝ) * placeData.T'.growthRate (placeData.iso κ' (((placeData.iso κ).symm (h.liftSub p placeData S)).map t)) =
      ((h.A.pl p.1.P).T.rel (regMap (h.A.pl p.1.P).T h.ω t (h.A.placeImage p.1.P (h.e κ S) ⊓ u κ))
        ((h.A.pl p.1.P).T.scale2 1 (u κ'))).toReal := by
    rw [Closed2.growthRate, ← hExtension, ← placeData.mapActLeft, ← placeData.embed_eq κ', ← placeData.map_pow3 1 (placeData.T'.o.pow κ') Closed2.base_pow_mem_closed, placeData.mapInter,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [hScaledMapEq, Closed2.growthRate]
  congr 1
  exact rel_map_reg_eq_rel_regMap_inf (h.A.pl p.1.P).T h.ω hT hε p.1.kernelIdeal2 placeData.val placeData.basePlace placeData.proj4 hkAux4 hε0 hu hu' t _
    hPure.1 hBs hPure.2.1

end ZeroEstimates.Field.IdempotentSplitting
