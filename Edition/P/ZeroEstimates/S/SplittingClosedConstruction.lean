/- Reading edition
Constructs the induced closed system on a direct splitting sublattice, verifies stability
and scaling commutation under ring matrix operations, and proves existence of a direct
splitting from a prime-ideal idempotent family.
-/

module
public import P.ZeroEstimates.S.SplittingSublatticeAxioms
public import P.ZeroEstimates.C.ClosednessAndTruncatedLimits
public import P.ZeroEstimates.S.SplittingSublatticeTruncatedLimits
public import P.ZeroEstimates.S.SplittingSublatticeBlockSumClosure
public import P.ZeroEstimates.R.RegularScalarActionAsValuationScale
public import P.ZeroEstimates.I.IdempotentFamilyGrowthRate

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace SplittingSublattice
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ}

def splittingClosed (hf : 0 < f) (actionData2 : ScalarInvariantTransfer T ω f) (B : DirectSplitting T ω f) : Closed2 where
  toStrictMeasuredSystem := actionData2.Q
  o := actionData2.unitSubmodule2 B
  L := finiteRelSublattice actionData2 B
  base_mem_closed := pow_mem_finiteRelSublattice
  fin := rel_origin_pow_ne_top hf
  inf_comap_int_mem := inf_comap_mem_finiteRelSublattice
  map3 := map_sup_mem_finiteRelSublattice
  map_mem' t s h := by classical exact map_and_comap_mem_finiteRelSublattice t s h
  isClosed2 := blockSum_mem_finiteRelSublattice
  closed A A' hA h := mem_finiteSublattice_of_tendsto_rel hf A A' hA h
  shift := shiftOrderIso actionData2 B
  shift_add s t κ _ A := imageShift_add s t κ A
  shift5 s κ _ A A' := rel_imageShift hf s κ A A'
  shift_closed s κ _ hs := origin_pow_le_and_rel_imageShift hf s κ hs
  shift_mul s {ι κ} _ _ t A A' := by
    change tensorPowShift actionData2 (-s) (A.1.map t ⊔ A'.1) = (tensorPowShift actionData2 (-s) A.1).map t ⊔ tensorPowShift actionData2 (-s) A'.1
    rw [scale_sup _ (map_mem_closedSupported t _ A.2.1) A'.2.1, scale_map2 _ t A.2.1]
  mul2 s {ι κ} _ _ t A A' := by
    change tensorPowShift actionData2 (-s) (A.1 ⊓ A'.1.comap2 t) = tensorPowShift actionData2 (-s) A.1 ⊓ (tensorPowShift actionData2 (-s) A'.1).comap2 t
    exact scale_inf_comap _ t A.2.1 A'.2.1
  restrict3 r {ι κ} _ _ _ t s h A := by
    classical
    exact ⟨scale_map2 _ t A.2.1, scale_comap_of_mul_eq_one _ h A.2.1⟩
  prod2 r {ι κ} _ _ A A' := by
    change tensorPowShift actionData2 (-r) (A.1.blockSum A'.1) = (tensorPowShift actionData2 (-r) A.1).blockSum (tensorPowShift actionData2 (-r) A'.1)
    exact scale_blockSum _ A.2.1 A'.2.1
  C := supportedSublattice actionData2 B
  closure3 := finiteRel_le_closedSupported
  bot_mem' _ _ := bot_mem_closedSupported
  mapMem := map_mem_closedSupported
  inf_comap := inf_comap_mem_closedSupported
  sumMem := blockSum_mem_splittingSublattice
  scale2 r := fun A => tensorPowShift actionData2 r A
  tensorPow_mem r := fun S hS => scale_mem_supportedSublattice hS r
  tensorPowEqShift t := fun A => by
    change tensorPowShift actionData2 t A.1 = tensorPowShift actionData2 (-(-t)) A.1
    rw [neg_neg]
  pow_le_pow_of_le t ht := fun S hS => scale_le_self_of_nonneg t ht S hS
  tensorPow_limit_sup_shiftedBase t φ := fun S hS => scale_sup_scale_origin_pow t φ S hS
  supShiftedOriginMem φ := fun S hS => sup_scale_origin_pow_mem_finiteRel φ S hS
  rel_span_sup_level_pow := rel_eq_iSup_trunc_sup_scale hf
  limit S hS h := exists_proj_limit_of_trunc_eq hf S hS h
  tails := tendsto_rel_scale_origin_zero hf

variable {actionData2 : ScalarInvariantTransfer T ω f} {B : DirectSplitting T ω f} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem J_iso_map_eq_regMap (t : Matrix κ' κ O) (S : actionData2.Q.toSubmoduleModel.Sub κ) :
    actionData2.J κ' (actionData2.iso κ' (((actionData2.iso κ).symm S).map t)) = regMap T ω t (actionData2.J κ S) := by
  have h := actionData2.mapActLeft t ((actionData2.iso κ).symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem J_iso_comap_eq_regComap (t : Matrix κ' κ O) (S : actionData2.Q.toSubmoduleModel.Sub κ') :
    actionData2.J κ (actionData2.iso κ (((actionData2.iso κ').symm S).comap2 t)) = regComap T ω t (actionData2.J κ' S) := by
  have h := actionData2.invMap t ((actionData2.iso κ').symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem iso_map_mem_closedSupported (t : Matrix κ' κ O) : ∀ S ∈ supportedSublattice actionData2 B κ, actionData2.iso κ' (((actionData2.iso κ).symm S).map t) ∈ supportedSublattice actionData2 B κ' := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [J_iso_map_eq_regMap]
  exacts [T.mapMem _ _ hS.1, DirectSplitting.Support2.map25 B hS.2 t]

theorem inf_iso_comap_mem_closedSupported (t : Matrix κ' κ O) : ∀ S ∈ supportedSublattice actionData2 B κ, ∀ S' ∈ supportedSublattice actionData2 B κ',
    S ⊓ actionData2.iso κ (((actionData2.iso κ').symm S').comap2 t) ∈ supportedSublattice actionData2 B κ := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [actionData2.J_inf, J_iso_comap_eq_regComap]
  exacts [T.inf_comap _ _ hS.1 _ hS'.1, DirectSplitting.Support2.mono B hS.2 inf_le_left]

theorem scale_iso_map (r : ℝ) (t : Matrix κ' κ O) {S : actionData2.Q.toSubmoduleModel.Sub κ} (hS : S ∈ supportedSublattice actionData2 B κ) :
    tensorPowShift actionData2 r (actionData2.iso κ' (((actionData2.iso κ).symm S).map t)) = actionData2.iso κ' (((actionData2.iso κ).symm (tensorPowShift actionData2 r S)).map t) := by
  apply (actionData2.J κ').injective
  rw [embed_scale_eq_tensorPow (iso_map_mem_closedSupported t S hS), J_iso_map_eq_regMap, J_iso_map_eq_regMap, embed_scale_eq_tensorPow hS]
  exact Closed2.shift_map _ _ hS.1

theorem scale_inf_iso_comap (r : ℝ) (t : Matrix κ' κ O) {S : actionData2.Q.toSubmoduleModel.Sub κ} (hS : S ∈ supportedSublattice actionData2 B κ)
    {S' : actionData2.Q.toSubmoduleModel.Sub κ'} (hS' : S' ∈ supportedSublattice actionData2 B κ') :
    tensorPowShift actionData2 r (S ⊓ actionData2.iso κ (((actionData2.iso κ').symm S').comap2 t)) =
      tensorPowShift actionData2 r S ⊓ actionData2.iso κ (((actionData2.iso κ').symm (tensorPowShift actionData2 r S')).comap2 t) := by
  apply (actionData2.J κ).injective
  rw [embed_scale_eq_tensorPow (inf_iso_comap_mem_closedSupported t S hS S' hS'), actionData2.J_inf, actionData2.J_inf, J_iso_comap_eq_regComap, J_iso_comap_eq_regComap, embed_scale_eq_tensorPow hS, embed_scale_eq_tensorPow hS']
  exact Closed2.shift_inf_comap _ _ hS.1 hS'.1

theorem iso_map_pow_le_pow (t : Matrix κ' κ O) :
    actionData2.iso κ' (((actionData2.iso κ).symm ((actionData2.unitSubmodule2 B).pow κ)).map t) ≤ (actionData2.unitSubmodule2 B).pow κ' := by
  rw [← (actionData2.J κ').le_iff_le, J_iso_map_eq_regMap, J_origin_pow, J_origin_pow]
  exact B.op t

end SplittingSublattice

theorem exists_directSplitting_of_idempotent [IsDedekindDomain O] {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hValEq14 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal O), ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (hDetNonzero2 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ B : DirectSplitting T ω f, B.u = u := by
  classical
  have hε' : IsApproxIdempotentSeq P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem_iff.mpr h2
  obtain ⟨u', hu'⟩ := exists_idempotentFamily T ω hT hε'
  exact ⟨{ u := u, u' := u'
           pure := fun κ _ => (idempotentFamily_sat_and_invariant T ω hT hε hu).1
           pure' := fun κ _ => (idempotentFamily_sat_and_invariant T ω hT hε' hu').1
           bounded_images_form_sublattice := fun κ _ _ => (idempotentFamily_sat_and_invariant T ω hT hε hu).2
           uniformSpec := fun κ _ _ => (idempotentFamily_sat_and_invariant T ω hT hε' hu').2
           op := fun t => regMap_idempotentFamily_le T ω hT hε hu t
           sup := fun κ _ => (idempotentFamily_sup_inf_compl T ω hT hε hu hu').1
           inf := fun κ _ => (idempotentFamily_sup_inf_compl T ω hT hε hu hu').2
           rk := fun κ _ => growthRate_idempotentFamily_eq hT hε 𝔓 val hValEq14 hP hkAux4 hε0 hu f hf hcard hDetNonzero2 κ }, rfl⟩

end ZeroEstimates.Field
