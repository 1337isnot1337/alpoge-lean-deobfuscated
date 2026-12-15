/- Reading edition
Lifts subobjects to residue place data by meeting Frobenius lifts with idempotent‑cut
lattices, proving monotonicity, saturation with correct rank, and compatibility with
meets, comaps, block sums, maps, joins and group actions.
-/

module
public import P.AuxiliaryBounds.S.ScalarStableSubobjectDescent
public import P.AuxiliaryBounds.U.UniformizerNormAndFrobeniusRank
public import P.AuxiliaryBounds.L.LocalDefectOfScalarMatrices

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

variable (p : Place2 L) {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (placeData : ScalarStableDescent (h.A.pl p.1.P).T h.ω p.1.P p.1.kernelIdeal2 u f)

def liftSub {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : placeData.T'.Sub κ :=
  placeData.invJ ((h.A.placeImage p.1.P (h.e κ S)) ⊓ u κ)

theorem j_lift_sub_eq {ε : ℕ → 𝓞 L} (hε : IsApproxIdempotentSeq p.1.P ε) (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    placeData.J κ (h.liftSub p placeData S) = h.A.placeImage p.1.P (h.e κ S) ⊓ u κ :=
  placeData.J_descend (scalarStable_inf (h.scalarStable_frobeniusLift _ S) (idempotentFamily_sat_and_invariant _ _ (h.isPadicScaling_place _) hε hu).2)

theorem lift_sub_mem_closed {ε : ℕ → 𝓞 L} (hε : IsApproxIdempotentSeq p.1.P ε) (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) : h.liftSub p placeData S ∈ placeData.T'.C κ := by
  rw [placeData.mem_iff7, h.j_lift_sub_eq p placeData hε hu S]
  refine ⟨((h.A.pl p.1.P).T.C (κ × h.D)).inf_mem (h.A.pure2 _ _).1.1 (hu κ).1, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine ((h.A.pl p.1.P).T.rel_eq_zero_of_le ?_).symm
  calc h.A.placeImage p.1.P (h.e κ S) ⊓ u κ ≤ u κ := inf_le_right
    _ = (h.A.pl p.1.P).T.scale2 0 (u κ) := (Closed2.shift_zero (T := (h.A.pl p.1.P).T) (hu κ).1).symm
    _ ≤ (h.A.pl p.1.P).T.scale2 (-φ) (u κ) := Closed2.shift_antitone (T := (h.A.pl p.1.P).T) (by linarith) (hu κ).1

theorem j_lift_sub_eq_of_idempotents (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    placeData.J κ (h.liftSub p placeData S) = h.A.placeImage p.1.P (h.e κ S) ⊓ u κ := by
  classical
  exact h.j_lift_sub_eq p placeData hε hu S

theorem lift_sub_monotone (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] : Monotone (h.liftSub p placeData (κ := κ)) := by
  classical
  intro S S' hSLe
  apply (placeData.J κ).le_iff_le.1
  rw [h.j_lift_sub_eq p placeData hε hu, h.j_lift_sub_eq p placeData hε hu]
  exact inf_le_inf_right _ ((h.A.placeImage _).monotone (OrderHomClass.mono _ hSLe))

theorem lift_sub_saturated_rate_eq_dim (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    placeData.T'.isIntegralSaturated (h.liftSub p placeData S) ∧ placeData.T'.growthRate (h.liftSub p placeData S) = FiniteRankModel.size2 S := by
  classical
  have hT : (h.A.pl p.1.P).T.isPadicScaling p.1.P := h.isPadicScaling_place p.1.P
  have hm := h.lift_sub_mem_closed p placeData hε hu S
  have hIntSat : (h.A.pl p.1.P).T.isIntegralSaturated (u κ) := (idempotentFamily_sat_and_invariant (h.A.pl p.1.P).T h.ω hT hε hu).1
  have hB := (h.A.pure2 p.1.P (h.e κ S)).1
  have hIntSatInf : (h.A.pl p.1.P).T.isIntegralSaturated (h.A.placeImage p.1.P (h.e κ S) ⊓ u κ) := hB.inf2 hIntSat
  have hY : placeData.T'.isIntegralSaturated (h.liftSub p placeData S) := by
    refine ⟨hm, ?_, fun r hr => ?_⟩
    · apply (placeData.J κ).le_iff_le.1
      rw [h.j_lift_sub_eq p placeData hε hu, placeData.embed_eq]
      exact inf_le_right
    · apply (placeData.J κ).injective
      rw [placeData.J_inf2, placeData.map_pow3 r _ hm, placeData.map_pow3 r _ (Closed2.base_pow_mem_closed (T := placeData.T') (ι := κ)), placeData.embed_eq,
        h.j_lift_sub_eq p placeData hε hu, ← hIntSat.2.2 r hr, ← inf_assoc, inf_right_idem, hIntSatInf.2.2 r hr]
  refine ⟨hY, ?_⟩
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    have hsub : Subsingleton (𝓞 L ⧸ p.1.kernelIdeal2) := (Nat.card_eq_one_iff_unique.1 hcard).1
    have h1 : (1 : 𝓞 L) ∈ p.1.kernelIdeal2 := (Ideal.Quotient.subsingleton_iff.1 hsub) ▸ Submodule.mem_top
    change (1 : 𝓞 L) ∈ RingHom.ker p.1.ι at h1
    exact one_ne_zero ((map_one p.1.ι).symm.trans (RingHom.mem_ker.1 h1))
  have hlg : 0 ≤ FiniteRankModel.size2 S := by
    have := FiniteRankModel.dim_strictMono.monotone (bot_le : (⊥ : h.W.M.Sub κ) ≤ S)
    rwa [FiniteRankModel.dim_bot] at this
  have hrel := placeData.mapInter (h.liftSub p placeData S) (placeData.T'.scale2 1 (placeData.T'.o.pow κ))
  rw [h.j_lift_sub_eq p placeData hε hu, placeData.map_pow3 1 _ (Closed2.base_pow_mem_closed (T := placeData.T') (ι := κ)), placeData.embed_eq,
    UniformizerFrobenius.frobeniusLift_rel_eq_degree_mul_dim h p placeData ε hε hkAux4 hε0 hu hu' hcard S,
    ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast] at hrel
  have hfNeZero : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf
  have hY' := (ENNReal.mul_right_inj hfNeZero (ENNReal.natCast_ne_top f)).1 hrel
  show (placeData.T'.rel (h.liftSub p placeData S) (placeData.T'.scale2 1 (placeData.T'.o.pow κ))).toReal = FiniteRankModel.size2 S
  rw [← hY', ENNReal.toReal_ofReal hlg]

theorem lift_sub_inf_comap (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ)
    (S' : h.W.M.Sub κ') :
    h.liftSub p placeData (S ⊓ S'.comap2 (toF t)) =
      h.liftSub p placeData S ⊓ placeData.iso κ (((placeData.iso κ').symm (h.liftSub p placeData S')).comap2 t) := by
  classical
  apply (placeData.J κ).injective
  rw [placeData.J_inf2, placeData.invMap, h.j_lift_sub_eq p placeData hε hu, h.j_lift_sub_eq p placeData hε hu, h.j_lift_sub_eq p placeData hε hu,
    map_inf, h.e_comap_toF, h.A.frobeniusLift_comap]
  unfold regComap
  rw [SubmoduleModel.Sub.comap_inf2]
  have huc : u κ ≤ (u κ').comap2 (reg2 h.ω t) :=
    SubmoduleModel.Sub.map_le_iff_le_comap2.1 (regMap_idempotentFamily_le _ _ (h.isPadicScaling_place _) hε hu t)
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans huc)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))

theorem lift_sub_block_sum (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.liftSub p placeData (S.blockSum S' : h.W.M.Sub (κ ⊕ κ')) = (h.liftSub p placeData S).blockSum (h.liftSub p placeData S') := by
  classical
  have htop : h.liftSub p placeData (⊤ : h.W.M.Sub (κ ⊕ κ')) = placeData.T'.o.pow (κ ⊕ κ') := by
    apply (placeData.J _).injective
    rw [h.j_lift_sub_eq p placeData hε hu, placeData.embed_eq, map_top, h.A.lift_top2]
    exact inf_eq_right.2 (idempotentFamily_sat_and_invariant (h.A.pl p.1.P).T h.ω (h.isPadicScaling_place p.1.P) hε hu).1.2.1
  have hsplit : (S.blockSum S' : h.W.M.Sub (κ ⊕ κ')) =
      ⊤ ⊓ S.comap2 (toF (selectionMatrix (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) ⊓
        S'.comap2 (toF (selectionMatrix (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) := by
    rw [top_inf_eq, SubmoduleModel.Sub.prod_eq_inf_comap, toF, toF, selection_map, selection_map]
  have hc1 : placeData.iso (κ ⊕ κ') (((placeData.iso κ).symm (h.liftSub p placeData S)).comap2 (selectionMatrix (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) =
      (h.liftSub p placeData S).comap2 (selectionMatrix ℤ (Sum.inl : κ → κ ⊕ κ')) := by
    rw [← selection_map (Int.castRingHom (𝓞 L)), ← toCoordPolynomial, placeData.invIso, OrderIso.apply_symm_apply]
  have hIsoEq : placeData.iso (κ ⊕ κ') (((placeData.iso κ').symm (h.liftSub p placeData S')).comap2 (selectionMatrix (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) =
      (h.liftSub p placeData S').comap2 (selectionMatrix ℤ (Sum.inr : κ' → κ ⊕ κ')) := by
    rw [← selection_map (Int.castRingHom (𝓞 L)), ← toCoordPolynomial, placeData.invIso, OrderIso.apply_symm_apply]
  have hpo := ((h.lift_sub_saturated_rate_eq_dim p placeData ε hε hkAux4 hε0 hu hu' hcard S).1.blockSum
    (h.lift_sub_saturated_rate_eq_dim p placeData ε hε hkAux4 hε0 hu hu' hcard S').1).1
  rw [hsplit, h.lift_sub_inf_comap p placeData ε hε hkAux4 hε0 hu hu' hcard, h.lift_sub_inf_comap p placeData ε hε hkAux4 hε0 hu hu' hcard,
    htop, hc1, hIsoEq, inf_assoc, ← SubmoduleModel.Sub.prod_eq_inf_comap]
  exact inf_eq_right.2 hpo.2.1

theorem map_lift_sub_le (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    placeData.iso κ' (((placeData.iso κ).symm (h.liftSub p placeData S)).map t) ≤ h.liftSub p placeData (S.map (toF t)) := by
  classical
  apply (placeData.J κ').le_iff_le.1
  rw [placeData.mapActLeft, h.j_lift_sub_eq p placeData hε hu, h.j_lift_sub_eq p placeData hε hu, h.e_map_toF]
  unfold regMap
  exact le_inf ((SubmoduleModel.Sub.map_mono2 _ inf_le_left).trans (h.A.map_frobenius_lift2 _ _ _))
    ((SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (regMap_idempotentFamily_le _ _ (h.isPadicScaling_place _) hε hu t))

theorem lift_sub_equivariant (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) (a : placeData.T'.GroupAction2 (finiteRenamingGroup CoordSlot))
    (ha : ∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ], ∀ S ∈ placeData.T'.C κ, placeData.J κ (a.app g S) = (h.A.localAction p.1.P).app g (placeData.J κ S))
    (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    a.app g (h.liftSub p placeData S) = h.liftSub p placeData ((h.W.act.hom g).app κ S) := by
  classical
  have hm := h.lift_sub_mem_closed p placeData hε hu S
  apply (placeData.J κ).injective
  rw [ha g _ hm, h.j_lift_sub_eq p placeData hε hu, h.j_lift_sub_eq p placeData hε hu,
    (h.A.localAction p.1.P).inf2 g (h.A.pure2 _ _).1.1 (hu κ).1, h.A.actionCompat, ← h.naturality2,
    groupAction_idempotentFamily_eq _ _ (h.isPadicScaling_place _) hε hu]

theorem lift_sub_sup (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) (U U' : h.W.M.Sub Unit) (hU : U ∈ h.W.basicSubs) (hU' : U' ∈ h.W.basicSubs) :
    h.liftSub p placeData (U ⊔ U') = h.liftSub p placeData U ⊔ h.liftSub p placeData U' := by
  classical
  apply (placeData.J Unit).injective
  rw [placeData.J_sup2, h.j_lift_sub_eq p placeData hε hu, h.j_lift_sub_eq p placeData hε hu, h.j_lift_sub_eq p placeData hε hu, map_sup,
    h.frobeniusLift_sup_basic p.1.P hU hU']
  exact sup_inf_projection_distrib _ _ (h.isPadicScaling_place _) hε hu hu' _ _ (h.A.pure2 _ _).1.1 (h.scalarStable_frobeniusLift _ _)
    (h.A.pure2 _ _).1.2.1 (h.A.pure2 _ _).1.1 (h.scalarStable_frobeniusLift _ _) (h.A.pure2 _ _).1.2.1

def frobeniusLiftData (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) : IntegralModelData L (𝓞 L) h.W.M p.1.P p.1.kernelIdeal2 where
  inj := IsFractionRing.injective (𝓞 L) L
  mass_eq_one := h.W.mass
  T := placeData.T'
  embed6 := placeData.embed6
  iso := placeData.iso
  mapRefl := placeData.mapRefl
  iso_map := placeData.iso_map
  invIso := placeData.invIso
  mapPair2 := placeData.mapPair2
  weight5 := placeData.weight5
  shift8 := placeData.shift8
  mapMem3 := placeData.mapMem3
  compat8 := placeData.compat8
  lift8 := placeData.lift8
  val := placeData.val
  basePlace := placeData.basePlace
  proj4 := placeData.proj4
  scalar := placeData.scalar
  placeImage {κ} _ := ⟨h.liftSub p placeData, h.lift_sub_monotone p placeData ε hε hkAux4 hε0 hu hu' hcard⟩
  pure2 S := h.lift_sub_saturated_rate_eq_dim p placeData ε hε hkAux4 hε0 hu hu' hcard S
  blockSum3 S S' := h.lift_sub_block_sum p placeData ε hε hkAux4 hε0 hu hu' hcard S S'
  frobeniusLift_comap t S S' := h.lift_sub_inf_comap p placeData ε hε hkAux4 hε0 hu hu' hcard t S S'
  map_frobenius_lift2 t S := h.map_lift_sub_le p placeData ε hε hkAux4 hε0 hu hu' hcard t S

end Ext

end ZeroEstimates.Field
