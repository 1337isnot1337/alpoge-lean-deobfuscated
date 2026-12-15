/- Reading edition
Combines the full good ring bound, the Hensel derived field bound and a bounded fiber
model to establish a torsion stabilizer statement.
-/

import P.PureShimura.P.PPowerEigenvaluesAndMonomialConjugators
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodFieldBoundFromHenselLifting
import P.PureShimura.H.HeightBoundStatementInterfaces
import P.PureShimura.F.FullGoodRingBoundAndEstimates
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing Polynomial
variable {Λ : AuxVar2 l} {p : ℕ}
variable {k : Type} [Field k] (γ : IsGoodRing H k) (δ : AdmissibleRing H k) (μ : ControlAssignment H k) {g g' t t' u : SquareMatrix n k}
include γ δ μ
omit γ δ μ
theorem torsion_stabilizer_of_hensel (fiberWitnesses : LatticeModel.boundedFiberWitnesses) (reg : henselLiftingStatement) : TangentSymplecticCorrespondence.torsionStabilizerStmt := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.exists_full_good_ring_bound
  obtain ⟨c', -, hr⟩ := exists_good_field_bound_of_hensel reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, hKCond, rfl⟩ ⟨t1, -, hRhoAux⟩ ⟨-, hRest⟩ ⟨hFirstCond, hSum⟩ hCubic hEstimate hMulAux
  have w := frobeniusLiftDatum_of_loc fiberWitnesses e
  obtain ⟨hWSpec, hWAux, -⟩ := hc e.W (w.scaleParameter (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨rhoInv, r1, r2, hInverseSpec⟩ := γ.G_le_units t1
  obtain rfl := inv_eq_right_inv r2
  have hCancelConjugation : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have hCMemGroup : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← hCancelConjugation]; exact mul_mem (mul_mem t1 (T_le_G hSum)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.hMemIff14 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', hJMem, hPowMulJEqOne, hJInvSpec⟩ := γ.G_le_units (pow_mem hCMemGroup m)
  have p1 : J' ∈ PrimeFieldClosure2 e.H ℂ Λ := fun y a i f => by_contra fun z => f (hMulAux _ (by
    rw [mulVec_mulVec, hPowMulJEqOne, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ PrimeFieldClosure2 e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.mem_lieAut_of_mem_G hJMem).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, hPowMulJEqOne, one_mulVec]
  obtain ⟨r, hRCond, hG⟩ := γ.exists_pos_pow_mem_G δ μ (γ.G_le_heightSubmodule (pow_mem hCMemGroup m)).1 hPowMulJEqOne p1 (γ.traceOrthogonal (γ.G_le_heightSubmodule hJMem).1 hJInvSpec (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨auxData, hAuxCond, hAuxSpec⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : SquareMatrix _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ hFirstCond a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := auxData.exists_jordan_conj hAuxCond (hAuxSpec Λ) (ChevalleyLocal.mem_of_map_mem ⟨auxData, hAuxCond⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', hInvMem, h7, -⟩ := auxData.G_le_units h1
  have a1 := map_mem_group (algebraMap Ω ℂ) auxData.two h1
  have a2 := map_mem_group (algebraMap Ω ℂ) auxData.two hInvMem
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have hEntriesAlgebraic : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (G_mono le_top a1) t1
  obtain ⟨ω, hOmegaSpec⟩ := γ.exists_monomial_of_conj_torus δ μ (pow_mem hSum (m * r)) (fun i hi z => hCubic i hi (by
      obtain ⟨d, hd⟩ := exists_diagonal_of_mem_T hSum
      obtain ⟨a, ha⟩ := SecondAuxIndex.exists_ne_zero_of_mul_eq_one r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have hEigen : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← SecondAuxIndex.diagonal_mulVec_single2, mulVec_mulVec, ← hd, hCancelConjugation]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := eigenvalue_pPower_of_unipotent_mod e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (hEstimate a b)) v0 hEigen (Nat.mul_pos m0 hRCond).ne' z
      rw [hd, diagonal_apply_eq, eigenvalue_eq_one_of_pPower_root w e.K.subtype (by omega) v0 hEigen q hq])) (map_mem_torus (algebraMap Ω ℂ) h2) (SecondAuxIndex.unipotent_induction (P := (· ∈ Upper e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => SecondAuxIndex.rootElt_mem_upper trivial a.2 trivial)
      (fun _ _ => mul_mem) (map_mem_unipotent (algebraMap Ω ℂ) auxData.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (hCancelConjugation _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 hEntriesAlgebraic x1 hOmegaSpec
  have hInverseEq := SecondAuxIndex.mul_inv_pair a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := conj_mem_group_of_weight_permutation (Λ := ⊥) (Λ' := ⊥) δ (γ.G_le_heightSubmodule x1).1 hInverseEq hOmegaSpec (exists_weight_preimage hOmegaSpec hInverseEq) (by simp) (T_le_G a)
    rw [mul_assoc h, hCancelConjugation, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (unipotentSubmonoid_le fun i p q => (p q).elim) this
  refine ⟨⟨k, SecondAuxIndex.AdmissibleRing.int (O := e.W) hWAux ?_ (G_entries_mem (A := e.W.toSubring) hWAux.two hKCond), rfl⟩, h', ⟨a2, hEntriesAlgebraic, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← SecondAuxIndex.tensorPow_mul_neg (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (ChevalleyLocal.mem_of_map_mem ⟨hWSpec.map e.W.subtype, hWAux.map e.W.subtype⟩ e.K.subtype ?_) (T_le_G (SecondAuxIndex.torusElt_mem_torus2 _ _))
    have := mul_mem (mul_mem a2 (T_le_G (it _ hRest))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.mem_goodSet_of_mem_N (hRhoAux τ o)
  have hMemProd := mul_mem a1 (map_mem_group τ.toRingHom γ.two a2)
  have y2 := (hOmegaSpec.mul v1).mul (monomial_map τ.toRingHom (hOmegaSpec.inv2 hInverseEq))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨hMemProd, fun a b => let ⟨i, q, _⟩ := y2.ex γ.toTaggedIndex hMemProd a; ⟨i, y2.mapVector b q⟩⟩
end PureShimura2.FiniteGrowthAlgebra
