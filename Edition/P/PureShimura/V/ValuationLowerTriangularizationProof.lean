/- Reading edition
Proves the valuation lower-triangularisation statement and the good-reduction assembly by
combining chosen bounds, local data and structural inputs about the underlying weighted
root system.
-/

import P.PureShimura.W.WeightSpacesExponentialsAndTorusDescent
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.V.ValuedFieldConjugationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex IsLocalRing
open Transfer4 (WeightedLieData)
open LatticeModel (AdmissibleSubspaceSequence ActiveKeysBounded ex isWeightTriangular)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ : AuxVar2 l} {μ : Fin l → ℤ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {g u : SquareMatrix n R} {Z : Vec2 n R}
end
theorem valuation_lower_triangularization : LatticeModel.ValuationLowerTriangularization := fun n l H σ => σ.exists_good_ring_bound.imp_of_const fun c h => ⟨h.1, fun Λ μ b F _ O v d ok k k1_2 k2 => by
  have γ : degreeFactor3 H O.toSubring := ⟨(h.2 c le_rfl _ ok.scaleParameter).1, (h.2 c le_rfl _ ok.scaleParameter).2⟩
  have δ := (γ.map (residue _)).d.toTaggedIndex
  obtain ⟨M, m, rfl⟩ := SecondAuxIndex.group_le_map γ.d.two k1_2
  obtain ⟨M', m', e⟩ := G_le_units γ.d.toTaggedIndex m
  have s : (residue _).mapMatrix M ∈ TaggedSlotIndex H _ (natSmulCancels μ) := isWeightTriangular_iff_mem.1 fun i j f => (residue_eq_zero_iff _).2 ((residue_eq_zero_iff10 d _).2 (by
    have := k2 i j f
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this))
  obtain ⟨u, u1, u', hUnitRel, y, theta_mem_projective_cone, rfl⟩ := γ.x.bigCell_decomposition_of_unit_lead γ.d (ν := μ) m' ((isUnit_map_iff (residue _) _).1 (IsUnit.of_mul_eq_one
    (lead H μ ((residue _).mapMatrix M)) (by
      rw [lead_map, ← lead_mul (.inr (mem_stabilizers_of_nonneg_graded s).2), ← map_mul, mul_eq_one_comm.1 e, map_one, lead_one])))
  have cn : ∀ {y u : SquareMatrix n O.toSubring}, y ∈ G H (hPrimeCase Λ μ) ⊤ → u ∈ Upper H Λ ⊤ μ → y ∈ TaggedSlotIndex H _ (natSmulCancels μ) ∧ u ∈ TaggedSlotIndex H _ (natSmulCancels μ) :=
    fun p q => ⟨mem_of_subset2 (mem_weightSpace_of_mem p) fun _ f => f.2.ge, γ.d.toTaggedIndex.upper_mem_nonneg_graded q⟩
  obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := exists_inv_mem γ.d.toTaggedIndex u1
  obtain ⟨z', hInvMem36, hInvEq6⟩ := exists_inv_mem γ.d.toTaggedIndex hUnitRel
  obtain ⟨y', y2, hDimSplit⟩ := G_le_units γ.d.toTaggedIndex theta_mem_projective_cone
  have f : (residue _).mapMatrix z = 1 := sub_eq_zero.1 (eq_zero_of_mem_disjoint (S := natSmulCancels μ) (sub_mem (by
      rw [← left_inv_eq_right_inv (show y * u' * M * u = 1 from mul_eq_one_comm.1 (by
        rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e])) dvd_of_hat_eq_zero, map_mul]
      exact mul_mem_graded_of_add_mem (fun i j f => (congrArg (residue _) (mul_mem_graded_of_add_mem (cn theta_mem_projective_cone hUnitRel).1 (cn theta_mem_projective_cone hUnitRel).2 (fun _ p _ q => add_mem p q) i j f)).trans
        (map_zero _)) s fun _ p _ q => add_mem p q) (diagonal_mem_graded (zero_mem (natSmulCancels μ)) _))
    ((mem_upper_iff_homogeneous δ).1 (unipotent_map_top _ γ.d.two hOneLeZ2)).2 fun v p q => by
      have : 0 ≤ v ⬝ᵥ μ := p
      have := q.2
      rw [dotProduct_neg] at this
      omega)
  obtain ⟨Z, a, rfl⟩ := exists_exp_of_mem_upper γ.d.toTaggedIndex b u1
  have lo : ∀ {R : Type} [CommRing R] (φ : O.toSubring →+* R), ActiveKeysBounded H μ Λ fun i => φ (Z i) := fun φ i z =>
    a i fun f => z ((congrArg φ f).trans φ.map_zero)
  refine ⟨_, lo O.toSubring.subtype, fun i => ?_, ?_⟩
  · have := congrArg (residue _).mapMatrix dvd_of_hat_eq_zero
    rw [map_mul, f, mul_one, map_one, mapMatrix_ex _ γ.d.two, ex, add_assoc, add_eq_left, sq] at this
    rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
    exact (residue_eq_zero_iff10 d _).1 ((residue_eq_zero_iff _).1 (congrFun (δ.inj (eq_zero_of_mem_disjoint (ad_mem_weight_neg_one (lo _)) ((eq_neg_of_add_eq_zero_left this).symm ▸
      neg_mem (Submodule.smul_mem _ _ (separating_basis_construction (ad_mem_weight_neg_one (lo _)) (ad_mem_weight_neg_one (lo _))))) fun v p q => by
        rw [Set.mem_setOf] at p q
        omega)) i))
  rw [← mapMatrix_ex _ γ.d.two, ← map_mul, left_inv_eq_right_inv (show M * ex H Z * (y * u') = 1 by
    rw [mul_assoc, ← mul_assoc _ y, e]) (mul_inv_pair hDimSplit hInvEq6)]
  exact fun i j f => congrArg Subtype.val (isWeightTriangular_iff_mem.2 (mul_mem_graded_of_add_mem (cn y2 hInvMem36).2 (cn y2 hInvMem36).1 fun _ p _ q => add_mem p q) i j f)⟩
theorem normalized_inputs_for_large_primes : LatticeModel.GoodReductionFromSteps := fun ext _ hProd5 lo co s => by
  have σ := s.hH.1
  obtain ⟨ε, c1, ε0, hProd5⟩ := hProd5 s
  obtain ⟨c2, -, lo⟩ := lo _ _ _ σ
  obtain ⟨hcoHead, -, co⟩ := co _ _ _ σ
  obtain ⟨c0, -, h0⟩ := σ.exists_good_ring_bound
  obtain ⟨d, hd⟩ : ∃ d, d = s.s.N.factorial * ε.factorial := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ by positivity
  have := PureShimuraBounds2.Y.FieldInequalityAt.logDetDefect hd.le
  obtain ⟨c, hScaledLe, hTagCapacity, hcRest⟩ : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition c0).conj2 ((PureShimuraBounds2.Y.Condition c1).conj2 ((PureShimuraBounds2.Y.Condition c2).conj2 ((PureShimuraBounds2.Y.Condition hcoHead).conj2 ((PureShimuraBounds2.Y.Condition d).conj2 (PureShimuraBounds2.Y.Condition ε)))))) 999 PureShimuraBounds2.Y.Condition fun c : ℕ => d ∣ c ∧ 2 * d ≤ c ∧ c0 + c1 + c2 + hcoHead + 2 * ε < c :=
    ⟨d * (c0 + c1 + c2 + hcoHead + 2 * ε + 2), dvd_mul_right _ _, by nlinarith, by nlinarith⟩
  refine ⟨c, by omega, fun p e hNegS hp Λ b ϱ B hBData tor it rowSchedule => ?_⟩
  obtain ⟨F, E, hasTransfer⟩ := ext p e ε ε0 (by omega)
  obtain ⟨t, t1, rhoPrime, hRelZero, r, sz, nn⟩ := hProd5 p e hNegS (by omega) F E hasTransfer Λ ϱ B tor rowSchedule
  subst hNegS
  obtain ⟨baseIndicator, hWidthBound, hTwoMulDistLe, ternaryWeights, hScaleLe⟩ := hasTransfer.base
  have pr := E.basics2.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => wittAdditionPullback E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : degreeFactor3 e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have hLeftData := (degreeFactor_restrict E γ).d.toTaggedIndex
  have hRightData := (degreeFactor_extension E γ).d.toTaggedIndex
  have hPlaceData := mem_ring E γ
  have hMappedData := (degreeFactor_extension E γ).map F.subtype
  have φ := isUniformizer_of_dvr E.basics2.2.1
  have hWtDotLeOne : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have cc : ∀ g, e.C g = (g.map E.ι).map F.subtype := fun g => Matrix.ext fun _ _ => (baseIndicator _).symm
  obtain ⟨r1, r2, hRelEq⟩ := inv_mem_and_mul_inv_eq_one hRightData hRelZero
  obtain ⟨t', -, t2⟩ := SecondAuxIndex.T_le_units t1
  have hConjMapEq : ∀ j, e.isFixedTorusConjugate ϱ j → (rhoPrime⁻¹ * j.map E.ι * rhoPrime).map F.subtype = ϱ⁻¹ * e.C j * ϱ := fun j a => by
    rw [Matrix.map_mul, Matrix.map_mul, left_inv_eq_right_inv (map_mul_eq_one_of_mul_eq_one F.subtype hRelEq) (r.symm ▸ mul_inv_pair
      (inv_mem_and_mul_inv_eq_one hMappedData.d.toTaggedIndex tor.1).2.1 t2), r, ← cc, ← mul_assoc, mul_assoc t', mul_assoc t', mul_assoc t', torus_commute a.2 t1,
      mul_mul_cancel_left (mul_eq_one_comm.1 t2)]
  have hConjMemT : ∀ j, e.isFixedTorusConjugate ϱ j → rhoPrime⁻¹ * j.map E.ι * rhoPrime ∈ T e.H ⊤ := fun j a => mem_torus_of_map (degreeFactor_extension E γ) F.subtype ((hConjMapEq j a).symm ▸ a.2)
  have hMemG : ∀ j, e.isFixedTorusConjugate ϱ j → j ∈ G e.H Λ ⊤ := fun j a => mem_of_map_mem (degreeFactor_restrict E γ) E.ι (by
    have := mul_mem (mul_mem hRelZero (SecondAuxIndex.T_le_G (hConjMemT j a))) r1
    rwa [mul_assoc rhoPrime⁻¹, mul_mul_cancel_left r2, mul_assoc _ rhoPrime, r2, mul_one] at this)
  have bs : b.map E.σ = b := ternaryWeights.symm ▸ it.1
  obtain ⟨h, h1, ⟨k, k1_2, k2⟩, s1, s2, hCoAux, w, n1, y, theta_mem_projective_cone, y2, hDimSplit⟩ := co Λ p ε _ _ E e.μ b rhoPrime (by omega) hWtDotLeOne (by
    have := hBData.2
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one, ← hWidthBound, ← hTwoMulDistLe] at this) bs hRelZero (hConjMemT b it) nn
  obtain ⟨h2, h3, h4⟩ := inv_mem_and_mul_inv_eq_one hLeftData h1
  have pp : ∀ j, e.isFixedTorusConjugate ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → LatticeModel.hMulBound6 E.O E.v (rhoPrime⁻¹ * j.map E.ι * rhoPrime) := by
    intro j a q i i'
    obtain ⟨δ, f⟩ := exists_diagonal_of_mem_T (hConjMemT j a)
    replace q : e.v.ν (δ i - 1 : F) < 1 := by simpa [← hConjMapEq j a, f] using q i
    rw [f, ← diagonal_one, diagonal_sub, diagonal_apply]
    split_ifs
    · rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
      refine (residue_eq_zero_iff10 E.basics2.2.1 ⟨_, (hScaleLe _).2 q.le⟩).1 fun z => z.exists_right_inv.elim fun x z => ?_
      have : e.v.ν ((δ i - 1 : F) * (x.1 : F)) = e.v.ν 1 := congrArg (fun a : E.O => e.v.ν a.1) z
      rw [map_mul, map_one] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) q ((hScaleLe _).1 x.2)).ne this
    · simp
  refine ⟨h, ⟨h1, k, hWidthBound ▸ k1_2, 1, one_mem _, by rw [mul_one, ← hTwoMulDistLe, ← ternaryWeights, k2]⟩, fun i j => ?_, fun j a q =>
    ⟨_, hWidthBound ▸ G_mono le_top (s2 j (hMemG j a) (pp j a q)), by rw [mul_assoc, mul_mul_cancel_left h3]⟩, ⟨d * (p ^ d - 1),
      Nat.mul_pos d0 (Nat.sub_pos_of_lt (Nat.one_lt_pow d0.ne' pr.one_lt)), (Nat.mul_le_mul (Nat.lt_pow_self pr.one_lt).le
        (Nat.sub_le _ _)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right pr.pos (by omega)),
      mul_dvd_mul (hScaledLe.mul_right _) ((dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem (fun i => (p ^ i - 1) ^ c)
        (Finset.mem_Icc.2 ⟨d0, by omega⟩))), _, hWidthBound ▸ G_mono le_top hCoAux, by rw [mul_mul_cancel_left h3, ternaryWeights, hd]⟩,
    factorial_twist_mem_torus hMappedData e.v.σ tor.1 (tor.2.2 _ fun a => (e.v.fr a).1) ((hd ▸ dvd_mul_right _ _ : _ ∣ d).trans hScaledLe), fun N => ?_⟩
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show c1 * B + 1 ≤ c * (B + 1) by nlinarith)
    have := mem_entrywise_iff.1 (smul_mem5 (pow_mem (natCast_mem E.O.toSubring p) q) (mul_mem (mem_entrywise_iff (M := (p : F) ^ (c1 * B) • rhoPrime).2 sz)
      (mem_entrywise_iff (M := (p : F) • (rhoPrime⁻¹ * h.map E.ι)).2 s1))) i j
    rw [smul_mul_smul_comm, mul_mul_cancel_left r2, smul_smul, ← pow_succ, ← pow_add, add_comm, ← hq] at this
    rw [← hWidthBound, ← E.int, map_mul, map_pow, map_natCast]
    exact this
  have hSPreservesO : ∀ a ∈ E.O.toSubring, (E.s : F →+* F) a ∈ E.O.toSubring := fun a => (E.iso a).1.2
  have hSDivV : ∀ a : F, E.s (a / E.v) = E.s a / E.v := fun a => by rw [map_div₀, E.is_galois_of_algebraic_alg_closed.2.1]
  obtain ⟨g1, ⟨k, k1_2, k2⟩, w, n1, y, theta_mem_projective_cone, y2, q, cartanForm_map_one, complement_mul_add⟩ : e.iteratedTwist b N h ∈ G e.H Λ ⊤ ∧ (∃ k ∈ G e.H Λ E.W.toSubring,
      b * (e.iteratedTwist b N h).map E.σ = e.iteratedTwist b N h * (k * e.H.scale2 e.μ E.ϖ)) ∧ ∃ w ∈ weylRepresentativeSet e.H Λ ⊤, ∃ y ∈ G e.H Λ E.O.toSubring,
      LatticeModel.hMulBound6 E.O E.v y ∧ ∃ q, isWeightTriangular e.H e.μ q ∧ (e.iteratedTwist b N h).map E.ι * y = rhoPrime * w * q := by
    induction N with
    | zero => exact ⟨h1, ⟨k, k1_2, by rw [← k2, mul_assoc]; exact (mul_mul_cancel_left h3 _).symm⟩, w, (degreeFactor_extension E γ).d.mem_goodSet_of_mem_N n1, y, theta_mem_projective_cone, y2, _, hDimSplit, by
        rw [mul_assoc _⁻¹]; exact (mul_mul_cancel_left (inv_mem_and_mul_inv_eq_one hRightData (mul_mem hRelZero n1.1)).2.1 _).symm⟩
    | succ N ih =>
      obtain ⟨g1, ⟨k, k1_2, k2⟩, w, n1, y, theta_mem_projective_cone, y2, q, cartanForm_map_one, complement_mul_add⟩ := ih
      rw [LatticeModel.Loc.iteratedTwist, ← ternaryWeights]
      refine ⟨mul_mem (hMemG b it) (G_map (E.σ : e.K →+* e.K) hLeftData.two (fun _ _ => trivial) g1),
        ⟨k.map E.σ, G_map (E.σ : e.K →+* e.K) hLeftData.two (sigma_mem E) k1_2, by
          rw [mul_assoc, ← map_sigma_tensorPow, ← Matrix.map_mul, ← Matrix.map_mul, ← k2]⟩, _, weylRepresentativeSet.mul (weylRepresentativeSet.mul (weylRepresentativeSet.tor (hConjMemT b it))
          ((degreeFactor_extension E γ).d.mem_goodSet_of_mem_N ⟨mem_G_of_le le_top (nn _ (.inl rfl)).1, (nn _ (.inl rfl)).2⟩)) (goodSet_map (E.s : F →+* F) hRightData.two n1),
        y.map E.s, G_map _ hRightData.two hSPreservesO theta_mem_projective_cone, fun i j => ?_, q.map E.s, fun i j f => (congrArg E.s (cartanForm_map_one i j f)).trans (map_zero _), ?_⟩
      · have := (E.iso _).1.2 (y2 i j)
        rwa [hSDivV, Matrix.sub_apply, map_sub, show E.s ((1 : SquareMatrix _ F) i j) = _ from
          partitionEntropy (Matrix.map_one E.s (map_zero _) (map_one _)) i j] at this
      · rw [Matrix.map_mul, smallCols, mul_assoc, ← Matrix.map_mul, complement_mul_add]
        simp only [Matrix.map_mul, mul_assoc, mul_mul_cancel_left r2, RingHom.coe_coe]
  generalize e.iteratedTwist b N h = g at *
  have hTorMul := weylRepresentativeSet.mul (weylRepresentativeSet.tor t1) (goodSet_map F.subtype hRightData.two n1)
  refine ⟨_, weylRepresentativeSet.N hMappedData.d.toTaggedIndex hTorMul, ?_⟩
  rintro _ a ⟨z, hOneLeZ2, rfl⟩ ⟨z', dvd_of_hat_eq_zero, hInvMem36⟩
  rw [← hWidthBound] at hOneLeZ2 dvd_of_hat_eq_zero
  obtain ⟨g2, -, hG2Eq⟩ := inv_mem_and_mul_inv_eq_one hLeftData g1
  obtain ⟨kLeft, -, hKLeftEq⟩ := inv_mem_and_mul_inv_eq_one hLeftData k1_2
  obtain ⟨hTripleLeQuadruple, hAuxiliary, hAddBound⟩ := inv_mem_and_mul_inv_eq_one hRightData theta_mem_projective_cone
  have hInvEq6 := map_mem_G_integral E γ (γ.d.int (mul_mul_cancel_left hG2Eq z ▸ mul_mem g2 a) (SecondAuxIndex.G_entries_mem γ.d.two hOneLeZ2))
  have hConjEq : e.H.scale2 e.μ E.ϖ * z.map E.σ * e.H.scale2 (-e.μ) E.ϖ = k⁻¹ * z * z' := by
    rw [← mul_one (_ * z'), ← tensorPow_mul_neg (H := e.H) e.μ E.ϖ, ← mul_assoc, mul_assoc _ z', hTwoMulDistLe, ← hInvMem36, ← hTwoMulDistLe, ← ternaryWeights, Matrix.map_mul,
      Matrix.mul_inv_rev, mul_assoc _ b, ← mul_assoc b, k2]
    simp only [mul_assoc, mul_mul_cancel_left hG2Eq, mul_mul_cancel_left hKLeftEq, mul_mul_cancel_left (inv_mem_and_mul_inv_eq_one hLeftData hOneLeZ2).2.1]
  obtain ⟨Z, l1, hZSpec, hRoutingCountLe⟩ := lo Λ e.μ hWtDotLeOne F E.O E.v E.basics2.2.1 ((exists_right_inv_of_isUnit ((u c2 (by omega)).map (integralInclusion E))).imp fun _ f =>
    ⟨f.1, by simpa [mul_comm] using f.2⟩) _ (mul_mem hTripleLeQuadruple hInvEq6) fun i j f => by
      have a1 := mem_entrywise_iff.1 ((decay_iff_approx_one.1 y2).powAct (G_mem_entrywise hPlaceData hTripleLeQuadruple) (G_mem_entrywise hPlaceData hInvEq6)) i j
      have a2 := (E.int _).2 (mul_mem (SecondAuxIndex.G_entries_mem γ.d.two (hConjEq ▸ mul_mem (mul_mem (G_mono le_top kLeft) hOneLeZ2) dvd_of_hat_eq_zero) i j)
        (((isUniformizer_of_dvr E.basics2.1).pow (-1 - (e.H.wt i ⬝ᵥ e.μ + e.H.wt j ⬝ᵥ -e.μ))).2 (by rw [dotProduct_neg]; omega)))
      rw [coweight_conj_apply, mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_sub_cancel, map_mul, embed_uniformizer_zpow2, map_apply, ← E.is_galois_of_algebraic_alg_closed.1] at a2
      replace a2 := mul_mem a2 ((φ.pow (ε - 1)).2 (by omega))
      rw [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, show (ε : ℤ) * -1 + (ε - 1) = -1 by ring, _root_.zpow_neg_one,
        Units.val_inv_eq_inv_val, ← div_eq_mul_inv, ← hSDivV] at a2
      convert sub_mem ((E.iso _).1.1 a2) a1 using 1
      rw [hAddBound, one_mul, mul_one, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Units.val_inv_eq_inv_val, map_apply]
      ring
  refine ⟨fun i => F.subtype (Z i), fun i f => l1 i fun z => f ((congrArg _ z).trans (map_zero _)), fun i => ?_, ?_⟩
  · have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
    have : e.v.ν (F.subtype (Z i / E.v)) ≤ 1 := (hScaleLe _).1 (hZSpec i)
    rw [map_div₀, map_div₀, div_le_one v0] at this
    refine (pow_le_pow_left₀ (e.v.ν.nonneg _) this c).trans ((pow_le_pow_of_le_one v0.le ((hScaleLe _).1 φ.mem)
      (show ε ≤ c by omega)).trans_eq ?_)
    rw [← map_pow, ← map_pow, E.basics2.2.2.2.1, map_natCast, e.v.hp.2]
  rw [← mul_assoc ϱ, ← r, ← Matrix.map_mul, inv_eq_right_inv (map_mul_eq_one_of_mul_eq_one F.subtype (inv_mem_and_mul_inv_eq_one hRightData (mul_mem hRelZero n1.1)).2.1), cc,
    ← mapMatrix_ex _ hRightData.two, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_mul (f := E.ι),
    ← mul_mul_cancel_left hAuxiliary (z.map _), ← mul_assoc (g.map _), complement_mul_add, mul_assoc _ q, mul_mul_cancel_left (inv_mem_and_mul_inv_eq_one hRightData (mul_mem hRelZero n1.1)).2.2, mul_assoc]
  exact fun i j f => (congrArg F.subtype (isWeightTriangular_iff_mem.2 (mul_mem_graded_of_add_mem (isWeightTriangular_iff_mem.1 cartanForm_map_one) (isWeightTriangular_iff_mem.1 hRoutingCountLe) fun _ p _ q => add_mem p q) i j f)).trans
    (map_zero _)
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
