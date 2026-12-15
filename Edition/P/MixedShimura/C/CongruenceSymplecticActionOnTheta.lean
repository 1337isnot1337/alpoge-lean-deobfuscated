/- Reading edition
Studies integer matrices symplectic modulo N, their effect on pure and weight coordinates
and on low vectors, and how theta functions transform under them to bound valuations.
-/

import P.MixedShimura.T.ThetaValuationIntegrality

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 Siegel2.ValuationGaloisDescent MixedShimura2.Special2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit Scheme2 intToComplex HasExactLevel)
variable {g r : ℕ}

lemma congruent_iff_zmod_map {G N : ℕ} {A B : MatrixFamily G ℤ} : CongruentMod N A B ↔
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]; rfl
lemma pairing_congr_of_symplectic_mod {G N : ℕ} {a : MatrixFamily G ℤ} (h : CongruentMod N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) (x y : AuxVar2 G) :
    ∃ n, toFamily2 (a *ᵥ x) (a *ᵥ y) = toFamily2 x y + N * n := by
  obtain ⟨C, hC⟩ := matrix_congr_iff_exists_smul.1 h
  refine ⟨x ⬝ᵥ C *ᵥ y, ?_⟩
  rw [toFamily2, toFamily2, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hC, add_mulVec,
    dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
lemma exists_inverse_mod3 {G N : ℕ} {a : MatrixFamily G ℤ} (h : CongruentMod N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) : ∃ a', CongruentMod N (a * a') 1 := by
  refine ⟨-(J (Fin G) ℤ * aᵀ * J (Fin G) ℤ), ?_⟩
  rw [congruent_iff_zmod_map, map_mul, map_one, mul_eq_one_comm, ← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul,
    ← mul_assoc aᵀ, congruent_iff_zmod_map.1 h, ← map_mul, J_squared, map_neg, map_one, neg_neg]
lemma pp_mulVec_embed (a : MatrixFamily (g + r) ℤ) (c : AuxVar2 g) : pp (a *ᵥ toGeometricPoint3 c) = castBlock a *ᵥ c := by
  ext i
  change ∑ j, a (e3 g r (.inl i)) j * toGeometricPoint3 c j = ∑ j, castBlock a i j * c j
  rw [← (e3 g r).sum_comp, Fintype.sum_sum_type]
  simp only [toGeometricPoint3, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases i with i | i <;> rcases j with j | j <;> rfl
lemma exists_eq_zsmul_of_dvd_entries {κ : Type} {n : ℤ} {x : κ → ℤ} (h : ∀ i, n ∣ x i) : ∃ z, x = n • z := by
  choose z hz using h
  exact ⟨z, funext hz⟩

section
variable {L : ℕ} {a : MatrixFamily (g + r) ℤ}
lemma wt_mulVec_of_adjoint (h : adjointProjector L a) (x : AuxVar2 (g + r)) : wt (a *ᵥ x) = wt x := by
  ext j
  change a (.inr (Fin.natAdd g j)) ⬝ᵥ x = x (.inr (Fin.natAdd g j))
  rw [(h.2.2 j).1, single_one_dotProduct]
lemma dvd_mulVec_low_sub (h : adjointProjector L a) (j : Fin r) (i : SymplecticIndex (g + r)) : ((32 * L ^ 2 : ℕ) : ℤ) ∣ (a *ᵥ low ℤ g j - low ℤ g j) i := by
  obtain ⟨a', ha⟩ := exists_inverse_mod3 h.2.1
  obtain ⟨C, hC⟩ := matrix_congr_iff_exists_smul.1 ha
  refine dvd_of_dvd_symplectic_pairing (fun z => ?_) i
  have e : z = a *ᵥ (a' *ᵥ z) - ((32 * L ^ 2 : ℕ) : ℤ) • C *ᵥ z := by
    rw [mulVec_mulVec, hC, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := pairing_congr_of_symplectic_mod h.2.1 (a' *ᵥ z) (low ℤ g j)
  have t : toFamily2 (a *ᵥ (a' *ᵥ z)) (low ℤ g j) = toFamily2 (a' *ᵥ z) (low ℤ g j) := by
    simp only [pairing_eq_pure_add_cross, wt_mulVec_of_adjoint h, pp_low, wt_low, pairing_zero_right3, dotProduct_zero]
  rw [e, pairing_sub_left, pairing_sub_right, hn, t, pairing_smul_left4, add_sub_cancel_left]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
lemma sixteen_dvd_pp_sub (h : adjointProjector L a) (x : AuxVar2 (g + r)) (i : SymplecticIndex g) : (16 : ℤ) ∣ pp (a *ᵥ x - x) i := by
  have : a *ᵥ x - x = (a - 1) *ᵥ x := by rw [sub_mulVec, one_mulVec]
  rw [this]
  change (16 : ℤ) ∣ ∑ j, (a - 1) (e3 g r (.inl i)) j * x j
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
  obtain ⟨j | j | j, rfl⟩ := (e3 g r).surjective j
  · refine dvd_trans (by norm_num) ((h.1 i j).trans (dvd_of_eq ?_))
    simp only [Matrix.sub_apply, one_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    rcases i with i | i <;> rcases j with j | j <;> rfl
  · refine dvd_trans ⟨2 * L ^ 2, by push_cast; ring⟩ ((dvd_mulVec_low_sub h j (e3 g r (.inl i))).trans (dvd_of_eq ?_))
    simp [low_eq_single]
  · rw [Matrix.sub_apply, one_apply_ne (by simp), sub_zero]; exact (h.2.2 j).2 i
lemma boundedWeight_iff {x : AuxVar2 (g + r)} : BoundedWittIndex L x ↔ ∃ (o : UpperIndex r) (μ : ℤ), |μ| ≤ L ∧ wt x = (4 * μ) • pairSupportIndicator o := by
  constructor
  · rintro ⟨a, ⟨o, μ, h1, h2⟩, h3⟩
    refine ⟨o, μ, h1, funext fun j => (h3 j).trans ?_⟩
    have := h2 j
    rw [← pairIndicator_cast_eq] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; congr 1; exact_mod_cast this
  · rintro ⟨o, μ, h1, h2⟩
    have e : ∀ j, weightLift g (μ • pairSupportIndicator o) (.inr (Fin.natAdd g j)) = μ * pairSupportIndicator o j := fun j => congrFun (wt_weightVector (g := g) (μ • pairSupportIndicator o)) j
    exact ⟨weightLift g (μ • pairSupportIndicator o), ⟨o, μ, h1, fun j => by rw [e, ← pairIndicator_cast_eq]; push_cast; rfl⟩, fun j => by
      rw [e, ← mul_assoc]; exact congrFun h2 j⟩
lemma boundedWeight_of_wt_eq {x y : AuxVar2 (g + r)} (h : BoundedWittIndex L x) (e : wt y = wt x) : BoundedWittIndex L y := boundedWeight_iff.2 (e ▸ boundedWeight_iff.1 h)
lemma boundedWeight_of_wt_zero {x : AuxVar2 (g + r)} (e : wt x = 0) : BoundedWittIndex L x := boundedWeight_iff.2 ⟨none, 0, by simp, by simp [e]⟩
lemma theta_mulVec_shift {F : Type} [Field F] {ζ : ℤ → F} {u : AuxVar2 (g + r) → F} (S : ThetaShiftRelations (2 * L) ζ u) (h : adjointProjector L a) (y : AuxVar2 (g + r))
    (c : AuxVar2 g) : u (a *ᵥ (toGeometricPoint3 ((L : ℤ) • c) + y)) = ζ (toFamily2 (toGeometricPoint3 ((L : ℤ) • c)) y) * mappedPoly ζ u (a *ᵥ y) ((L : ℤ) • c) := by
  obtain ⟨C, hC⟩ := matrix_congr_iff_exists_smul.1 h.1
  obtain ⟨n, hn⟩ := pairing_congr_of_symplectic_mod h.2.1 (toGeometricPoint3 ((L : ℤ) • c)) y
  have p : pp (a *ᵥ toGeometricPoint3 ((L : ℤ) • c) - toGeometricPoint3 ((L : ℤ) • c)) = (4 * (2 * L) : ℤ) • (4 : ℤ) • C *ᵥ c := by
    rw [map_sub, pp_mulVec_embed, pp_embed, hC, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul]; push_cast; module
  have := S.change_support_weight_bound (toGeometricPoint3 ((L : ℤ) • c) + a *ᵥ y) _ p (by rw [map_sub, wt_mulVec_of_adjoint h, sub_self])
  rw [pairing_add_right2, pairing_embed_right, p, pairing_sub_left, hn] at this
  rw [mulVec_add, mappedPoly, ← mul_assoc, ← S.pure.map_add_mul2, pairing_antisymm (toGeometricPoint3 _) (a *ᵥ y)]
  refine Eq.trans (by congr 1; module) (this.trans ?_)
  congr 1
  refine char_eq_of_congr S.pure (toFamily2 (C *ᵥ c) c + n) ?_
  rw [pairing_smul_left4, pairing_smul_left4, pairing_smul_right4]; push_cast; ring
end

theorem valuation_bound_of_theta (H : ThetaTorsionAxiomsStatement) : ThetaCongruenceRigidityStatement := by
  intro g r M L c₀ hM hL T hT κ O a b v1 hValAux G ha hb e
  obtain ⟨hValM, hValL⟩ := valuation_eq_one_of_mul_eq_one4 O.valuation (valuation_natCast_le_one18 _ M) (valuation_natCast_le_one18 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  have hKNeZero : k ≠ 0 := by rintro rfl; simp [hk] at hValM
  have hLNeZero : L ≠ 0 := hL.pos.ne'
  have v2 : O.valuation 2 = 1 := (valuation_eq_one_of_mul_eq_one4 O.valuation (by simpa using valuation_natCast_le_one18 O.valuation 2) (valuation_natCast_le_one18 _ (2 * k)) (by
    rw [← hValM, hk]; congr 1; push_cast; ring)).1
  obtain ⟨S, -⟩ := truncated_block_and_nonvanishing H hLNeZero hT (base_coord_ne_zero G)
  have ga := valuationSubring_le_one_and_attained H hT hk hKNeZero v2 G hLNeZero
  have hP := isPrimitive_intToComplex hLNeZero
  generalize hom_isSaturated_mono L c₀ T = u at e S ga ⊢
  generalize intToComplex (2 * L) = ζ at S hP
  generalize O.valuation = v at *
  have z := valuation_char_eq_one v S.pure (by omega)
  have hLCoprimeTwo : IsCoprime (L : ℤ) 2 := by obtain ⟨k, hk⟩ := hL; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have hLCoprimeFour : IsCoprime (L : ℤ) 4 := by simpa using hLCoprimeTwo.pow_right (n := 2)
  have hLCoprimeSixteen : IsCoprime (L : ℤ) 16 := by simpa using hLCoprimeTwo.pow_right (n := 4)
  have hWtDiffZero : ∀ x, wt (a *ᵥ x - b *ᵥ x) = 0 := fun x => by rw [map_sub, wt_mulVec_of_adjoint ha, wt_mulVec_of_adjoint hb, sub_self]
  have s1 : ∀ x, BoundedWittIndex L x → ∀ i, (L : ℤ) ∣ pp (a *ᵥ x - b *ᵥ x) i := fun x hx => by
    let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (z n).le⟩
    let u' : AuxVar2 (g + r) → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
    have S' : ThetaShiftRelations (2 * L) ζ' u' := ThetaShiftRelations.comap2 v.valuationSubring.subtype Subtype.val_injective S
    let ρ := IsLocalRing.residue v.valuationSubring
    have S'' := S'.map ρ
    refine dvd_pp_of_proportional L hL S'' (fun a => ?_) (fun c => ?_) (fun n hn => hP n ?_) (hWtDiffZero x) (κ := ρ ⟨κ, hValAux.le⟩) fun c => ?_
    · obtain ⟨m, hm⟩ := (ga a).2
      exact ⟨m, fun c => ((residue_eq_zero_iff_valuation_lt_one10 v _).1 c).ne hm⟩
    · have : ρ 2 = 0 := by rw [map_ofNat]; exact c
      exact ((residue_eq_zero_iff_valuation_lt_one10 v _).1 this).ne v2
    · refine root_of_unity_eq_one_of_valuation_sub_lt v hValL ?_ ((residue_eq_zero_iff_valuation_lt_one10 v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
      rw [← char_natMul_eq_pow S.pure, ← char_eight_sq_mul_eq_one S.pure n]; congr 1; ring
    · refine mul_left_cancel₀ (char_isUnit S''.pure (toFamily2 (toGeometricPoint3 ((L : ℤ) • c)) x)).ne_zero ?_
      rw [mul_left_comm, ← theta_mulVec_shift S'' ha, ← theta_mulVec_shift S'' hb, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact (residue_eq_zero_iff_valuation_lt_one10 v _).2 (e _ (boundedWeight_of_wt_eq hx (by simp)))
  have s2 : ∀ x, BoundedWittIndex L x → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (16 * L : ℤ) • n := fun x hx => exists_eq_zsmul_of_dvd_entries fun i =>
    hLCoprimeSixteen.symm.mul_dvd (by
      have := dvd_sub (sixteen_dvd_pp_sub ha x i) (sixteen_dvd_pp_sub hb x i)
      rwa [← Pi.sub_apply, ← map_sub, sub_sub_sub_cancel_right] at this) (s1 x hx i)
  have hUTransform : ∀ x, BoundedWittIndex L x → u (a *ᵥ x) = ζ (toFamily2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) * u (b *ᵥ x) := fun x hx => by
    obtain ⟨n, hn⟩ := s2 x hx
    rw [← S.change_support_weight_bound (b *ᵥ x) ((2 : ℤ) • n) (by rw [hn]; module) (hWtDiffZero x), add_sub_cancel]
  have hPairingDiff : ∀ x y, ∃ n : ℤ, toFamily2 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = toFamily2 (a *ᵥ y - b *ᵥ y) (b *ᵥ x) -
      toFamily2 (pp (a *ᵥ x - b *ᵥ x)) (pp (a *ᵥ y - b *ᵥ y)) + 32 * L ^ 2 * n := fun x y => by
    obtain ⟨n, hn⟩ := pairing_congr_of_symplectic_mod ha.2.1 x y
    obtain ⟨n', hn'⟩ := pairing_congr_of_symplectic_mod hb.2.1 x y
    have t := pairing_eq_pure_add_cross (a *ᵥ x - b *ᵥ x) (a *ᵥ y - b *ᵥ y)
    rw [hWtDiffZero, hWtDiffZero, zero_dotProduct, dotProduct_zero, sub_zero, add_zero] at t
    refine ⟨n - n', ?_⟩
    rw [← t]
    simp only [pairing_sub_left, pairing_sub_right, pairing_antisymm (b *ᵥ x) (a *ᵥ y), pairing_antisymm (b *ᵥ x) (b *ᵥ y), hn, hn']
    push_cast; ring
  have pr : ∀ x y, wt y = 0 → toFamily2 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = toFamily2 (pp (a *ᵥ x - b *ᵥ x)) (pp (b *ᵥ y)) := fun x y hy => by
    rw [pairing_eq_pure_add_cross, hWtDiffZero, wt_mulVec_of_adjoint hb, hy, zero_dotProduct, dotProduct_zero, sub_zero, add_zero]
  have hValZetaSubKappaLtOne : ∀ x, BoundedWittIndex L x → v (ζ (toFamily2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) - κ) < 1 := fun x hx => by
    obtain ⟨m, hm⟩ := (ga (b *ᵥ x)).2
    have hx' : BoundedWittIndex L (x + (2 * L : ℤ) • toGeometricPoint3 m) := boundedWeight_of_wt_eq hx (by rw [map_add, map_smul, wt_embed, smul_zero, add_zero])
    have := e _ hx'
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_dvd_entries (sixteen_dvd_pp_sub hb (toGeometricPoint3 m))
    have u1 : v (u (b *ᵥ (x + (2 * L : ℤ) • toGeometricPoint3 m))) = 1 := by
      have := S.change_support_weight_bound (b *ᵥ x + (2 * L : ℤ) • toGeometricPoint3 m) (d := (2 * L : ℤ) • (b *ᵥ toGeometricPoint3 m - toGeometricPoint3 m)) ((4 : ℤ) • n)
        (by rw [map_smul, hn]; module) (by rw [map_smul, map_sub, wt_mulVec_of_adjoint hb, sub_self, smul_zero])
      rw [mulVec_add, mulVec_smul, show b *ᵥ x + (2 * L : ℤ) • b *ᵥ toGeometricPoint3 m =
        b *ᵥ x + (2 * L : ℤ) • toGeometricPoint3 m + (2 * L : ℤ) • (b *ᵥ toGeometricPoint3 m - toGeometricPoint3 m) by module, this, map_mul, z, hm, one_mul]
    rw [hUTransform _ hx', ← sub_mul, map_mul, u1, mul_one] at this
    obtain ⟨n1, h1⟩ := s2 x hx
    obtain ⟨hImageSpec, h2⟩ := s2 (toGeometricPoint3 m) (boundedWeight_of_wt_zero (wt_embed m))
    obtain ⟨pairingWitness, h3⟩ := hPairingDiff (toGeometricPoint3 m) x
    have p1 := pr x (toGeometricPoint3 m) (wt_embed m)
    have p2 := pr (toGeometricPoint3 m) (toGeometricPoint3 m) (wt_embed m)
    rw [h1, pairing_smul_left4] at p1
    rw [h2, pairing_smul_left4] at p2
    rw [p1, h1, h2, pairing_smul_left4, pairing_smul_right4] at h3
    rwa [char_eq_of_congr S.pure (b := toFamily2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) (2 * toFamily2 n1 (pp (b *ᵥ toGeometricPoint3 m)) - 16 * L * toFamily2 hImageSpec n1 + 2 * L * pairingWitness +
      2 * L * toFamily2 hImageSpec (pp (b *ᵥ toGeometricPoint3 m))) (by
        rw [show a *ᵥ (x + (2 * L : ℤ) • toGeometricPoint3 m) - b *ᵥ (x + (2 * L : ℤ) • toGeometricPoint3 m) =
          a *ᵥ x - b *ᵥ x + (2 * L : ℤ) • (a *ᵥ toGeometricPoint3 m - b *ᵥ toGeometricPoint3 m) by simp only [mulVec_add, mulVec_smul]; module,
          mulVec_add, mulVec_smul]
        simp only [pairing_add_left4, pairing_add_right2, pairing_smul_left4, pairing_smul_right4, p1, p2, h3]; ring)] at this
  have hValKappaSubOneLtOne : v (κ - 1) < 1 := by
    have := hValZetaSubKappaLtOne 0 (boundedWeight_of_wt_zero (map_zero _))
    rwa [mulVec_zero (A := b), pairing_zero_right3, S.pure.z0, Valuation.map_sub_swap] at this
  have hZetaEqOne : ∀ x, BoundedWittIndex L x → ζ (toFamily2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) = 1 := fun x hx =>
    root_of_unity_eq_one_of_valuation_sub_lt v (n := 2 ^ 5 * L ^ 2) (by push_cast; rw [show (32 : ℂ) = 2 ^ 5 by norm_num]; simp [v2, hValL])
      (by rw [← char_natMul_eq_pow S.pure, ← char_eight_sq_mul_eq_one S.pure (toFamily2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x))]; congr 1; push_cast; ring)
      (by rw [← sub_add_sub_cancel _ κ]; exact v.map_add_lt (hValZetaSubKappaLtOne x hx) hValKappaSubOneLtOne)
  refine ⟨?_, fun ⟨n, hn⟩ x hx => ?_⟩
  swap
  · rw [root_of_unity_eq_one_of_valuation_sub_lt v (n := (M * L) ^ n) (by push_cast; rw [map_pow, v1, one_pow]) hn hValKappaSubOneLtOne, hUTransform x hx, hZetaEqOne x hx]
  have L1 : |(1 : ℤ)| ≤ L := by rw [abs_one]; omega
  have t1 : ∀ o x, wt x = pairSupportIndicator o → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (L : ℤ) • n := fun o x hx => exists_eq_zsmul_of_dvd_entries fun i => by
    have := s1 ((4 : ℤ) • x) (boundedWeight_iff.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩) i
    rw [mulVec_smul, mulVec_smul, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul] at this
    exact hLCoprimeFour.dvd_of_dvd_mul_left this
  have t2 : ∀ o x, wt x = pairSupportIndicator o → (L : ℤ) ∣ toFamily2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x) := fun o x hx => hP _ (by
    have := hZetaEqOne ((4 : ℤ) • x) (boundedWeight_iff.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩)
    rw [mulVec_smul, mulVec_smul, ← smul_sub, pairing_smul_left4, pairing_smul_right4] at this
    rw [← zeta_mul_eq_one_of_eq_one S.pure this (2 * L)]; congr 1; ring)
  have bas : ∀ p : SymplecticIndex (g + r), wt (Pi.single p 1) = 0 ∨ ∃ j, p = e3 g r (.inr (.inr j)) ∧
      wt (Pi.single p 1) = Pi.single j 1 := fun p => by
    obtain ⟨p | p | p, rfl⟩ := (e3 g r).surjective p
    · exact .inl (by ext j; simp [wt])
    · exact .inl (by ext j; simp [wt])
    · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  intro i p
  have col : (a - b) i p = (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) i := by simp
  rw [col]
  obtain ⟨o, ho⟩ : ∃ o, wt (Pi.single p 1 : AuxVar2 (g + r)) = pairSupportIndicator o := by
    rcases bas p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := exists_pair_eq_single j; exact ⟨o, h.trans e.symm⟩
  obtain ⟨n, hn⟩ := t1 o _ ho
  obtain ⟨i | j | j, rfl⟩ := (e3 g r).surjective i
  · exact ⟨n i, congrFun hn i⟩
  swap
  · exact ⟨0, (congrFun (hWtDiffZero _) j).trans (mul_zero _).symm⟩
  obtain ⟨o', ho'⟩ := exists_pair_eq_single j
  have hWtLift : wt (weightLift g (pairSupportIndicator o')) = pairSupportIndicator o' := wt_weightVector _
  have lo : (L : ℤ) ∣ toFamily2 (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) (b *ᵥ weightLift g (pairSupportIndicator o')) := by
    by_cases c : wt (Pi.single p 1 : AuxVar2 (g + r)) = pairSupportIndicator o'
    · have := t2 o' _ c
      rw [pairing_eq_pure_add_cross, hWtDiffZero, wt_mulVec_of_adjoint hb, hn, pairing_smul_left4, zero_dotProduct] at this ⊢
      rw [c] at this; rw [hWtLift]
      exact dvd_add (dvd_mul_right _ _) ((dvd_add_right (dvd_mul_right _ _)).1 this)
    obtain ⟨sumIndex, h''⟩ : ∃ sumIndex, wt (Pi.single p 1 + weightLift g (pairSupportIndicator o')) = pairSupportIndicator sumIndex := by
      rw [map_add, hWtLift]
      rcases bas p with h | ⟨j', -, h⟩
      · exact ⟨o', by rw [h, zero_add]⟩
      · obtain ⟨o, e⟩ := exists_pair_eq_single_add (i := j') (i' := j) (by rintro rfl; exact c (h.trans ho'.symm))
        exact ⟨o, by rw [h, ho', e]⟩
    obtain ⟨sumWitness, h1⟩ := t2 _ _ h''
    obtain ⟨baseWitness, h2⟩ := t2 _ _ ho
    obtain ⟨singleWitness, h3⟩ := t2 _ _ hWtLift
    obtain ⟨pairingWitness2, h4⟩ := hPairingDiff (weightLift g (pairSupportIndicator o')) (Pi.single p 1)
    rw [hn, pairing_smul_right4] at h4
    rw [mulVec_add, mulVec_add, add_sub_add_comm, pairing_add_left4, pairing_add_right2, pairing_add_right2, h2, h3, h4] at h1
    exact hLCoprimeTwo.dvd_of_dvd_mul_left ⟨sumWitness - baseWitness - singleWitness + toFamily2 (pp (a *ᵥ weightLift g (pairSupportIndicator o') - b *ᵥ weightLift g (pairSupportIndicator o'))) n - 32 * L * pairingWitness2,
      by linear_combination h1⟩
  rw [pairing_eq_pure_add_cross, hWtDiffZero, wt_mulVec_of_adjoint hb, hn, pairing_smul_left4, zero_dotProduct, hWtLift, ho', dotProduct_single_one, zero_sub] at lo
  exact dvd_neg.1 ((dvd_add_right (dvd_mul_right _ _)).1 lo)

end MixedShimura2.ValuationGaloisDescent
