/- Reading edition
Shows ring maps preserve homomorphism and monomial conditions, that admissible weight
permutations are finite, and constructs integral scaled representatives of matched
monomial pairs.
-/

import P.PureShimura.N.NilpotentAdjointAndWeylMonomials
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
variable {g g' s s' : SquareMatrix n R} {w w' : IntLatticeAut l}

theorem map_ad_intertwiner_defect {R' : Type} [CommRing R'] (φ : R →+* R') (g : SquareMatrix n R) (i) : φ.mapMatrix (g * ad H.L R (Pi.single i 1) - ad H.L R (g *ᵥ Pi.single i 1) * g) =
    φ.mapMatrix g * ad H.L R' (Pi.single i 1) - ad H.L R' (φ.mapMatrix g *ᵥ Pi.single i 1) * φ.mapMatrix g := by
  rw [map_sub, map_mul, map_mul, coeff_operator_eigen_eq, coeff_operator_eigen_eq]
  congr 2 <;> ext <;> simp [ad, Matrix.sum_apply]
theorem homRep_map {R' : Type} [CommRing R'] (φ : R →+* R') (h : harm H.L g) : harm H.L (φ.mapMatrix g) :=
  homogeneous_trans fun i => sub_eq_zero.1 (by rw [← map_ad_intertwiner_defect, h, sub_self, map_zero])
theorem monomial_map {R' : Type} [CommRing R'] (φ : R →+* R') (h : WittMultiIndex H w g) : WittMultiIndex H w (φ.mapMatrix g) := fun a b f => by simp [h a b f]
variable (H) in
structure MatchedBasic (w : IntLatticeAut l) (g g' : SquareMatrix n R) : Prop where
  inv : g * g' = 1
  hm : harm H.L g
  mon : WittMultiIndex H w g
  norm2 : ∀ a b k, H.wt b = Pi.single k 1 → H.wt a = w (H.wt b) → g a b = 1
theorem MatchedBasic.map {R' : Type} [CommRing R'] (φ : R →+* R') (h : MatchedBasic H w g g') : MatchedBasic H w (φ.mapMatrix g) (φ.mapMatrix g') :=
  ⟨by rw [← map_mul, h.inv, map_one], homRep_map φ h.hm, monomial_map φ h.mon, fun a b k p q => by simp [h.norm2 a b k p q]⟩
theorem MatchedBasic.comap2 {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] (φ : ∀ i, R →+* A i) (inj : ∀ a, (∀ i, φ i a = 0) → a = 0)
    (h : ∀ i, MatchedBasic H w ((φ i).mapMatrix g) ((φ i).mapMatrix g')) : MatchedBasic H w g g' :=
  have k : ∀ {M N : SquareMatrix n R}, (∀ i, (φ i).mapMatrix (M - N) = 0) → M = N := fun e =>
    sub_eq_zero.1 (Matrix.ext fun a b => inj _ fun i => congrFun₂ (e i) a b)
  ⟨k fun i => by rw [map_sub, map_mul, (h i).inv, map_one, sub_self], homogeneous_trans fun j => k fun i => by rw [map_ad_intertwiner_defect, (h i).hm, sub_self],
    fun a b f => inj _ fun i => (h i).mon a b f, fun a b k p q => sub_eq_zero.1 (inj _ fun i => by
      rw [map_sub, map_one, sub_eq_zero]; exact (h i).norm2 a b k p q)⟩
theorem MatchedBasic.model_hom_ext_of_projection (δ : AdmissibleRing H R) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h : MatchedBasic H w g g') (h' : MatchedBasic H w s s') : g = s ∧ g' = s' := by
  obtain ⟨u, -, e⟩ := SecondAuxIndex.mem_torus_iff.1 (δ.tor (A := ⊤) ((h.hm.inv2 h.inv).mul h'.hm) (SecondAuxIndex.mul_inv_pair (mul_eq_one_comm.1 h.inv) h'.inv)
    (h'.mon.mul_mem_zeroBlock_of_symm (h.mon.inv2 h.inv)) fun _ => trivial)
  replace e : s = g * SecondAuxIndex.torusElement2 H u := by rw [← e, ← mul_assoc, h.inv, one_mul]
  obtain rfl : u = 1 := funext fun k => Units.ext (by
    obtain ⟨b, hb⟩ := δ.standard_statement.base.1 k
    obtain ⟨a, ha⟩ := hw b
    have := h'.norm2 a b k hb ha
    rwa [e, SecondAuxIndex.torusElement2, mul_diagonal, h.norm2 a b k hb ha, one_mul, hb, SecondAuxIndex.unitPow_single] at this)
  rw [SecondAuxIndex.torusElement_one, mul_one] at e
  exact ⟨e.symm, right_inv_eq_right_inv h.inv (e ▸ h'.inv)⟩
variable (H) in
def IsAdmissibleWeightPerm (w : IntLatticeAut l) : Prop := (∀ b, ∃ a, H.wt a = w (H.wt b)) ∧ (∀ b, ∃ a, H.wt a = w.symm (H.wt b)) ∧ ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1
theorem Std.finite_admissible (σ : Std H) : {w | IsAdmissibleWeightPerm H w}.Finite :=
  Set.Finite.of_injOn (f := fun (w : IntLatticeAut l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h => h.1)
    (fun _ _ _ _ e => σ.weight_equiv_ext (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)
theorem Std.ad_bracket_eq_coroot_diagonal (σ : Std H) (h1 : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h2 : ∀ b, ∃ a, H.wt a = w.symm (H.wt b))
    (h : ∀ v, SlotIndex H 1 ⊤ v → 0 ≤ w v ⬝ᵥ 1) : IsAdmissibleWeightPerm H w := by
  have r := SecondAuxIndex.ones_coweight_regular (Λ := ⊤) σ
  have p : ∀ k, SlotIndex H 1 ⊤ (Pi.single k 1) := fun k => ⟨σ.base.1 k, trivial, by simp⟩
  have q : ∀ {w : IntLatticeAut l}, (∀ v, SlotIndex H 1 ⊤ v → SlotIndex H 1 ⊤ (w v)) → ∀ v, SlotIndex H 1 ⊤ v → v ⬝ᵥ 1 ≤ w v ⬝ᵥ 1 := fun {w} h v a => by
    obtain ⟨b, rfl⟩ := a.1
    have z := (σ.base.2 b).resolve_right fun c => a.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
    conv_rhs => rw [pi_eq_sum_univ' (H.wt b), map_sum, sum_dotProduct]
    exact Finset.sum_le_sum fun k _ => by
      rw [map_zsmul, smul_dotProduct]; exact mul_le_mul_of_nonneg_left (h _ (p k)).2.2 (z k)
  have a1 : ∀ v, SlotIndex H 1 ⊤ v → SlotIndex H 1 ⊤ (w v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.degree_blockSum_ge r (h1 b) trivial ((map_ne_zero_iff w w.injective).2 a.discriminant_ne_zero_of_adjoint)).resolve_right fun c => (h _ a).not_gt (by simpa using c.2.2)
  have a2 : ∀ v, SlotIndex H 1 ⊤ v → SlotIndex H 1 ⊤ (w.symm v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.degree_blockSum_ge r (h2 b) trivial ((map_ne_zero_iff _ w.symm.injective).2 a.discriminant_ne_zero_of_adjoint)).resolve_right fun c => a.not_slotIndex_and_neg (by simpa using a1 _ c)
  refine ⟨h1, h2, fun v => ?_⟩
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_zsmul, smul_dotProduct, smul_dotProduct, le_antisymm (q a1 _ (p k)) (by simpa using q a2 _ (a1 _ (p k)))]
theorem exists_weight_preimage [Nontrivial R] (h : WittMultiIndex H w g) (e : g * g' = 1) (b) : ∃ a, H.wt a = w (H.wt b) :=
  (SecondAuxIndex.exists_ne_zero_of_mul_eq_one e b).imp fun a f => not_not.1 (mt (h a b) f)
theorem IsGoodRing.exists_weyl_representative_of_homogeneous {k : Type} [Field k] {g g' : SquareMatrix n k} (γ : IsGoodRing H k) (δ : AdmissibleRing H k) (μ : ControlAssignment H k) (hm : harm H.L g) (e : g * g' = 1) :
    ∃ w, IsAdmissibleWeightPerm H w ∧ ∃ s s', MatchedBasic H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := by
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.exists_upper_conj_weight_monomial (Λ := ⊤) μ (SecondAuxIndex.ones_coweight_regular γ.standard_statement) hm e (fun _ _ _ a => (a trivial).elim)
    (mem_stabilizer_iff_entries_zero.2 fun _ _ _ a => (a trivial).elim)
  obtain ⟨ω, hOmegaSpec, hOmegaRelation⟩ := γ.standard_statement.mem_transporter_of_generators ⊤ 1 fun k => w (Pi.single k 1) ⬝ᵥ 1
  obtain ⟨s, s1, w', s2, rfl⟩ := γ.exists_monomial_of_lattice hOmegaSpec
  obtain ⟨u', hUInvMem, hUMulInv, -⟩ := γ.G_le_units (upper_le_G u1)
  obtain ⟨r, -, r2, -⟩ := γ.G_le_units (mul_mem (upper_le_G v1) s1)
  have h1 := h.mul s2
  have e1 := SecondAuxIndex.mul_inv_pair (SecondAuxIndex.mul_inv_pair hUMulInv e) r2
  rw [← mul_assoc (u * g)] at e1
  choose b hb using γ.standard_statement.base.1
  choose a ha using fun j => SecondAuxIndex.exists_ne_zero_of_mul_eq_one e1 (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v * s) (a j) (b j) * z j = 1 :=
    ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (mul_mem (upper_le_G v1) s1) (T_le_G (SecondAuxIndex.torusElement_mem_torus z))
  obtain ⟨t, t2, hTMulInv, -⟩ := γ.G_le_units t1
  have h2 : WittMultiIndex H (w'.trans w) _ := h1.mul (SecondAuxIndex.torus_weight_preserving (SecondAuxIndex.torusElement_mem_torus z))
  have e2 := SecondAuxIndex.mul_inv_pair (SecondAuxIndex.mul_inv_pair hUMulInv e) hTMulInv
  have hTripleProduct := ((γ.G_le_heightSubmodule (upper_le_G u1)).1.mul hm).mul (γ.G_le_heightSubmodule t1).1
  rw [← mul_assoc (u * g), ← mul_assoc (u * g)] at e2 hTripleProduct
  have hInverseRelation := exists_weight_preimage (h2.inv2 e2) (mul_eq_one_comm.1 e2)
  refine ⟨_, γ.standard_statement.ad_bracket_eq_coroot_diagonal (exists_weight_preimage h1 e1) hInverseRelation fun y p => (hOmegaRelation y p).trans_eq ?_, _, _, ⟨e2, hTripleProduct, h2, fun i j c p q => ?_⟩, ?_⟩
  · show w' y ⬝ᵥ _ = w (w' y) ⬝ᵥ 1
    conv_rhs => rw [pi_eq_sum_univ' (w' y), map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
  · have hWeightNeZero : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c)      (p.trans (hb c).symm) hWeightNeZero
    obtain rfl : a c = i := by_contra fun f => ha c (h1.mapVector hWeightNeZero q _ f)
    rw [SecondAuxIndex.torusElement2, mul_diagonal, p, SecondAuxIndex.unitPow_single, hz]
  · have := mul_mem (conj_mem_group_of_weight_permutation δ (hTripleProduct.inv2 e2) (mul_eq_one_comm.1 e2) (h2.inv2 e2) hInverseRelation (fun _ _ => AddSubgroup.mem_top _) hUInvMem) t2
    rwa [mul_assoc (u * g), mul_assoc (u * g), mul_assoc, mul_assoc (u * g), hTMulInv, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 hUMulInv,
      one_mul] at this

open TensorProduct in
theorem Std.matchedBasic_rat_of_charZero (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) {K : Type} [Field K] [CharZero K] {t t' : SquareMatrix n K} (s : MatchedBasic H w t t') :
    ∃ g g' : SquareMatrix n ℚ, MatchedBasic H w g g' := by
  obtain ⟨c, hc⟩ := SecondAuxIndex.exists_factorial_threshold σ
  obtain ⟨e1, e2⟩ := MatchedBasic.model_hom_ext_of_projection ((hc c le_rfl ℚ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).map (algebraMap ℚ (K ⊗[ℚ] K))) hw
    (s.map Algebra.TensorProduct.includeLeftRingHom) (s.map (Algebra.TensorProduct.includeRight (R := ℚ)).toRingHom)
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have q : ∀ a : K, a ⊗ₜ[ℚ] (1 : K) = 1 ⊗ₜ a → algebraMap ℚ K (f a) = a := fun a e => by
    simpa [show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, Algebra.smul_def] using
      congrArg (fun z => TensorProduct.lid ℚ K (f.rTensor K z)) e
  refine ⟨t.map f, t'.map f, MatchedBasic.comap2 (fun _ : Unit => algebraMap ℚ K) (fun a e => (map_eq_zero _).1 (e ())) fun _ => ?_⟩
  rwa [show (algebraMap ℚ K).mapMatrix (t.map f) = t from Matrix.ext fun a b => q _ (congrFun₂ e1 a b),
    show (algebraMap ℚ K).mapMatrix (t'.map f) = t' from Matrix.ext fun a b => q _ (congrFun₂ e2 a b)]
theorem Std.matchedBasic_rat_of_large_char (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (h : ∀ c : ℕ, ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : SquareMatrix n k, MatchedBasic H w g g') : ∃ g g' : SquareMatrix n ℚ, MatchedBasic H w g g' := by
  choose k inst u g g' h using h
  obtain ⟨p, hp, -, d⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal (∀ c, k c)) ((nonZeroDivisors ℤ).map (Int.castRingHom _))
    (Set.disjoint_left.2 (by
      rintro _ a ⟨z, b, rfl⟩
      exact (det_unit_and_eq_inv_mul_vec (u z.natAbs) (nonZeroDivisors.ne_zero b) le_rfl).ne_zero (congrFun (Ideal.mem_bot.1 a) _)))
  let K := FractionRing ((∀ c, k c) ⧸ p)
  let φ := (algebraMap _ K).comp (Ideal.Quotient.mk p)
  have : CharZero K := charZero_of_inj_zero fun z e => by_contra fun f => Set.disjoint_left.1 d (Ideal.Quotient.eq_zero_iff_mem.1
    (IsFractionRing.to_map_eq_zero_iff.1 ((map_natCast φ z).trans e))) ⟨z, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast f), map_natCast _ z⟩
  exact σ.matchedBasic_rat_of_charZero hw ((MatchedBasic.comap2 (g := of fun a b c => g c a b) (g' := of fun a b c => g' c a b) (Pi.evalRingHom k) (fun _ => funext) h).map φ)
def smulIntCast (r : R) (δ : SquareMatrix n ℤ) : SquareMatrix n R := r • δ.map (Int.cast : ℤ → R)
theorem map_scaledIntMatrix {R' : Type} [CommRing R'] (φ : R →+* R') (r : R) (δ : SquareMatrix n ℤ) : φ.mapMatrix (smulIntCast r δ) = smulIntCast (φ r) δ := by
  ext; simp [smulIntCast]
theorem MatchedBasic.patchState {N : ℤ} {δ δ' : SquareMatrix n ℤ} (hPos13 : N ≠ 0) (h : MatchedBasic H w (smulIntCast (N : ℚ)⁻¹ δ) (smulIntCast (N : ℚ)⁻¹ δ')) {r : R} (e : N * r = 1) :
    MatchedBasic H w (smulIntCast r δ) (smulIntCast r δ') := by
  have k : ∀ {R : Type} [CommRing R] {r : R}, N * r = 1 → ∃ φ : Localization.Away N →+* R, φ (IsLocalization.Away.invSelf N) = r :=
    fun {R} _ r e => ⟨IsLocalization.Away.lift N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e), (IsUnit.of_mul_eq_one r e).mul_left_cancel (by
      rw [e, ← map_intCast (IsLocalization.Away.lift (S := Localization.Away N) N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e)), ← map_mul,
        ← eq_intCast (algebraMap ℤ (Localization.Away N)), IsLocalization.Away.mul_invSelf, map_one])⟩
  obtain ⟨φ, rfl⟩ := k e
  obtain ⟨ψ, f⟩ := k (mul_inv_cancel₀ (Int.cast_ne_zero.2 hPos13 : (N : ℚ) ≠ 0))
  rw [← map_scaledIntMatrix, ← map_scaledIntMatrix]
  refine (MatchedBasic.comap2 (fun _ : Unit => ψ) (fun a z => ?_) fun _ => by rwa [map_scaledIntMatrix, map_scaledIntMatrix, f]).map φ
  obtain ⟨⟨b, t⟩, q⟩ := IsLocalization.surj (Submonoid.powers N) a
  have := congrArg ψ q
  rw [map_mul, z (), zero_mul, eq_intCast, map_intCast, eq_comm, Int.cast_eq_zero] at this
  exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 (q.trans (by rw [this, map_zero]))
theorem Std.fix_advice (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) : ∃ c₀, ∀ c : ℕ, c₀ ≤ c → ∃ δ δ' : SquareMatrix n ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : SquareMatrix n k, MatchedBasic H w g g') →
      ∀ (R : Type) [CommRing R] (r : R), c.factorial * r = 1 → MatchedBasic H w (smulIntCast r δ) (smulIntCast r δ') := by
  by_cases h : ∃ g g' : SquareMatrix n ℚ, MatchedBasic H w g g'
  · obtain ⟨g, g', h⟩ := h
    obtain ⟨c₀, hc⟩ := Finite.exists_le fun p : Fin n × Fin n => (g p.1 p.2).den + (g' p.1 p.2).den
    refine ⟨c₀, fun c e => ?_⟩
    have k : ∀ g : SquareMatrix n ℚ, (∀ a b, (g a b).den ≤ c) → ∃ δ, smulIntCast ((c.factorial : ℤ) : ℚ)⁻¹ δ = g := fun g p => by
      choose z hz using fun a b => Nat.dvd_factorial (g a b).den_pos (p a b)
      refine ⟨of fun a b => (g a b).num * z a b, Matrix.ext fun a b => ?_⟩
      show _ * (((g a b).num * z a b : ℤ) : ℚ) = _
      rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast c.factorial_ne_zero), hz a b]
      push_cast
      rw [mul_right_comm, Rat.den_mul_eq_num]
    obtain ⟨δ, rfl⟩ := k g fun a b => (le_of_add_le_left (hc (a, b))).trans e
    obtain ⟨δ', rfl⟩ := k g' fun a b => (le_of_add_le_right (hc (a, b))).trans e
    exact ⟨δ, δ', fun _ R _ r f => h.patchState (by exact_mod_cast c.factorial_ne_zero) (by exact_mod_cast f)⟩
  · obtain ⟨c₀, hc⟩ := not_forall.1 (mt (σ.matchedBasic_rat_of_large_char hw) h)
    exact ⟨c₀, fun c e => ⟨0, 0, fun ⟨k, i, u, s⟩ =>
      (hc ⟨k, i, isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial e)) u, s⟩).elim⟩⟩

theorem domain_automorphism_properties3 : domainAutomorphismProperties := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.std_properties
  obtain ⟨c2, h2⟩ := exists_controlAssignment_of_factorial_unit (H := H)
  have := σ.finite_admissible.to_subtype
  choose finiteness_branch_of_auxiliary_results D D' hD using fun w : {w | IsAdmissibleWeightPerm H w} => σ.fix_advice w.2.1
  obtain ⟨uniformBound, h4⟩ := Finite.exists_le finiteness_branch_of_auxiliary_results
  obtain ⟨c, e1, e2, hUniformLeC⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ ∀ w, finiteness_branch_of_auxiliary_results w ≤ c := ⟨c1 + c2 + uniformBound, by omega, by omega, fun w => (h4 w).trans le_add_self⟩
  refine ⟨c, c0.trans_le e1, fun _ => ⟨((Set.toFinite {w : {w | IsAdmissibleWeightPerm H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : SquareMatrix n k, MatchedBasic H w.1 g g'}).image fun w => D w c (hUniformLeC w)).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c (hUniformLeC w) a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [smulIntCast, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : SquareMatrix n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = smulIntCast r d * k := fun d k => by
    rw [smulIntCast, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, K_eq_G_top γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c (hUniformLeC w) a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.mem_lieAut_of_mem_G b).1, s.hm.mul (γ.mem_lieAut_of_mem_G b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, hWSpec, s, s', s1, s2⟩ := (γ.map φ).exists_weyl_representative_of_homogeneous (δ.map φ) (h2 c e2 _ u) (homRep_map φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, hWSpec⟩ c (hUniformLeC _) ⟨_, _, u, _, _, s1⟩ R r hr
  have hLift := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.inv2 t.inv).mul h.2) (SecondAuxIndex.mul_inv_pair (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (MatchedBasic.model_hom_ext_of_projection (δ.map φ) hWSpec.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, hWSpec⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, hLift, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', hKInvMem, hKMulInv, -⟩ := γ.G_le_units b
  have hProductMem := mul_mem hLift hKInvMem
  rw [mul_assoc, mul_assoc, hKMulInv, mul_one] at hProductMem
  have hMappedRelation := (γ.map φ).weight_perm_mem_weyl (δ.map φ) (map_mem_group φ γ.two hProductMem) (monomial_map φ ((t.mon.inv2 t.inv).mul (hD _ c (hUniformLeC _) a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.weyl_eq_one_of_preserves_positive (SecondAuxIndex.ones_coweight_regular σ) hMappedRelation fun z p =>
    ⟨(σ.weyl_preserves_weights_and_lattice hMappedRelation).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (hWSpec.2.2 _)))⟩) y)
  rfl

end PureShimura2.FiniteGrowthAlgebra
