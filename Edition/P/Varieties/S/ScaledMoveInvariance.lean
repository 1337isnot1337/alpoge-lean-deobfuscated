/- Reading edition
Shows rescaling an invertible matrix by a unit leaves moved homogeneous ideals unchanged,
normalises matrices to integral form with a unit entry, and assembles axioms into
separation by points.
-/

import P.Varieties.V.ValuationModelsOfProjectiveForms
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing SmoothHypersurfaces2
namespace ProjectiveVarieties2.Reduction23
variable {N n d a b : ℕ} {L : Type} [Field L]

def unitSmulGL (t : Lˣ) (g : GL (Fin N) L) : GL (Fin N) L := ⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by simp [smul_smul], by simp [smul_smul]⟩

theorem move_scale_gen_eq (specializeParams4 : SubstitutionLaws) (mv : MoveLaws) {J : Type} {G : J → Poly2 N L} (h : ∀ j, (G j).IsHomogeneous d) (t : Lˣ) (g : GL (Fin N) L) :
    move (unitSmulGL t g) (gen G) = move g (gen G) := by
  have s : ∀ j, subst (unitSmulGL t g).val (G j) = C ((t : L) ^ d) * subst g.val (G j) := fun j => (specializeParams4 N L (G j)).2.2.2.1 t g.val d (h j)
  have s' : ∀ j, subst g.val (G j) = C (((t : L) ^ d)⁻¹) * subst (unitSmulGL t g).val (G j) := fun j => by
    rw [s, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ t.ne_zero), map_one, one_mul]
  rw [← (mv N L ⊥ (unitSmulGL t g)).2.2.2.2.1 J G, ← (mv N L ⊥ g).2.2.2.2.1 J G]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) <;> rintro _ ⟨j, rfl⟩
  · exact Set.mem_of_eq_of_mem (s j) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  · exact Set.mem_of_eq_of_mem (s' j) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

theorem move_scale_eq (specializeParams4 : SubstitutionLaws) (mv : MoveLaws) {J : Ideal (Poly2 N L)} (h : importedIsModel n d a b J) (t : Lˣ) (g : GL (Fin N) L) :
    move (unitSmulGL t g) J = move g J := by
  obtain ⟨ι, G, hG, rfl⟩ : ∃ (ι : Type) (G : ι → Poly2 N L), (∀ j, (G j).IsHomogeneous d) ∧ J = hom_isSaturated (gen G) :=
    ⟨{f : Poly2 N L // f ∈ J ∧ f.IsHomogeneous d}, Subtype.val, fun j => j.2.2,
      Ideal.ext fun f => (h.cut f).trans (by rw [gen, Subtype.range_val_subtype]; rfl)⟩
  rw [← (mv N L (gen G) (unitSmulGL t g)).2.2.2.1, ← (mv N L (gen G) g).2.2.2.1, move_scale_gen_eq specializeParams4 mv hG]

theorem exists_unit_smul_integral_matrix (O : ValuationSubring L) (l : Fin N) (g : GL (Fin N) L) :
    ∃ (t : Lˣ) (M : Matrix (Fin N) (Fin N) O), M.map O.subtype = (unitSmulGL t g).val ∧ ∃ i j, IsUnit (M i j) := by
  have : Nonempty (Fin N) := ⟨l⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin N × Fin N => O.valuation (g.val p.1 p.2)
  have z : g.val p.1 p.2 ≠ 0 := fun z => g.ne_zero (Matrix.ext fun i j => by simpa [z] using hp (i, j))
  have m : ∀ i j, (g.val p.1 p.2)⁻¹ * g.val i j ∈ O := fun i j => by
    obtain ⟨c, e⟩ := (O.valuation_le_iff _ _).1 (hp (i, j))
    rw [← e, mul_comm, mul_inv_cancel_right₀ z]
    exact c.2
  refine ⟨Units.mk0 _ (inv_ne_zero z), .of fun i j => ⟨_, m i j⟩, Matrix.ext fun i j => rfl, p.1, p.2, ?_⟩
  rw [show Matrix.of (fun i j => (⟨_, m i j⟩ : O)) p.1 p.2 = 1 from Subtype.ext (inv_mul_cancel₀ z)]
  exact isUnit_one

theorem exists_field_point_of_canonical (st : SaturationLaws) {J : Ideal (Poly2 N L)} (h : importedIsModel n d a b J) (l : Fin N) : ∃ (k : Type) (_ : Field k) (φ : L →+* k) (x : Fin N → k), On2 J φ x := by
  by_contra n
  obtain ⟨e, he⟩ := (st N L J).2.2.2.2.1 1 (fun k _ φ x o => (n ⟨k, _, φ, x, o⟩).elim) l
  obtain ⟨P, p, q, r⟩ := h.integral L (RingHom.id L)
  refine X_ne_zero l (r _ (p.mem_of_pow_mem e ((q _).2 fun _ => ⟨0, ?_⟩)) (isHomogeneous_X L l))
  simpa only [map_id, mul_one, pow_zero, one_mul] using Ideal.mem_map_of_mem (map (RingHom.id L)) he

theorem holds_of_laws (specializeParams4 : SubstitutionLaws) (st : SaturationLaws) (mv : MoveLaws) (transfer17 : CanonicalMoveTransfer) (vb : ValLaws) (mm : FlatImpliesReduction) (canonical3 : CanonicalRatioExists)
    (hReduction55 : RatioValuationBound2) : ScaledIntegralTransformExists := by
  intro N n d a b e L _ O _ I I' γ g a0 can hCanonAux hPeriodModel fl eq
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e', γ', hCanonical⟩ := hPeriodModel.canonical
  obtain ⟨t, M, hM, hIntegral⟩ := exists_unit_smul_integral_matrix O l g
  obtain ⟨t', M', hM', hMInv⟩ := exists_unit_smul_integral_matrix O l g⁻¹
  have m' : importedIsModel n d a b (hom_isSaturated (I'.map (map O.subtype))) := ((st N O I').2.2.2.2.2.2 L O.subtype).2.2.2.2 n d a b hPeriodModel
  have m : importedIsModel n d a b (hom_isSaturated (I.map (map O.subtype))) := eq ▸ (transfer17 N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := canonical3 N n d a b e e' O L O.subtype I I' γ γ' (unitSmulGL t g) can hCanonical m (by rw [move_scale_eq specializeParams4 mv m', eq])
  obtain ⟨c₁, r'⟩ := canonical3 N n d a b e' e O L O.subtype I' I γ' γ (unitSmulGL t' g⁻¹) hCanonical can m' (by
    rw [move_scale_eq specializeParams4 mv m, eq, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  obtain ⟨h0, h1⟩ := hReduction55 N n d a b e e' L O I I' γ γ' M c₀ can hCanonical hCanonAux hIntegral (hM ▸ r)
  have h2 := (hReduction55 N n d a b e' e L O I' I γ' γ M' c₁ hCanonical can (mm N n d a b O I' hPeriodModel fl) hMInv (hM' ▸ r')).1
  have pr : (unitSmulGL t' g⁻¹).val * (unitSmulGL t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [unitSmulGL, smul_smul, mul_comm]
  have la : O.valuation ((t' : L) * t) ≤ 1 := (O.valuation_le_one_iff _).2 <| by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := exists_field_point_of_canonical st m l
  replace o : On2 I (φ.comp O.subtype) x := (((st N O I).2.2.2.2.2.2 L O.subtype).2.1 k φ x).1.1 (((st N L _).2.2.2.1 k φ x).1.1 o)
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  obtain ⟨midObj, f1, v1⟩ := r k φ x w o ⟨li, sp⟩
  obtain ⟨finalObj, f2, v2⟩ := r' k φ _ _ midObj f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((unitSmulGL t' g⁻¹).val.map φ).mulVec (((unitSmulGL t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hVb := ((vb N n a e O k γ _ x w).2.2 b I can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e O k γ (φ.comp O.subtype) _ _).2.1 finalObj.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using hVb)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  have q' := congrArg O.valuation (φ.injective q)
  rw [map_mul, map_pow] at q'
  have u := h1 a0 (((le_mul_of_one_le_left' h2).trans (q'.trans_le (pow_le_one' la b))).antisymm h0) hPeriodModel
  have hMInvEq : (M⁻¹).map O.subtype = (t : L)⁻¹ • (g⁻¹).val := left_inv_eq_right_inv (a := (unitSmulGL t g).val)
    (by rw [← hM, ← Matrix.map_mul, M.nonsing_inv_mul u, Matrix.map_one _ (map_zero _) (map_one _)]) (unitSmulGL t g).val_inv
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t : L)⁻¹ * (g⁻¹).val i j = M⁻¹ i j := (congrFun (congrFun hMInvEq i) j).symm
  rw [e1, e2]
  exact ⟨(M i j).2, (M⁻¹ i j).2⟩

end ProjectiveVarieties2.Reduction23
