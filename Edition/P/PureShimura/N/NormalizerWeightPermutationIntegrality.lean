/- Reading edition
Shows that a matrix with a weight-compatible multi-index induces a weight permutation,
which is unique for invertible matrices. Also bounds coefficients through valuations of
columns and proves integrality of twisted normalizer quotients.
-/

import P.PureShimura.L.LangSolvabilityAndTwistedConjugation
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ : AuxVar2 l} {F : Type} [Field F] {O : ValuationSubring F} {v u : Fˣ} {g g' : SquareMatrix n F} {r s : ℤ}
  {i j : Fin n} {a : Fin n → ℤ}
variable (H) in
def HasPermutationRepresentative (g : SquareMatrix n F) (π : Equiv.Perm (Fin n)) : Prop := ∃ w, WittMultiIndex H w g ∧ ∀ j, H.wt (π j) = w (H.wt j) ∧ (H.wt j = 0 → π j = j)
theorem exists_weight_perm (γ : TaggedIndex H F) {w} (h : g ∈ G H Λ ⊤) (m : WittMultiIndex H w g) : ∃ π, HasPermutationRepresentative H g π := by
  choose f hf using fun j => show ∃ i, H.wt i = w (H.wt j) ∧ (H.wt j = 0 → i = j) from (em (H.wt j = 0)).elim
    (fun z => ⟨j, by rw [z, map_zero], fun _ => rfl⟩) fun z => (m.ex γ h j).imp fun _ k => ⟨k.1, fun y => (z y).elim⟩
  refine ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun i j e => ?_), w, m, hf⟩
  have := w.injective ((hf i).1.symm.trans (e ▸ (hf j).1))
  exact (em (H.wt i = 0)).elim (fun z => ((hf i).2 z).symm.trans (e.trans ((hf j).2 (this ▸ z)))) (H.one i j this)
theorem weight_perm_unique {π π'} (e : g * g' = 1) (h : HasPermutationRepresentative H g π) (h' : HasPermutationRepresentative H g π') : π = π' := Equiv.ext fun j => by
  obtain ⟨⟨w, a, b⟩, w', a', b'⟩ := And.intro h h'
  obtain ⟨i, z⟩ := exists_ne_zero_of_mul_eq_one e j
  refine (em (H.wt j = 0)).elim (fun f => ((b j).2 f).trans ((b' j).2 f).symm) fun f => H.one _ _ ?_
    ((b j).1 ▸ (map_ne_zero_iff w w.injective).2 f)
  rw [(b j).1, (b' j).1, ← not_not.1 (mt (a i j) z), ← not_not.1 (mt (a' i j) z)]
theorem blockMinGram (σ : Std H) : ∃ D : ℕ, 0 < D ∧ ∀ r : Fin n → ℤ, ∃ x, ∑ j, (D * r j + H.wt j ⬝ᵥ x) • H.wt j = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin l) (Fin l) ℤ, ∀ x, M *ᵥ x = ∑ a, (H.wt a ⬝ᵥ x) • H.wt a :=
    ⟨of fun k k' => ∑ a, H.wt a k * H.wt a k', fun x => funext fun k => by
      simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
  refine ⟨M.det.natAbs, Int.natAbs_pos.2 fun z => ?_, fun r => ?_⟩
  · obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    exact x0 (eq_zero_of_sum_sq_heights_zero σ (by simpa only [hM, sum_dotProduct, sq, smul_dotProduct, smul_eq_mul, zero_dotProduct] using congrArg (· ⬝ᵥ x) e))
  obtain ⟨s, e⟩ := Int.dvd_natAbs.2 (dvd_refl M.det)
  refine ⟨-(s • M.adjugate *ᵥ ∑ j, r j • H.wt j), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← hM, mul_smul, ← Finset.smul_sum]
  rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, e, mul_comm, add_neg_cancel]
theorem hPythag {κ β : ℝ} (k : 0 < κ) (b : 0 ≤ β) (f : (Fin l → ℤ) →+ ℝ) (h : ∑ j, a j • H.wt j = 0)
    (c : ∀ j, |a j * κ + f (H.wt j)| ≤ β * κ) (j) : -(n * β) ≤ a j := by
  have e := congrArg f h
  simp only [map_sum, map_zsmul, map_zero] at e
  simp only [zsmul_eq_mul] at e
  have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => sq_le_sq' (abs_le.1 (c j)).1 (abs_le.1 (c j)).2
  rw [Finset.sum_congr rfl fun j _ => show _ = (a j * κ) ^ 2 + f (H.wt j) ^ 2 + 2 * κ * (a j * f (H.wt j)) by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, e, mul_zero, add_zero, Finset.card_fin, nsmul_eq_mul] at this
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 j.pos
  refine le_of_mul_le_mul_right (((neg_mul _ _).trans_le (abs_le_of_sq_le_sq' ?_ (by positivity)).1)) k
  nlinarith [(Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)).trans this, sq_nonneg (f (H.wt j)),
    mul_le_mul_of_nonneg_right n1 (show 0 ≤ n * (β * κ) ^ 2 by positivity)]
variable (O v) in
def approxClosure (g : SquareMatrix n F) (j : Fin n) (r : ℤ) : Prop := (∀ i, g i j * (v ^ (-r)).1 ∈ O) ∧ ∃ i, ∃ y ∈ O, g i j * y = (v ^ r).1
theorem approxClosure.mul (h : approxClosure O v g i r) (b : u ∈ O.toSubring.toSubmonoid.units) (e : ∀ c, g' c j = g c i * ((v ^ s).1 * u)) :
    approxClosure O v g' j (r + s) := by
  refine ⟨fun c => ?_, h.2.imp fun c ⟨y, p, q⟩ => ⟨y * u⁻¹.1, mul_mem p b.2, ?_⟩⟩
  · convert mul_mem (h.1 c) b.1 using 1
    rw [e, mul_assoc, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, show s + -(r + s) = -r by ring, mul_assoc]
    rfl
  · rw [e, mul_mul_mul_comm, q, Units.mul_inv_cancel_right, _root_.zpow_add, Units.val_mul]
variable (φ : IsUniformizer2 O v)
include φ
theorem approxClosure.le (h : approxClosure O v g j r) (h' : approxClosure O v g j s) : r ≤ s := by
  obtain ⟨i, y, p, q⟩ := h'.2
  have := mul_mem (h.1 i) p
  rw [mul_right_comm, q, ← Units.val_mul, ← _root_.zpow_add] at this
  have := (φ.pow _).1 this
  omega
theorem exists_column_order_dvd {D : ℤ} (e : g * g' = 1) (h : ∀ i, g i j ≠ 0 → ∃ r, ∃ u ∈ O.toSubring.toSubmonoid.units, g i j = (v ^ (D * r)).1 * u) :
    ∃ r, approxClosure O v g j (D * r) := by
  classical
  choose! r u a b using h
  obtain ⟨i, m, k⟩ := (Finset.univ.filter (g · j ≠ 0)).exists_min_image (D * r ·) ((exists_ne_zero_of_mul_eq_one e j).imp fun i z => by simpa using z)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m k
  refine ⟨r i, fun c => (eq_or_ne (g c j) 0).elim (fun z => by simp [z]) fun z => ?_, i, (u i)⁻¹.1, (a i m).2, by
    rw [b i m, Units.mul_inv_cancel_right]⟩
  rw [b c z, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
  exact mul_mem ((φ.pow _).2 (by have := k c z; omega)) (a c z).1
variable (γ : degreeFactor3 H O.toSubring) (h : g ∈ G H Λ ⊤) (c : ∀ j, H.wt j ≠ 0 → approxClosure O v g j (a j))
include γ h c
theorem opposite_coeff_add_nonpos (i0 : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : a i + a j ≤ 0 := by
  have δ := (γ.map O.toSubring.subtype).d.toTaggedIndex
  have k := partitionEntropy (mul_nonsing_inv _ γ.d.killingMatrix2) i i
  rw [Matrix.mul_apply, one_apply_eq, Finset.sum_eq_single j (fun b _ f => mul_eq_zero_of_left (by
    have := killingMatrix_mulVec_apply_eq_zero (R := O.toSubring) (a := i) (single_mem_supportedOn (H := H) (S := {H.wt b}) rfl) fun z => f (H.one j b
      ((eq_neg_of_add_eq_zero_right e).trans z) (wt_ne_zero_of_add_eq_zero e i0)).symm
    rwa [mulVec_single_one] at this) _) (by simp)] at k
  have : killingMatrix2 H.L F i j * (v ^ (-a i + -a j)).1 ∈ O := by
    rw [← (isHomogeneous_of_mem δ h).killingMatrix2 (inv_mem_and_mul_inv_eq_one δ h).2.1]
    simp only [Matrix.mul_apply, Finset.sum_mul, transpose_apply, _root_.zpow_add, Units.val_mul]
    refine sum_mem fun x _ => sum_mem fun y _ => ?_
    convert mul_mem (mul_mem ((c i i0).1 y) ((c j (wt_ne_zero_of_add_eq_zero e i0)).1 x)) (show killingMatrix2 H.L F y x ∈ O from intCast_mem _ _) using 1
    ring
  have := mul_mem this ((killingMatrix2 H.L O.toSubring)⁻¹ j i).2
  rw [mul_right_comm, show killingMatrix2 H.L F i j * _ = 1 from congrArg Subtype.val k, one_mul] at this
  have := (φ.pow _).1 this
  omega
theorem twisted_normalizer_mem_integral (z : ∑ j, a j • H.wt j = 0) (τ : F →+* F) (t : ∀ x ∈ O, τ x ∈ O) (b : u ∈ O.toSubring.toSubmonoid.units)
    (f : Units.map τ v = u * v) (m : g⁻¹ * g.map τ ∈ N H Λ ⊤) : g⁻¹ * g.map τ ∈ N H Λ O.toSubring := by
  have δ := (γ.map O.toSubring.subtype).d
  obtain ⟨q, s, s1, w, s2, e⟩ := weyl_rep_coweight_factor φ γ (δ.mem_goodSet_of_mem_N m)
  obtain ⟨π, w, s2, hPermutationSpec⟩ := exists_weight_perm δ.toTaggedIndex (mem_G_of_le le_top s1) s2
  obtain ⟨hFrame2, -, hActionSpec⟩ := inv_mem_and_mul_inv_eq_one δ.toTaggedIndex s1
  have hTauZpow : ∀ r : ℤ, τ (v ^ r).1 = (v ^ r).1 * (u ^ r).1 := fun r => by
    rw [← Units.val_mul, ← mul_zpow, mul_comm, ← f, ← map_zpow]; rfl
  have k : ∀ j, H.wt j ≠ 0 → a j = a (π j) + H.wt (π j) ⬝ᵥ q := fun j hWeightNeZero => by
    have hMulEntryEq : ∀ (M : SquareMatrix n F) x, (M * s) x j = M x (π j) * s (π j) j := fun M x => Matrix.mul_apply.trans
      (Finset.sum_eq_single _ (fun y _ k => by rw [s2.mapVector hWeightNeZero (hPermutationSpec j).1 y k, mul_zero]) (by simp))
    have c1 := (c (π j) ((hPermutationSpec j).1 ▸ (map_ne_zero_iff w w.injective).2 hWeightNeZero)).mul (g' := g.map τ) (j := j) (s := H.wt (π j) ⬝ᵥ q)
      (u := Units.mkOfMulEqOne (s (π j) j) (s⁻¹ j (π j)) (by rw [mul_comm, ← hMulEntryEq, hActionSpec, one_apply_eq]))
      ⟨SecondAuxIndex.G_entries_mem γ.d.two s1 _ _, SecondAuxIndex.G_entries_mem γ.d.two hFrame2 _ _⟩ fun x => by
        rw [← mul_mul_cancel_left (inv_mem_and_mul_inv_eq_one δ.toTaggedIndex h).2.1 (g.map τ), e, ← mul_assoc, hMulEntryEq, WeightedLieData.scale2, mul_diagonal, mul_assoc]; rfl
    have c2 : approxClosure O v (g.map τ) j (a j) := ⟨fun x => (mul_unit_mem_iff (A := O.toSubring) (zpow_mem b (-a j))).1 (by
      rw [mul_assoc, ← hTauZpow, map_apply, ← map_mul]; exact t _ ((c j hWeightNeZero).1 x)), (c j hWeightNeZero).2.imp fun x ⟨y, p, q⟩ =>
        ⟨τ y * (u ^ a j)⁻¹.1, mul_mem (t y p) (zpow_mem b _).2, by
          rw [← mul_assoc, map_apply, ← map_mul, q, hTauZpow, Units.mul_inv_cancel_right]⟩⟩
    exact (c2.le φ c1).antisymm (c1.le φ c2)
  have hDotProductEq := congrArg (· ⬝ᵥ q) z
  have hMappedDotProductEq := congrArg (w · ⬝ᵥ q) z
  simp only [map_sum, map_zsmul, map_zero, sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
    ← fun j => (hPermutationSpec j).1] at hDotProductEq hMappedDotProductEq
  rw [Finset.sum_congr rfl fun j _ => show _ = (fun i => a i * H.wt i ⬝ᵥ q + (H.wt i ⬝ᵥ q) ^ 2) (π j) by
    by_cases y : H.wt j = 0
    · simp [(hPermutationSpec j).2 y, y]
    · rw [k j y]; ring, Equiv.sum_comp π fun i => a i * H.wt i ⬝ᵥ q + (H.wt i ⬝ᵥ q) ^ 2, Finset.sum_add_distrib, hDotProductEq, zero_add] at hMappedDotProductEq
  rw [eq_zero_of_sum_sq_heights_zero γ.d.standard_statement hMappedDotProductEq, coweight_zero_eq_one, one_mul] at e
  exact ⟨e ▸ s1, m.2⟩
omit φ γ h c

theorem norm2 : LatticeModel.GaloisEquivThetaRatios := fun s => by
  have σ := s.hH.1
  obtain ⟨c0, c1, h0⟩ := σ.std_properties
  obtain ⟨D, hDPos, hD⟩ := blockMinGram σ
  refine ⟨s.s.N.factorial * D, c0 + s.s.N, by positivity, fun p e hPrimeCondition hp F E hTransfer Λ ϱ B tor hTorusCondition => ?_⟩
  subst hPrimeCondition
  obtain ⟨-, -, -, -, hBaseSpec⟩ := hTransfer.base
  have pr := E.basics2.2.2.2.2.1
  have u := wittAdditionPullback E (N := c0.factorial) (pr.coprime_iff_not_dvd.2 fun z => (pr.dvd_factorial.1 z).not_gt (by omega)).symm
  have γ : degreeFactor3 e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ u).1, (h0 c0 le_rfl _ u).2⟩
  have rightData := degreeFactor_extension E γ
  have mappedRightData := rightData.map F.subtype
  have δ := mappedRightData.d.toTaggedIndex
  have φ := isUniformizer_of_dvr E.basics2.2.1
  have hTwistedProductMem : ∀ t ∈ T e.H (⊤ : Subring ℂ), ∀ τ, e.EquivariantBasisChanges τ → (ϱ * t)⁻¹ * (ϱ * t).map τ ∈ weylRepresentativeSet e.H Λ ⊤ := fun t a τ i => by
    obtain ⟨t', b, c⟩ := SecondAuxIndex.T_le_units a
    rw [Matrix.mul_inv_rev, inv_eq_right_inv c, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    exact weylRepresentativeSet.mul (weylRepresentativeSet.tor b) (weylRepresentativeSet.mul (mappedRightData.d.mem_goodSet_of_mem_N (tor.2.2 τ i)) (weylRepresentativeSet.tor (torus_map_mem (τ : ℂ →+* ℂ) (fun _ _ => trivial) a)))
  choose k hk using σ.base.1
  choose r hr using exists_ne_zero_of_mul_eq_one (inv_mem_and_mul_inv_eq_one δ tor.1).2.1
  obtain ⟨t, t1, t2, hEntriesAlgebraic⟩ : ∃ t ∈ T e.H (⊤ : Subring ℂ), (∀ i, (ϱ * t) (r (k i)) (k i) = 1) ∧ ∀ i j, IsAlgebraic e.K ((ϱ * t) i j) := by
    have al : ∀ i j, ϱ i j ∈ algebraicClosure e.K ℂ := fun i j => mem_algebraicClosure_iff.2 ((tor.2.1 i j).elim fun P a =>
      ⟨P.map (Subfield.inclusion inf_le_left), Polynomial.map_ne_zero a.1, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact a.2⟩)
    refine ⟨_, torusElement_mem_torus fun i => (Units.mk0 _ (hr (k i)))⁻¹, fun i => ?_, fun i j => mem_algebraicClosure_iff.1 ?_⟩
    · rw [torusElement2, mul_diagonal, hk, unitPow_single]; exact mul_inv_cancel₀ (hr _)
    rw [torusElement2, mul_diagonal]
    exact mul_mem (al i j) (selectCoordinateBlock_mem (S := (algebraicClosure e.K ℂ).toSubmonoid.units)
      (fun i => ⟨(algebraicClosure e.K ℂ).inv_mem (al _ _), al _ _⟩) _).1
  obtain ⟨g1, g2, hProductSpec⟩ := inv_mem_and_mul_inv_eq_one δ (mul_mem tor.1 (SecondAuxIndex.T_le_G t1))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (ℂ ≃+* ℂ), ∀ τ, τ ∈ Γ ↔ e.EquivariantBasisChanges τ ∧ ∀ a ∈ e.K, τ a = a :=
    ⟨{ carrier := {τ | e.EquivariantBasisChanges τ ∧ ∀ a ∈ e.K, τ a = a}
       one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
       mul_mem' := fun {a b} p q => ⟨fun x => (p.1 (b x)).trans (q.1 x), fun x m => (congrArg a (q.2 x m)).trans (p.2 x m)⟩
       inv_mem' := fun {a} p => ⟨fun x => (p.1 _).symm.trans (congrArg _ (a.apply_symm_apply x)),
         fun x m => a.symm_apply_eq.2 (p.2 x m).symm⟩ }, fun _ => Iff.rfl⟩
  have hGammaProductMem := fun τ : Γ => hTwistedProductMem t t1 τ.1 ((hΓ _).1 τ.2).1
  choose π hπ using fun τ : Γ => exists_weight_perm δ (hGammaProductMem τ).1 (hGammaProductMem τ).2.choose_spec.1
  have hRootCondition := fun i j => hTransfer.root _ (dvd_mul_right _ D) Γ _ (MonoidHom.mk' π fun a b => weight_perm_unique (inv_mem_and_mul_inv_eq_one δ (hGammaProductMem _).1).2.1 (hπ _) (by
    obtain ⟨⟨w, p, q⟩, w', p', q'⟩ := And.intro (hπ a) (hπ b)
    refine ⟨w'.trans w, ?_, fun j => ⟨(q _).1.trans (congrArg w (q' j).1), fun z => (congrArg (π a) ((q' j).2 z)).trans ((q j).2 z)⟩⟩
    convert p.mul (g' := Matrix.map _ a.1) fun i j f => (congrArg a.1 (p' i j f)).trans (map_zero _) using 1
    rw [Matrix.map_mul (L := (ϱ * t)⁻¹), mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one a.1 g2)]
    rfl)) hΓ (by rw [Nat.card_perm, Nat.card_fin]) _ (hEntriesAlgebraic i j) fun τ (z : π τ = 1) => by
      obtain ⟨w, p, q⟩ := hπ τ
      obtain ⟨y, -, f⟩ := mem_torus_iff.1 (mappedRightData.d.tor (A := ⊤) (isHomogeneous_of_mem δ (hGammaProductMem τ).1) (inv_mem_and_mul_inv_eq_one δ (hGammaProductMem τ).1).2.1
        (fun i j f => p i j fun y => f (sub_eq_zero.2 (by rw [y, ← (q j).1, z]; rfl))) fun _ => trivial)
      replace f := (mul_mul_cancel_left g2 _).symm.trans (congrArg _ f)
      obtain rfl : y = 1 := funext fun i => Units.ext (by
        have := partitionEntropy f (r (k i)) (k i)
        rwa [map_apply, torusElement2, mul_diagonal, t2, map_one, one_mul, hk, unitPow_single, eq_comm] at this)
      exact partitionEntropy (f.trans (by rw [torusElement_one, mul_one])) i j
  rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at hRootCondition
  obtain ⟨g, hg⟩ : ∃ g : SquareMatrix _ F, g.map F.subtype = ϱ * t := ⟨of fun i j => ⟨_, (hRootCondition i j).1⟩, rfl⟩
  have hMappedProductSpec := mem_of_map_mem rightData F.subtype (hg ▸ mul_mem tor.1 (SecondAuxIndex.T_le_G t1))
  have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
  have hValuationZpow : ∀ z : ℤ, e.v.ν (F.subtype (E.v ^ z).1) = e.v.ν (F.subtype E.v.1) ^ z := fun z => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  choose a ha using fun j => exists_column_order_dvd φ (j := j) (D := D) (inv_mem_and_mul_inv_eq_one rightData.d.toTaggedIndex hMappedProductSpec).2.1 fun i z => by
    obtain ⟨x, f⟩ := (hRootCondition i j).2 (hg ▸ (map_ne_zero F.subtype).2 z)
    have : e.v.ν (F.subtype ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z).1) = 1 := by
      rw [Units.val_mul, map_mul, map_mul, ← _root_.zpow_neg, hValuationZpow, _root_.zpow_neg]
      exact (inv_mul_eq_one₀ (zpow_ne_zero _ v0.ne')).2 (f.symm.trans (by rw [← hg]; rfl))
    exact ⟨x, (E.v ^ (D * x))⁻¹ * Units.mk0 _ z, ⟨(hBaseSpec _).2 this.le, (hBaseSpec _).2 (show e.v.ν (F.subtype
      ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z)⁻¹.1) ≤ 1 by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, this, inv_one])⟩, (Units.mul_inv_cancel_left _ _).symm⟩
  obtain ⟨x, hx⟩ := hD a
  obtain ⟨b, hBZeroOfWeightZero, hWeightSumZero, hBSpec⟩ : ∃ b : _ → ℤ, (∀ j, e.H.wt j = 0 → b j = 0) ∧ ∑ j, b j • e.H.wt j = 0 ∧
      ∀ j, e.H.wt j ≠ 0 → approxClosure E.O E.v (g * e.H.scale2 x E.v) j (b j) :=
    ⟨fun j => if e.H.wt j = 0 then 0 else D * a j + e.H.wt j ⬝ᵥ x, fun j z => if_pos z, (Finset.sum_congr rfl fun j _ => by
      by_cases z : e.H.wt j = 0
      · rw [z, smul_zero, smul_zero]
      · simp only [if_neg z]).trans hx, fun j z => by
        simp only [if_neg z]
        exact (ha j).mul (one_mem _) fun _ => by rw [WeightedLieData.scale2, mul_diagonal, Units.val_one, mul_one]⟩
  have hProductMem := mul_mem hMappedProductSpec (SecondAuxIndex.T_le_G (torusElt_mem_torus2 x E.v))
  have hMappedFactorProductMem := mul_mem t1 (torus_map_mem F.subtype (fun _ _ => trivial) (torusElt_mem_torus2 (H := e.H) x E.v))
  have hMapProductEq : (g * e.H.scale2 x E.v).map F.subtype = _ := Matrix.map_mul.trans ((congrArg (· * _) hg).trans (mul_assoc _ _ _))
  generalize g * e.H.scale2 x E.v = g at hBSpec hProductMem hMapProductEq
  refine ⟨_, hMappedFactorProductMem, g, hProductMem, hMapProductEq, fun i j => ?_, fun τ m => ?_⟩
  swap
  · obtain ⟨τ', i, f⟩ := hTransfer.ext τ m
    obtain ⟨hFrame, hProductCondition, -⟩ := inv_mem_and_mul_inv_eq_one rightData.d.toTaggedIndex hProductMem
    have := (weylRepresentativeSet.N δ (hTwistedProductMem _ hMappedFactorProductMem τ' i)).2
    rw [← hMapProductEq, inv_eq_right_inv (map_mul_eq_one_of_mul_eq_one F.subtype hProductCondition), show (g.map F.subtype).map τ' = (g.map τ).map F.subtype from
      Matrix.ext fun _ _ => (f _).symm, ← Matrix.map_mul] at this
    replace this : g⁻¹ * g.map τ ∈ N e.H Λ ⊤ := ⟨mul_mem hFrame (G_map (τ : F →+* F) rightData.d.two (fun _ _ => trivial) hProductMem),
      fun j z => (this j z).imp fun _ y i f => (map_eq_zero F.subtype).1 (y i f)⟩
    rcases m with rfl | rfl
    exacts [twisted_normalizer_mem_integral φ (mem_ring E γ) hProductMem hBSpec hWeightSumZero (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (frobenius_map_v E) this,
      twisted_normalizer_mem_integral φ (mem_ring E γ) hProductMem hBSpec hWeightSumZero (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (zeta_mem_units E) (hLt2 E) this]
  obtain ⟨y, -, f⟩ := mem_torus_iff.1 hMappedFactorProductMem
  replace f : ∀ i j, F.subtype (g i j) = ϱ i j * selectCoordinateBlock y (e.H.wt j) := fun i j => (partitionEntropy (hMapProductEq.trans (congrArg _ f)) i j).trans
    (mul_diagonal _ _ _ _)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 pr.one_lt
  by_cases z : e.H.wt j = 0
  · refine (hBaseSpec _).2 (show e.v.ν (F.subtype ((p : F) ^ ((c0 + e.s.N) * B) * g i j)) ≤ 1 from ?_)
    rw [map_mul, f, z, selectCoordinateBlock_zero, Units.val_one, mul_one, map_mul, map_pow, map_pow, map_natCast, e.v.hp.2, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (hTorusCondition i j).trans (pow_le_pow_right₀ p1.le (Nat.le_mul_of_pos_left _ (by omega)))
  generalize e.s.N.factorial * D = ε at *
  have lp : Real.log p = ε * -Real.log (e.v.ν (F.subtype E.v.1)) := by
    rw [mul_neg, ← Real.log_pow, ← map_pow, ← map_pow, E.basics2.2.2.2.1, map_natCast, e.v.hp.2, Real.log_inv, neg_neg]
  have hValuationPos : ∀ w, 0 < e.v.ν (selectCoordinateBlock y w).1 := fun w => e.v.ν.pos (Units.ne_zero _)
  obtain ⟨logValuation, hl⟩ : ∃ logValuation : (Fin e.l → ℤ) →+ ℝ, ∀ w, logValuation w = Real.log (e.v.ν (selectCoordinateBlock y w).1) := ⟨.mk' (fun w => Real.log (e.v.ν (selectCoordinateBlock y w).1)) fun a b => by
    beta_reduce
    rw [selectCoordinateBlock_add, Units.val_mul, map_mul, Real.log_mul (hValuationPos a).ne' (hValuationPos b).ne'], fun _ => rfl⟩
  have hFactorPos := (pos_iff_pos_of_mul_pos (lp ▸ Real.log_pos p1)).1 (Nat.cast_pos.2 E.basics2.2.2.2.2.2)
  have lo : ∀ j, e.H.wt j ≠ 0 → -(B * ε * -Real.log (e.v.ν (F.subtype E.v.1))) ≤
      b j * -Real.log (e.v.ν (F.subtype E.v.1)) + logValuation (e.H.wt j) := fun j z => by
    obtain ⟨i, x, m, q⟩ := (hBSpec j z).2
    have := Real.log_le_log (zpow_pos v0 _) (show _ ≤ p ^ B * e.v.ν (selectCoordinateBlock y (e.H.wt j)).1 by
      rw [← hValuationZpow (b j), ← q, map_mul, map_mul, f, map_mul]
      exact (mul_le_of_le_one_right (by positivity) ((hBaseSpec _).1 m)).trans (mul_le_mul_of_nonneg_right (hTorusCondition i j) (hValuationPos _).le))
    rw [Real.log_zpow, Real.log_mul (by positivity) (hValuationPos _).ne', Real.log_pow, lp, ← hl] at this
    linarith
  have := hPythag (β := B * ε) hFactorPos (by positivity) logValuation hWeightSumZero (fun i => (em (e.H.wt i = 0)).elim (fun z => by
    rw [hBZeroOfWeightZero i z, z, map_zero, Int.cast_zero, zero_mul, add_zero, abs_zero]; positivity) fun z => abs_le.2 ⟨lo i z, by
      obtain ⟨i', q⟩ := of_equiv2 σ i
      have a1 := lo i' (wt_ne_zero_of_add_eq_zero q z)
      have a2 : (b i + b i' : ℝ) ≤ 0 := by exact_mod_cast opposite_coeff_add_nonpos φ (mem_ring E γ) hProductMem hBSpec z q
      rw [eq_neg_of_add_eq_zero_right q, map_neg] at a1
      linarith [mul_nonpos_of_nonpos_of_nonneg a2 hFactorPos.le]⟩) j
  replace this : -(e.s.N * (B * ε) : ℤ) ≤ b j := by exact_mod_cast this
  have := mul_mem ((hBSpec j z).1 i) ((φ.pow (b j + (ε * ((c0 + e.s.N) * B) : ℕ))).2 (by
    push_cast
    linarith [show (0 : ℤ) ≤ ε * (c0 * B) by positivity]))
  rwa [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel_left, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul,
    E.basics2.2.2.2.1, mul_comm] at this
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
