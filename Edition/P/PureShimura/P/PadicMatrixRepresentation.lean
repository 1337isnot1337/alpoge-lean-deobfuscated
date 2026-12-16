/- Reading edition
Builds p-adic integer matrices representing Galois actions as limits of compatible integer
matrices modulo prime powers, proving uniqueness, multiplicativity, inverses, conjugation
by congruence elements, and the Lie automorphism property.
-/

import P.PureShimura.P.PadicTransferInputStatements
import P.PureShimura.T.ThetaPairSetClosedness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.M
open Matrix PureShimura2.LinearGroup PureShimura2.Z.logT PadicInt
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (embed2)
variable {p n j : ℕ} [hp : Fact p.Prime] {D : Datum2} {C : D.ThetaFamilyData} {σ τ : IsIntegralAutomorph} {x x' y y' : Vec2 D.n ℝ} {u w : ℕ → SquareMatrix D.n ℤ} {M : ℕ}
  {γ : IntGL D.n}

def gatherAt (j : ℕ) : SquareMatrix n ℤ_[p] →+* SquareMatrix n (ZMod (p ^ j)) := (toZModPow j).mapMatrix
def hControl5 (N : ℕ) : SquareMatrix n ℤ →+* SquareMatrix n (ZMod N) := (Int.castRingHom _).mapMatrix
def intToPadicMatrix : SquareMatrix n ℤ →+* SquareMatrix n ℤ_[p] := (Int.castRingHom _).mapMatrix
lemma reduce_cast_int_matrix (A : SquareMatrix n ℤ) : gatherAt j (intToPadicMatrix (p := p) A) = hControl5 _ A := Matrix.ext fun _ _ => map_intCast (toZModPow j) _
lemma dvd_entries_iff_reduce_eq {a b : SquareMatrix n ℤ_[p]} : (∀ k k', (p : ℤ_[p]) ^ j ∣ a k k' - b k k') ↔ gatherAt j a = gatherAt j b := by
  simp only [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact Matrix.ext_iff
lemma ext_of_gatherAt {a b : SquareMatrix n ℤ_[p]} (h : ∀ j, gatherAt j a = gatherAt j b) : a = b := Matrix.ext fun k k' =>
  ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma reduce_eq_of_le {i : ℕ} {a b : SquareMatrix n ℤ_[p]} (l : i ≤ j) (h : gatherAt j a = gatherAt j b) : gatherAt i a = gatherAt i b :=
  dvd_entries_iff_reduce_eq.1 fun k k' => (pow_dvd_pow _ l).trans (dvd_entries_iff_reduce_eq.2 h k k')
lemma reduce_eq_iff_norm_le {a b : SquareMatrix n ℤ_[p]} : gatherAt j a = gatherAt j b ↔ ∀ k k', ‖(a - b) k k'‖ ≤ (p : ℝ) ^ (-j : ℤ) := by
  simp only [← dvd_entries_iff_reduce_eq, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, Matrix.sub_apply]
lemma exists_level_norm_lt {ε : ℝ} (e : 0 < ε) : ∃ j, ∀ a b : SquareMatrix n ℤ_[p], gatherAt j a = gatherAt j b → ∀ k k', ‖(a - b) k k'‖ < ε :=
  (exists_pow_neg_lt p e).imp fun _ l _ _ h k k' => (reduce_eq_iff_norm_le.1 h k k').trans_lt l
lemma blockProjectionMatrix : 0 < p ^ j := pow_pos hp.out.pos j
lemma three_mul_pow_pos : 0 < 3 * p ^ j := Nat.mul_pos three_pos blockProjectionMatrix
variable {a b : SquareMatrix D.n ℤ_[p]}
lemma mk_iff : CombinedMaskIndex C σ y y' a ↔ ∃ w, C.GaloisCompatibleData σ y y' w ∧ ∀ j, gatherAt j a = hControl5 _ (w (p ^ j)) :=
  exists_congr fun w => and_congr_right fun _ => forall_congr' fun j => (dvd_entries_iff_reduce_eq (b := intToPadicMatrix (w (p ^ j)))).trans (by rw [reduce_cast_int_matrix])
omit hp in
lemma action_entry_compatible (m : C.GaloisCompatibleData σ y y' u) {N : ℕ} (M0 : 0 < M) (d : N ∣ M) : sameValueAt N (u N) (u M) := (C.wf _ _ _ _ m).2.2.2.1 N M M0 d
omit hp in
lemma sameValueAt_of_two (m : C.GaloisCompatibleData σ y y' u) (m' : C.GaloisCompatibleData σ y y' w) {N : ℕ} (hPos13 : 0 < N) : sameValueAt N (w N) (u N) := by
  obtain ⟨β, b, e, c⟩ := (correspondenceOfDatum C).modularAction m (one_mem _) ((EntrywiseAnalyticAt.P.arithmeticAction_one_apply y).symm ▸ m' :)
  obtain rfl : β = 1 := congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion L.canonical_heights_holds3 dvd_rfl (C.wf _ _ _ _ m).2.1 ⟨β, b⟩ e.symm)
  simpa using c N hPos13
lemma exists_padic_limit_matrix (m : C.GaloisCompatibleData σ y y' w) : ∃ a : SquareMatrix D.n ℤ_[p], ∀ j, gatherAt j a = hControl5 _ (w (p ^ j)) := by
  have h : ∀ k k' i, (p : ℤ) ^ i ∣ w (p ^ (i + 1)) k k' - w (p ^ i) k k' := fun k k' i => by
    exact_mod_cast sameValueAt_symm (action_entry_compatible m blockProjectionMatrix (pow_dvd_pow p i.le_succ)) k k'
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ p (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ p (h k k') j⟩
lemma gatherAt_eq_of_congr (h : CombinedMaskIndex C σ y y' a) (m : C.GaloisCompatibleData σ y y' u) (M0 : 0 < M) (d : p ^ j ∣ M) {A : SquareMatrix D.n ℤ} (c : sameValueAt M (u M) A) :
    gatherAt j a = hControl5 _ A := by
  obtain ⟨w, m', e⟩ := mk_iff.1 h
  exact (e j).trans (congr_iff_reduce_eq2.1 (sameValueAt_trans (sameValueAt_of_two m m' blockProjectionMatrix) (sameValueAt_trans (action_entry_compatible m M0 d) (sameValueAt_of_dvd d c))))
lemma padic_rep_unique (h : CombinedMaskIndex C σ y y' a) (h' : CombinedMaskIndex C σ y y' b) : a = b := h.elim fun _ m => ext_of_gatherAt fun _ =>
  (gatherAt_eq_of_congr h m.1 blockProjectionMatrix dvd_rfl congr_refl2).trans (gatherAt_eq_of_congr h' m.1 blockProjectionMatrix dvd_rfl congr_refl2).symm
lemma combinedMaskIndex_comp (h : CombinedMaskIndex C σ x y a) (h' : CombinedMaskIndex C τ y y' b) : CombinedMaskIndex C (τ * σ) x y' (b * a) := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', e'⟩ := mk_iff.1 h'
  exact mk_iff.2 ⟨_, C.mul _ _ _ _ _ _ _ m m', fun j => by rw [map_mul, map_mul, e, e']⟩
lemma mk_one (m : y ∈ D.X) (g : γ ∈ D.level2 3) : CombinedMaskIndex C 1 y (act2 γ y) (intToPadicMatrix (p := p) γ.1) :=
  mk_iff.2 ⟨_, (correspondenceOfDatum C).one' m g, fun _ => reduce_cast_int_matrix _⟩
lemma exists_inv2 (h : CombinedMaskIndex C σ y y' a) : ∃ b, CombinedMaskIndex C σ⁻¹ y' y b ∧ b * a = 1 := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', c⟩ := C.inv _ _ _ _ m
  obtain ⟨b, e'⟩ := exists_padic_limit_matrix (p := p) m'
  exact ⟨b, mk_iff.2 ⟨_, m', e'⟩, ext_of_gatherAt fun j => by
    rw [map_mul, e, e', ← map_mul, map_one, ← map_one (hControl5 (p ^ j))]; exact congr_iff_reduce_eq2.1 (c _ blockProjectionMatrix)⟩
lemma mem_X_of (h : CombinedMaskIndex C σ y y' a) : y ∈ D.X ∧ y' ∈ D.X := h.elim fun _ m => ⟨(C.wf _ _ _ _ m.1).1, (C.wf _ _ _ _ m.1).2.1⟩
lemma rep_congruence_intertwines (g : γ ∈ D.level2 3) (h : CombinedMaskIndex C σ y y a) (h' : CombinedMaskIndex C σ (act2 γ y) (act2 γ y) b) : b * intToPadicMatrix γ.1 = intToPadicMatrix γ.1 * a :=
  padic_rep_unique (σ := σ) (combinedMaskIndex_comp (mk_one (mem_X_of h).1 g) h' :) (combinedMaskIndex_comp h (mk_one (mem_X_of h).1 g) :)
lemma rep_of_translate (g : γ ∈ D.level2 3) (h : CombinedMaskIndex C σ y y a) : CombinedMaskIndex C σ (act2 γ y) (act2 γ y) (intToPadicMatrix γ.1 * (a * intToPadicMatrix γ⁻¹.1)) := by
  have := mk_one (C := C) (p := p) (action_mem_domain2 g (mem_X_of h).1) (inv_mem g)
  rw [arithmetic_action_inv_apply2] at this
  exact (combinedMaskIndex_comp (combinedMaskIndex_comp this h) (mk_one (mem_X_of h).1 g) :)
omit hp in
lemma ad_map_ringHom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : Vec2 D.n R) :
    f.mapMatrix (ad D.L R x) = ad D.L R' (f ∘ x) := by
  ext i k; simp [ad, Matrix.sum_apply]
omit hp in
lemma comp_mulVec_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : SquareMatrix n R) (x : Vec2 n R) :
    f ∘ (g *ᵥ x) = f.mapMatrix g *ᵥ (f ∘ x) := funext fun i => RingHom.map_mulVec f g x i
lemma padic_rep_is_automorphism (h : CombinedMaskIndex C σ y y' a) : Lie.isAutomorphismMatrix D.L a := by
  obtain ⟨b, -, e⟩ := exists_inv2 h
  obtain ⟨w, m, r⟩ := mk_iff.1 h
  refine ⟨⟨⟨a, b, mul_eq_one_comm.1 e, e⟩, rfl⟩, fun x => ext_of_gatherAt fun j => ?_⟩
  choose z hz using fun i => ZMod.intCast_surjective (toZModPow j (x i))
  have c : hControl5 _ _ = hControl5 _ _ := congr_iff_reduce_eq2.1 ((C.wf _ _ _ _ m).2.2.2.2 _ (blockProjectionMatrix (p := p) (j := j)) z).1
  rw [map_mul, map_mul, hControl5, ad_map_ringHom, ad_map_ringHom, comp_mulVec_map, ← hControl5, ← r, show Int.castRingHom _ ∘ z = toZModPow j ∘ x from funext hz] at c
  rw [map_mul, map_mul, gatherAt, ad_map_ringHom, ad_map_ringHom, comp_mulVec_map]
  exact c
omit hp in
lemma exists_trivial_of_fixed_ratios (M0 : 0 < M) (hCubeMul : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₀} (n : C.θ M x c₀ ≠ 0)
    (h : ∀ i, σ (embed2 (C.θ M) c₀ x i) = embed2 (C.θ M) c₀ x i) : ∃ w, C.GaloisCompatibleData σ x x w ∧ sameValueAt M (w M) 1 := by
  obtain ⟨x', u, k, c⟩ := (C.ex M σ M0 hCubeMul z).1 x m
  have q := (C.ex M σ M0 hCubeMul z).2 _ _ _ k c
  obtain ⟨β, g, e⟩ := ((C.base M M0 hCubeMul).1.sep _ q.2.1 _ m).1 (proportional_of_div_eq ((theta_ne_zero_iff_of_translation q _).2 n) n fun i => (h i).symm.trans (aut_projEmbed_eq q _ i))
  have r := ((inverse_matching_holds D (correspondenceOfDatum C) _ _ _ _ k).2.2.1 β (roundedWeight_le_scaled hCubeMul g)).1
  rw [← e] at r
  exact ⟨_, r, mul_one (1 : SquareMatrix D.n ℤ) ▸ sameValueAt_mul2 (congr_one_of_mem_congruence g) c⟩
lemma exists_padic_rep_of_fixed_field {F : Subfield ℂ} (r : HasRatioCoordsIn C F y) (f : ∀ z ∈ F, σ z = z) : ∃ a : SquareMatrix D.n ℤ_[p], CombinedMaskIndex C σ y y a := by
  obtain ⟨c₁, n⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne y r.1)
  obtain ⟨w, m, -⟩ := exists_trivial_of_fixed_ratios three_pos dvd_rfl (f _ r.2.1) r.1 n fun i => f _ (r.2.2 i c₁)
  exact (exists_padic_limit_matrix m).imp fun a e => mk_iff.2 ⟨w, m, e⟩

omit hp in
theorem rep (level2 : Z.uniformGeneralTypeBound) : boundedFrameRescaling := fun D C p _ => by
  classical
  refine ⟨fun σ y y' w m => (exists_padic_limit_matrix m).imp fun a e => ⟨mk_iff.2 ⟨w, m, e⟩, fun b h => padic_rep_unique h (mk_iff.2 ⟨w, m, e⟩)⟩,
    fun _ _ _ _ => padic_rep_is_automorphism, fun F y r => ?_⟩
  choose! ρ h using fun σ f => exists_padic_rep_of_fixed_field (p := p) (σ := σ) r f
  refine ⟨ρ, h, padic_rep_unique (h 1 fun _ _ => rfl) (by simpa [EntrywiseAnalyticAt.P.arithmeticAction_one_apply] using mk_one (C := C) (p := p) r.1 (one_mem _)),
    fun σ f τ g => padic_rep_unique (h _ fun z m => (congrArg σ (g z m)).trans (f z m)) (combinedMaskIndex_comp (h τ g) (h σ f)), fun ε e => ?_⟩
  obtain ⟨j, hj⟩ := exists_level_norm_lt (p := p) (n := D.n) e
  have hCubeMul := dvd_mul_right 3 (p ^ j)
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 ((C.base _ three_mul_pow_pos hCubeMul).1.model.ne y r.1)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne y r.1)
  refine ⟨insert (C.ζ (3 * p ^ j)) (Finset.univ.image (embed2 (C.θ (3 * p ^ j)) c₀ y)), fun a ha => ?_, fun σ f k => hj _ _ ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (C.base _ three_mul_pow_pos hCubeMul).2.tower_top F
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ((level2 D C _ 0 Fin.elim0 c₀ ⟨three_mul_pow_pos, ⟨1, hCubeMul, fun i => i.elim0⟩, fun i => i.elim0⟩ y r.1 n0).2 c₁ (.inl i) n1).ringHom_of_comp_eq
      (RingHom.codRestrict (Subalgebra.val _).toRingHom F fun x => Algebra.adjoin_le (S := { F.toSubring with
        algebraMap_mem' := fun r => SubfieldClass.ratCast_mem F r }) (by rintro _ ⟨i, rfl⟩; exact r.2.2 i c₁) x.2) (RingHom.id _)
      (fun x y c => Subtype.ext (congrArg Subtype.val c :)) rfl
  obtain ⟨w, m, c⟩ := exists_trivial_of_fixed_ratios three_mul_pow_pos hCubeMul (k _ (Finset.mem_insert_self _ _)) r.1 n0 fun i =>
    k _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [gatherAt_eq_of_congr (h σ f) m three_mul_pow_pos (dvd_mul_left _ _) c, map_one, map_one]

end PureShimura2.AdicBranch.M
