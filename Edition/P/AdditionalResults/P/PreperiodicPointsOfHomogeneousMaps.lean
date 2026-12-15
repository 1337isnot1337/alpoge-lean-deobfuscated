/- Reading edition
Studies nonzero points whose iterates under a homogeneous map become proportional, proving
invariance, scaling stability, conjugation behaviour, and height bounds, and assembles two
reduction steps from stated hypotheses.
-/

import P.AdditionalResults.H.HeightBoundsForHomogeneousMaps
import P.AdditionalResults.H.HomogeneousSpanOfEndomorphismMonomials
import P.AdditionalResults.F.FinitePlaceHeightsAndOrbitZeros

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (CoordSpace K N)}
open ArithmeticBackground (Qbar)

def SubmoduleModel (f : HomogeneousSelfMap K N e) : Set (CoordSpace K N) := {x | x ≠ 0 ∧ ∃ (m n : ℕ) (c : K), m < n ∧ f.act2^[n] x = c • f.act2^[m] x}
section
variable {f : HomogeneousSelfMap K N e}
theorem iterate_mem_preperiodic (n : ℕ) : ∀ x ∈ SubmoduleModel f, (f.ultrafilterProd n).act2 x ∈ SubmoduleModel f := fun x ⟨a, i, j, c, b, d⟩ =>
  ⟨HomogeneousSelfMap.arithmeticAction_ne_zero _ a, i, j, c ^ e ^ n, b, by
    rw [HomogeneousSelfMap.iterate_action, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j, add_comm i,
      Function.iterate_add_apply, Function.iterate_add_apply, d, ← HomogeneousSelfMap.iterate_action, HomogeneousSelfMap.arithmeticAction_smul_apply, HomogeneousSelfMap.iterate_action]⟩
theorem iterate_mapsTo_preperiodic (n : ℕ) : (f.ultrafilterProd n).MapsToProj (SubmoduleModel f) (SubmoduleModel f) := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact iterate_mem_preperiodic n x a⟩
theorem mapsTo_preperiodic : f.MapsToProj (SubmoduleModel f) (SubmoduleModel f) := fun x a => by simpa [HomogeneousSelfMap.iterate_action] using iterate_mapsTo_preperiodic 1 x a
theorem smul_mem_preperiodic {c : K} (h : c ≠ 0) : ∀ x ∈ SubmoduleModel f, c • x ∈ SubmoduleModel f := fun x ⟨a, i, j, t, b, d⟩ =>
  ⟨smul_ne_zero h a, i, j, c ^ e ^ j * t / c ^ e ^ i, b, by
    simp only [← HomogeneousSelfMap.iterate_action] at d ⊢
    rw [HomogeneousSelfMap.arithmeticAction_smul_apply, HomogeneousSelfMap.arithmeticAction_smul_apply, d, smul_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h)]⟩
theorem preperiodic_conj_eq_image (u : GL (Fin (N + 1)) K) : SubmoduleModel (f.conj u u) = (u.1 *ᵥ ·) '' SubmoduleModel f := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.conj_action u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  simp only [SubmoduleModel, Set.mem_setOf_eq, ← s, ← mulVec_smul, i.eq_iff, i.ne_iff' (mulVec_zero _)]
theorem IsAdapted.ratio_scalar_descends {p : CoordSpace K N → Prop} (h : IsAdapted k X p) (u : GL (Fin (N + 1)) K) :
    IsAdapted k ((u.1 *ᵥ ·) '' X) fun y => ∃ x ∈ X, p x ∧ u.1 *ᵥ x = y := by
  obtain ⟨G, m, n, a, b, c⟩ := h
  refine ⟨_, _, (HomogeneousSelfMap.ratio_scalar_descends u⁻¹).bind_ne_zero_of_pos_degree one_pos n, a.aeval _ (HomogeneousSelfMap.ratio_scalar_descends u⁻¹).hom, by omega, ?_⟩
  rintro _ ⟨x, y, rfl⟩ z
  rw [HomogeneousSelfMap.eval_bind_eq_eval_arithmeticAction, HomogeneousSelfMap.arithmeticAction_of_gl, mulVec_mulVec, u.inv_mul, one_mulVec] at z
  exact ⟨x, y, c x y z, rfl⟩
theorem compatible_composition_of_general_position (h : f.MapsToProj X X) (e0 : 0 < e) (s s' : K →+* L) {γ : Fin (N + 1) → ProjPolynomial L N} (a : ∀ i, (γ i).IsHomogeneous m)
    (o : IsAdapted k X fun x => ∃ a : L, a ≠ 0 ∧ ∀ i, eval (s ∘ x) (γ i) = a * s' (x i))
    (g : GeneralPosition2 (2 * (e * m) + (k + e * k)) X) (i j) : bind₁ (fun l => map s (f.F l)) (γ i) * bind₁ γ (map s' (f.F j)) =
      bind₁ (fun l => map s (f.F l)) (γ j) * bind₁ γ (map s' (f.F i)) := by
  have b := fun i j => ((a i).aeval _ (f.map s).hom).mul (((f.map s').hom j).aeval _ a)
  refine sub_eq_zero.1 (generalPosition_iff.1 ((generalPosition_image_iff s).2 (g.inter2 (o.conj_add4 (h.pull e0 o)))) _ _ ((b i j).sub (b j i))
    (by rw [mul_comm m, two_mul]) ?_)
  rintro _ ⟨x, ⟨-, ⟨t, -, u⟩, c, c0, -, t', -, u'⟩, rfl⟩
  have v : ∀ i, s c ^ m * eval (s ∘ x) (bind₁ (fun l => map s (f.F l)) (γ i)) = t' * (s' c * s' (f.act2 x i)) := fun i => by
    rw [← map_mul, ← smul_eq_mul c, ← Pi.smul_apply, ← u', eval_compose, ← eval_smul_of_isHomogeneous2 (a i)]
    congr 2
    exact funext fun l => (congrArg (s c * ·) (eval_map_comp2 _ _ _)).trans (map_mul s _ _).symm
  have w : ∀ i, eval (s ∘ x) (bind₁ γ (map s' (f.F i))) = t ^ e * s' (f.act2 x i) := fun i => by
    rw [eval_compose, show (fun i => eval (s ∘ x) (γ i)) = t • s' ∘ x from funext u, eval_smul_of_isHomogeneous2 ((f.hom i).map s'), eval_map_comp2]
    rfl
  refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero m ((map_ne_zero s).2 c0))
  rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, v, v, w, w]
  ring
theorem Frame.embed2 {ι : Type} {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (s s' : ι → K →+* L)
    (A : ι → GL (Fin (N + 1)) L) (a : ∀ p, ∀ x ∈ X, ∃ c : L, (A p).1 *ᵥ (s p ∘ x) = c • s' p ∘ x) {x} (b : x ∈ X)
    (x0 : x ≠ 0) : ∃ (c : K) (y : CoordSpace K N), c ≠ 0 ∧ u.1 *ᵥ x = c • y ∧ ∀ i p, s p (y i) = s' p (y i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (HomogeneousSelfMap.arithmeticAction_of_gl u x ▸ (HomogeneousSelfMap.ratio_scalar_descends u).arithmeticAction_ne_zero x0)
  replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
  refine ⟨_, _, hi, (smul_inv_smul₀ hi _).symm, fun j p => ?_⟩
  have m : ∀ (s : K →+* L) x, s ∘ (u.1 *ᵥ x) = (u.map s).1 *ᵥ (s ∘ x) := fun s x => funext (s.map_mulVec _ x)
  have k : ∀ y ∈ (u.1 *ᵥ ·) '' X, ∃ c : L, (u.map (s' p) * A p * (u.map (s p))⁻¹).1 *ᵥ (s p ∘ y) = c • s' p ∘ y := by
    rintro _ ⟨x, y, rfl⟩
    refine (a p x y).imp fun c w => ?_
    rw [m, m, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, w, mulVec_smul]
  obtain ⟨t, ht⟩ := h.eq_smul_one_of_proportional _ _ k
  obtain ⟨c, w⟩ := k _ ⟨x, b, rfl⟩
  have t0 : t ≠ 0 := fun z => Units.ne_zero _ (ht.trans (by rw [z, zero_smul]))
  rw [ht, smul_mulVec, one_mulVec] at w
  replace w : ∀ i, t * s p ((u.1 *ᵥ x) i) = c * s' p ((u.1 *ᵥ x) i) := congrFun w
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, map_div₀, map_div₀, ← mul_div_mul_left _ _ t0, w, w,
    mul_div_mul_left _ _ (left_ne_zero_of_mul (w i ▸ mul_ne_zero t0 ((map_ne_zero _).2 hi)))]
variable [NumberField K]
theorem preperiodic_bounded_of_height_growth (e2 : 2 ≤ e) {C : ℝ} (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.act2 z) + C) : ActiveKeysBounded C (SubmoduleModel f) := by
  rintro x ⟨a, i, j, c, b, d⟩
  refine ⟨a, not_lt.1 fun n => ?_⟩
  have z : ∀ n, f.act2^[n] x ≠ 0 := fun n => HomogeneousSelfMap.iterate_action f n x ▸ HomogeneousSelfMap.arithmeticAction_ne_zero _ a
  have s : ∀ n, C < ht (f.act2^[n] x) → ht (f.act2^[n] x) < ht (f.act2^[n + 1] x) := fun n w => by
    rw [Function.iterate_succ_apply']
    linarith [h _ (z n), mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ e by exact_mod_cast e2)
      (show 0 ≤ ht (f.act2^[n] x) from logHouse_nonneg2 _)]
  refine (strictMono_nat_of_lt_succ (fun k => s k (k.rec n fun k w => w.trans (s k w))) b).ne' ?_
  exact (congrArg ht d).trans (logHouse_smul _ fun w => z j (by rw [d, w, zero_smul]))
theorem exists_preperiodic_height_bound (e2 : 2 ≤ e) : ∃ U : ℕ, ActiveKeysBounded U (SubmoduleModel f) := by
  obtain ⟨C, h⟩ := ArithmeticBackground.homogeneous_map_height_estimate f.F e f.hom f.hTrivialZero
  obtain ⟨U, hU⟩ := exists_nat_ge (C / finrank ℚ K)
  refine ⟨U, preperiodic_bounded_of_height_growth e2 fun z _ => le_trans ?_ (add_le_add_right hU _)⟩
  rw [ht, ht, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) (finrank_rat_pos K).le
theorem activeKeysBounded_of_adapted (e2 : 2 ≤ e) {V : ℝ} (o : IsAdapted k (SubmoduleModel f) fun x => ht x ≤ V)
    (g : GeneralPosition2 (2 * (SupplementaryConditions.X.hMeasB N e + e) + (k + e * k)) (SubmoduleModel f)) : ActiveKeysBounded (constantLift N (SupplementaryConditions.X.hMeasB N e + e) * (V + 1)) (SubmoduleModel f) :=
  preperiodic_bounded_of_height_growth e2 fun _ => height_map_lower_bound (Y := {x ∈ SubmoduleModel f | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := SupplementaryConditions.X.finite_span_of_slot_degree_bounds f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩)
    (fun _ a => a.2.2) (g.inter2 (o.conj_add4 (mapsTo_preperiodic.pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩) fun _ a => ⟨a.1.1, a.2⟩
end

theorem first_reduction_holds : OnCurveStatement := by
  intro arch ⟨L, k, c, desc⟩ lin hundred_le_lam δ hOneLtDelta
  obtain ⟨archConst, arch⟩ := arch 2 one_le_two
  obtain ⟨linConst, κ, lin⟩ := lin δ hOneLtDelta
  obtain ⟨C, hC⟩ : ∃ C, C = constantLift 2 (SupplementaryConditions.X.hMeasB 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨t, hundred_le_lam⟩ := hundred_le_lam (650 * (C + 1))⁻¹ (by positivity)
  obtain ⟨b, hundred_le_lam⟩ := hundred_le_lam (δ ^ t) (Nat.lt_pow_self hOneLtDelta).le
  obtain ⟨w, hw⟩ : ∃ w, w = c + b + b * c + 2 * C + 4 + archConst + linConst + κ + 2 * δ ^ t + 2 * (SupplementaryConditions.X.hMeasB 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = k + 4 + (1 + (k + 2) * archConst) := ⟨_, rfl⟩
  refine ⟨(δ * w) ^ E, w * E, fun K _ _ f₀ => ?_⟩
  classical
  suffices ¬ GeneralPosition2 ((δ * w) ^ E * finrank ℚ K ^ (w * E)) (SubmoduleModel f₀.toHomogeneousSelfMap2) from
    let ⟨G, m, a, b, c, d⟩ := not_not.1 this
    ⟨G, m, a, b, c, fun x y z => by_contra (d x ⟨y, z⟩)⟩
  intro g
  have ex : ∃ (U : ℕ) (u : GL (Fin 3) K), ActiveKeysBounded U ((u.1 *ᵥ ·) '' SubmoduleModel f₀.toHomogeneousSelfMap2) :=
    (exists_preperiodic_height_bound hOneLtDelta).imp fun U h => ⟨1, preperiodic_conj_eq_image (f := f₀.toHomogeneousSelfMap2) 1 ▸ h⟩
  obtain ⟨u₀, lo⟩ := Nat.find_spec ex
  have hImageBound : ∀ (u v : GL (Fin 3) K) (V : ℕ), ActiveKeysBounded V ((v.1 *ᵥ ·) '' ((u.1 *ᵥ ·) '' ((u₀.1 *ᵥ ·) '' SubmoduleModel f₀.toHomogeneousSelfMap2))) →
      Nat.find ex ≤ V := fun u v V h => Nat.find_min' ex ⟨v * (u * u₀), by
    simpa only [Set.image_image, mulVec_mulVec, Units.val_mul] using h⟩
  replace g := g.ratio_scalar_descends u₀
  generalize Nat.find ex = U at lo hImageBound
  rw [← preperiodic_conj_eq_image] at lo hImageBound g
  generalize f₀.toHomogeneousSelfMap2.conj u₀ u₀ = f at lo hImageBound g
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨a, a1, a2⟩ : ∃ a, w * finrank ℚ K ^ w ≤ δ ^ a ∧ δ ^ a ≤ δ * (w * finrank ℚ K ^ w) :=
    ⟨_, (Nat.lt_pow_succ_log_self hOneLtDelta _).le, (pow_succ' _ _).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by rw [hw]; positivity)))⟩
  have le : ∀ x y, x ≤ w → y ≤ w → x * finrank ℚ K ^ y ≤ δ ^ a := fun x y p q =>
    (Nat.mul_le_mul p (Nat.pow_le_pow_right d1 q)).trans a1
  have homogenizedWittCoeff : w ≤ δ ^ a := by simpa using le w 0 le_rfl w.zero_le
  have F : ∃ F : HomogeneousSelfMap K 2 (δ ^ a), F.MapsToProj (SubmoduleModel f) (SubmoduleModel f) := ⟨_, iterate_mapsTo_preperiodic a⟩
  have F' : ∃ F : HomogeneousSelfMap K 2 ((δ ^ a) ^ (k + 2)), F.MapsToProj (SubmoduleModel f) (SubmoduleModel f) := pow_mul δ a _ ▸ ⟨_, iterate_mapsTo_preperiodic _⟩
  generalize δ ^ a = W at *
  obtain ⟨F, hF⟩ := F
  have hWPos : 1 ≤ W := by omega
  replace g : ∀ n, n ≤ W ^ E → GeneralPosition2 n (SubmoduleModel f) := fun n h => g.mono (h.trans ((Nat.pow_le_pow_left a2 E).trans_eq
    (by rw [← mul_assoc, mul_pow, pow_mul]))) subset_rfl
  have up : ∀ x i, x ≤ W → x * W ^ i ≤ W ^ (i + 1) := fun x i h => (Nat.mul_le_mul_right _ h).trans_eq (pow_succ' _ _).symm
  rcases le_total U (W ^ (k + 1)) with hU | hU
  · obtain ⟨F', hF'⟩ := F'
    have lo' : ActiveKeysBounded (W ^ (k + 1) : ℕ) (SubmoduleModel f) := fun x y => ⟨(lo x y).1, (lo x y).2.trans (Nat.cast_le.2 hU)⟩
    refine arch K _ F' _ _ _ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ hWPos)) ?_ hF' lo' lo' (g _ ?_)
    · exact_mod_cast up _ _ (by simpa using le archConst 1 (by omega) (by omega))
    · rw [← pow_mul]
      exact (up _ _ (by omega)).trans (Nat.pow_le_pow_right hWPos (by omega))
  have p0 : W ≤ W ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero W
  have p1 := up 4 k (by omega)
  have p2 := up 4 (k + 1) (by omega)
  have hUpBound := up 4 (k + 1 + 1) (by omega)
  have hUpBoundE := (up 4 (k + 1 + 1 + 1) (by omega)).trans (Nat.pow_le_pow_right hWPos (show _ ≤ E by omega))
  obtain ⟨descSet, t1, t2⟩ := desc K W U _ (fun _ => F) (fun _ => SubmoduleModel f) (le c c (by omega) (by omega))
    (by exact_mod_cast (show W ^ k ≤ U by omega)) (fun _ _ => ⟨le_rfl, Nat.le_self_pow two_ne_zero W, hF⟩) fun _ _ => lo
  replace lin := (lin K ⟨f.F, f.hom, f.hTrivialZero⟩).resolve_left (not_not.2 (g _ ((le linConst κ (by omega) (by omega)).trans
    (by omega))))
  have : ∀ p : {p : (K →+* Qbar) × (K →+* Qbar) // descSet p.1 p.2}, ∃ A : GL (Fin 3) Qbar,
      IsAdapted (W ^ k) (SubmoduleModel f) fun x => ∃ c : Qbar, A.1 *ᵥ (p.1.1 ∘ x) = c • p.1.2 ∘ x := fun p => by
    obtain ⟨γ, r, o⟩ := t2 _ _ p.2
    obtain ⟨A, h, e⟩ := lin _ _ _ γ r (by
      obtain ⟨m, -, -, -, m1, hM2, -⟩ := r
      have := up δ k (by omega)
      have := Nat.mul_le_mul_left δ m1
      exact compatible_composition_of_general_position mapsTo_preperiodic (by omega) _ _ hM2 o (g _ (by omega)))
    refine ⟨A, o.mono le_rfl subset_rfl fun x y ⟨r, hLowerPos, z⟩ => ?_⟩
    replace z : ∀ i, eval (p.1.1 ∘ x) h * (A.1 *ᵥ (p.1.1 ∘ x)) i = r * p.1.2 (x i) := fun i => by
      rw [← z, e, map_mul, ← HomogeneousSelfMap.arithmeticAction_of_gl]; rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.1
    exact ⟨_ * r, funext fun j => ((eq_inv_mul_iff_mul_eq₀ (left_ne_zero_of_mul (z i ▸ mul_ne_zero hLowerPos
      ((map_ne_zero _).2 hi)))).2 (z j)).trans (mul_assoc _ _ _).symm⟩
  choose A hA using this
  have hAdaptedAll := (IsAdapted.all Finset.univ fun p _ => hA p).mono (up _ k ((Fintype.card_subtype_le _).trans (by
    simpa [sq, NumberField.Embeddings.card] using le 1 2 (by omega) (by omega)))) subset_rfl fun x _ h p => h p (Finset.mem_univ p)
  obtain ⟨u, fr⟩ := exists_frame_of_generalPosition ((g _ (by omega)).inter2 hAdaptedAll)
  let K₁ : IntermediateField ℚ K := (⨅ p : {p : (K →+* Qbar) × (K →+* Qbar) // descSet p.1 p.2},
    p.1.1.eqLocusField p.1.2).toIntermediateField fun q => Subfield.mem_iInf.2 fun p => by
      simp [RingHom.mem_eqLocusField]
  replace t1 := t1 K₁ fun σ σ' h x y => Subfield.mem_iInf.1 y ⟨(σ, σ'), h⟩
  have hConjAdapted : IsAdapted (W ^ (k + 1)) (SubmoduleModel (f.conj u u)) fun x => ∃ (c : K) (y : CoordSpace K₁ 2), c ≠ 0 ∧ x = c • algebraMap K₁ K ∘ y :=
    (hAdaptedAll.ratio_scalar_descends u).mono le_rfl (preperiodic_conj_eq_image u).le (by
      rintro _ - ⟨x, y, z, rfl⟩
      obtain ⟨c, v, c0, e, h⟩ := fr.embed2 _ _ A (fun p x h => h.2 p) ⟨y, z⟩ y.1
      exact ⟨c, fun i => ⟨v i, Subfield.mem_iInf.2 (h i)⟩, c0, e⟩)
  have hCULe : (2 * C + 4 : ℝ) ≤ U := by exact_mod_cast (show 2 * C + 4 ≤ U by omega)
  have C0 := C.cast_nonneg (α := ℝ)
  have lo' : ActiveKeysBounded (325 * U) (SubmoduleModel (f.conj u u)) := fun x y => ⟨y.1, by
    obtain ⟨x, z, rfl⟩ := (preperiodic_conj_eq_image u).le y
    have := height_frame_change_le fr (fun x y => lo x y.1) x
    norm_num at this
    linarith [(lo x z).2]⟩
  replace g := fun n h => (g n h).ratio_scalar_descends u
  replace hImageBound := hImageBound u
  rw [← preperiodic_conj_eq_image] at g hImageBound
  generalize f.conj u u = f' at *
  generalize algebraMap K₁ K = ι at hConjAdapted
  have hFinrankLe : finrank ℚ K₁ ≤ finrank ℚ K := LinearMap.finrank_le_finrank_of_injective (f := K₁.val.toLinearMap)
    K₁.val.injective
  have s1 := up (δ ^ t) (k + 1) (by omega)
  obtain ⟨Φ, r, hLowerPos, hΦ⟩ := (f'.ultrafilterProd t).exists_factor_of_surjective ι (X := {y | ∃ (c : K) (z : CoordSpace K₁ 2), (f'.ultrafilterProd t).act2 (ι ∘ y) = c • ι ∘ z})
    ((generalPosition_image_iff ι).1 (((g _ (by omega)).inter2 (hConjAdapted.conj_add4 ((iterate_mapsTo_preperiodic t).pull (by positivity) hConjAdapted))).smul (by
      rintro _ ⟨-, ⟨c, y, c0, rfl⟩, c', c1, -, c'', z, -, e⟩
      rw [HomogeneousSelfMap.arithmeticAction_smul_apply, smul_smul, ← eq_inv_smul_iff₀ (mul_ne_zero c1 (pow_ne_zero _ c0)), smul_smul] at e
      exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨_, z, e⟩, (inv_smul_smul₀ c0 _).symm⟩))) fun _ h => h
  have lo₁ : ActiveKeysBounded (325 * U) {y | ι ∘ y ∈ SubmoduleModel f'} := fun y h =>
    ⟨fun z => h.1 (by rw [z]; exact funext fun _ => map_zero ι), (logHouse_comp_ringHom ι y).symm.trans_le (lo' _ h).2⟩
  obtain ⟨v, G, m, n, g1, g2, hProps⟩ := hundred_le_lam K₁ Φ _ _ _ (by
      have hWPos2 : (0 : ℝ) < W := by exact_mod_cast hWPos
      have hFinrankPowLe : (b * finrank ℚ K₁ ^ b : ℝ) ≤ b * finrank ℚ K ^ b := by gcongr
      have hBULe : (b * finrank ℚ K ^ b : ℝ) ≤ U := by exact_mod_cast (le b b (by omega) (by omega)).trans (p0.trans hU)
      have hProdLeW : (b * finrank ℚ K ^ b * (c * finrank ℚ K ^ c) : ℝ) ≤ W := by
        rw [mul_mul_mul_comm, ← pow_add]; exact_mod_cast le (b * c) (b + c) (by omega) (by omega)
      have hWPowLeU : (W * W ^ k : ℝ) ≤ U := by rw [← pow_succ']; exact_mod_cast hU
      refine (mul_le_mul_of_nonneg_left (add_le_add_right t1 1) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hFinrankPowLe (by positivity)).trans ?_)
      rw [mul_add, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right hProdLeW (show (0 : ℝ) ≤ U / W + W ^ k by positivity), mul_div_cancel₀ (U : ℝ) hWPos2.ne'])
    (fun y h => ⟨1, one_ne_zero, by
      change ι ∘ _ ∈ SubmoduleModel f'
      convert smul_mem_preperiodic hLowerPos _ (iterate_mem_preperiodic t _ h) using 1
      rw [one_smul]
      exact funext fun i => (eval_map_comp2 _ _ _).symm.trans (by rw [hΦ, map_mul, eval_C]; rfl)⟩) lo₁ lo₁
  have hConjSmall : IsAdapted (W ^ (k + 1 + 1)) (SubmoduleModel (f'.conj (v.map ι) (v.map ι))) fun x => ht x ≤ (650 * (C + 1 : ℝ))⁻¹ * (325 * U) :=
    ((hConjAdapted.conj_add4 (q := fun x => eval x (map ι G) ≠ 0) ⟨_, m, (map_ne_zero_iff _ (map_injective ι ι.injective)).2 n,
      g1.map ι, g2, fun _ _ => id⟩).ratio_scalar_descends (v.map ι)).mono (by omega) (preperiodic_conj_eq_image _).le (by
      rintro _ - ⟨_, h, ⟨⟨c, y, c0, rfl⟩, z⟩, rfl⟩
      rw [eval_smul_of_isHomogeneous2 (g1.map ι), eval_map_comp2] at z
      rw [mulVec_smul, ht_eq_logHouse, logHouse_smul _ c0, ← show ι ∘ (v.1 *ᵥ y) = (v.map ι).1 *ᵥ (ι ∘ y) from
        funext (ι.map_mulVec _ y), logHouse_comp_ringHom]
      exact hProps y (inv_smul_smul₀ c0 (ι ∘ y) ▸ smul_mem_preperiodic (inv_ne_zero c0) _ h :) ((map_ne_zero ι).1 (right_ne_zero_of_mul z)))
  have s2 := up δ (k + 1 + 1) (by omega)
  have := activeKeysBounded_of_adapted hOneLtDelta hConjSmall (preperiodic_conj_eq_image (f := f') (v.map ι) ▸ (g _ (by omega)).ratio_scalar_descends _)
  rw [preperiodic_conj_eq_image, ← hC] at this
  have := hImageBound _ (U - 1) fun x y => ⟨(this x y).1, (this x y).2.trans (by
    have : C * ((650 * (C + 1 : ℝ))⁻¹ * (325 * U)) ≤ U / 2 := by
      rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [Nat.cast_pred (by omega)]
    linarith)⟩
  omega

theorem second_reduction_holds : secondReduction := by
  intro hKappa17 ch sl δ hOneLtDelta
  obtain ⟨c₁, κ, hKappa17⟩ := hKappa17 δ hOneLtDelta
  obtain ⟨q, c₂, ch⟩ := ch δ hOneLtDelta
  obtain ⟨lam, c₃, l1, sl⟩ := sl q
  refine ⟨c₂ * (c₁ + c₃ + 1) ^ c₂, (κ + c₃) * c₂, fun K _ _ f S h => not_lt.1 fun n => ?_⟩
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨G, m, a, b, c, d⟩ := hKappa17 K f
  obtain ⟨H₀, hH⟩ := ch K f _ (c₃ * finrank ℚ K ^ c₃) S (not_not.2 ⟨G, m, a, b, c, fun x y z => z (d x y.1 y.2)⟩) h
    (lt_of_le_of_lt (by
      rw [mul_assoc, pow_mul, ← mul_pow, add_mul, add_mul, one_mul]
      gcongr
      exacts [Nat.le_add_right _ _, Nat.le_add_left _ _, Nat.one_le_pow _ _ d1]) n)
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (c₃ * (finrank ℚ K : ℝ) ^ c₃ * max H₀ 1) l1
  obtain ⟨C, hC⟩ := hH T
  obtain ⟨H, -, h1, h2, -⟩ := sl K T C _ (le_max_right H₀ 1) fun ν a x y =>
    ⟨(hC ν a x y).1, (hC ν a x y).2.trans (le_max_left _ _)⟩
  exact (h2.trans_lt hT).not_ge (le_mul_of_one_le_left (by positivity) h1)

end SupplementaryConditions
