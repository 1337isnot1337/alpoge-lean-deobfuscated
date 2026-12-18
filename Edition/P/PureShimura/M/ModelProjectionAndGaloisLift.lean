/- Reading edition
Proves intertwining identities for group matrices, valuation bounds for products of
coordinate ratios, and combines them to establish model projection properties, the level
three Galois lift and similitude valuation squaring.
-/

import P.PureShimura.R.RationalIsogenyCongruenceLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.LinearGroup hiding k
open Matrix PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T
open PureShimura2.normProduct (IsBoundedIsogeny translateWitt coprimeLevelSet Place2 inSomeLocalChart LocalAlgebraicChart)
variable {T : AuxiliaryBounds} {D D' : Datum2} {o : TorsionExponents T D} {α : weights5 D'.n D.n ℚ} {C : D'.ThetaFamilyData} {m : T.termModel} {x : T.X} {g g' : T.G} {γ γ' : IntGL D'.n}

theorem intertwine_mul2 (h : α * o.mat g = queryKey γ.1 * α) (h' : α * o.mat g' = queryKey γ'.1 * α) : α * o.mat (g * g') = queryKey (γ * γ').1 * α := by
  rw [map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Units.val_mul, intMatrixToRat_mul, Matrix.mul_assoc]
theorem mat_one_intertwines : α * o.mat 1 = queryKey (1 : IntGL D'.n).1 * α := by rw [map_one, Matrix.mul_one, show queryKey _ = 1 from cast_integral_matrix_one, Matrix.one_mul]
theorem intertwine_inv (h : α * o.mat g = queryKey γ.1 * α) : α * o.mat g⁻¹ = queryKey γ⁻¹.1 * α := by
  rw [← Matrix.one_mul (α * _), ← (cast_integral_matrix_inv_products γ).2, Matrix.mul_assoc, ← Matrix.mul_assoc _ α, ← h, Matrix.mul_assoc α, ← map_mul,
    mul_inv_cancel, map_one, Matrix.mul_one]
theorem intertwine_pow3 (h : α * o.mat g = queryKey γ.1 * α) (e : ℕ) : α * o.mat (g ^ e) = queryKey (γ ^ e).1 * α := by
  induction e with
  | zero => simpa only [pow_zero] using mat_one_intertwines
  | succ e a => simpa only [pow_succ] using intertwine_mul2 a h
theorem pointToModel_units_smul (t : ℂˣ) (x : T.X) : point2 o α (t • x) = point2 o α x := congrArg (translateWitt α) ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem pointToModel_smul_of_intertwine {E : Datum2} {β : weights5 E.n D.n ℚ} {δ : weights5 E.n D'.n ℚ} (h : β * o.mat g = δ * α) (x : T.X) : point2 o β (g • x) = translateWitt δ (point2 o α x) := by
  rw [point2, point2, o.eqv, ← rational_action_mul, ← rational_action_mul, h]
theorem ev_smul_of_mem (a : g ∈ m.Γ) (i) : T.ev (g • x) (m.z i) = T.ev x (m.z i) := by rw [← T.ev_smul_action g (m.z i) x, m.z_mem_invariants i g a]
theorem unit_eq_one_of_coords_fixed {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 :=
  let ⟨i, n⟩ := m.exists_ev_ne_zero x; Units.ext ((mul_eq_right₀ n).1 ((ev_smul_z t x i).symm.trans (h i)))
theorem exists_rescale_good_and_algebraic {V : ValuationSubring ℂ} (r : m.CoordinatesIn AlgNumbers x) {t : ℂˣ} (h : m.CoordinateFamily V (t • x)) : ∃ s : ℂˣ, m.CoordinateFamily V (s • x) ∧ m.CoordinatesIn AlgNumbers (s • x) := by
  obtain ⟨c, k, u⟩ := (membership_iff.1 h).2
  obtain ⟨i, q⟩ := support_nonempty4 k
  have e := u i q
  have n : T.ev (t • x) (m.z i) ≠ 0 := fun z => by simp [z] at e
  refine ⟨(Units.mk0 _ n)⁻¹ * t, mul_smul _ t x ▸ h.eq_one_of_unit (by simp [e]), fun j => ?_⟩
  simpa [ev_smul_z, mul_assoc] using mul_mem (inv_mem (r i)) (r j)
theorem exists_dominant_index {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) {κ : Type} [Fintype κ] {θ : κ → ℂ} (h : θ ≠ 0) :
    ∃ j, θ j ≠ 0 ∧ ∀ l, N (θ l / θ j) ≤ 1 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 h
  obtain ⟨j, -, hMax2⟩ := Finset.exists_max_image Finset.univ (fun l => N (θ l)) ⟨i, Finset.mem_univ i⟩
  exact ⟨j, fun z => n (by simpa [z] using hMax2 i (Finset.mem_univ i)), fun l => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hMax2 l (Finset.mem_univ l)) zero_le⟩
section
variable {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r))
def one2 (l j : Fin r) : m.κ := e.symm (Fin.cons l fun _ => j)
def segmentProfile (A : Finset (Fin r)) (j : Fin r) : T.R := (∏ l ∈ A, m.z (one2 e l j)) * m.z (one2 e j j) ^ (r - A.card)
theorem segmentProfile_homogeneous (A : Finset (Fin r)) (j : Fin r) : T.extendedDegree r (segmentProfile e A j) := fun s x => by
  simp only [segmentProfile, map_mul, map_prod, map_pow, ev_smul_z, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (card_finset_fin_le A)]
variable {e} {θ : Fin r → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) {j : Fin r} (n : θ j ≠ 0)
include h n
theorem ev_coord_eq_base_mul_prod (i) : T.ev x (m.z i) = T.ev x (m.z (one2 e j j)) * ∏ k, θ (e i k) / θ j := by
  obtain ⟨s, h⟩ := h
  simp only [h, one2, Equiv.apply_symm_apply, Finset.prod_div_distrib, Fin.prod_univ_succ (fun k => θ (Fin.cons (α := fun _ => Fin r) _ _ k)),
    Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp; ring
theorem ev_base_coord_ne_zero : T.ev x (m.z (one2 e j j)) ≠ 0 := fun z => let ⟨i, k⟩ := m.exists_ev_ne_zero x; k (by rw [ev_coord_eq_base_mul_prod h n, z, zero_mul])
theorem ev_monomial_eq (l l') : T.ev x (m.z (one2 e l l')) = T.ev x (m.z (one2 e j j)) * (θ l / θ j * (θ l' / θ j) ^ a) := by
  rw [ev_coord_eq_base_mul_prod h n]
  simp only [one2, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem weights_eq_of_agree (A : Finset (Fin r)) (l) : T.ev x (segmentProfile e A l) =
    T.ev x (m.z (one2 e j j)) ^ r * (∏ k ∈ A, θ k / θ j) * (θ l / θ j) ^ (a * r + (r - A.card)) := by
  obtain ⟨c, q⟩ := Nat.exists_eq_add_of_le (card_finset_fin_le A)
  rw [segmentProfile, map_mul, map_prod, map_pow, ev_monomial_eq h n l, Finset.prod_congr rfl fun k _ => ev_monomial_eq h n k l]
  generalize T.ev x (m.z (one2 e j j)) = z
  rw [show r - A.card = c by omega, show z ^ r = z ^ (A.card + c) by rw [← q], show a * r = a * (A.card + c) by rw [← q]]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]; ring
theorem valuation_bounds {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) (u : ∀ l, N (θ l / θ j) ≤ 1) :
    (∀ i, N (T.ev x (m.z i)) ≤ N (T.ev x (m.z (one2 e j j)))) ∧
      ∀ A l, N (T.ev x (segmentProfile e A l)) ≤ N (T.ev x (m.z (one2 e j j))) ^ r * N (∏ k ∈ A, θ k / θ j) :=
  ⟨fun i => by rw [ev_coord_eq_base_mul_prod h n i, map_mul, map_prod]; exact mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => u _), fun A l => by
    rw [weights_eq_of_agree h n, map_mul, map_mul, map_pow, map_pow]; exact mul_le_of_le_one_right' (pow_le_one' (u l) _)⟩
theorem max_coord_iff_valuation_one (V : ValuationSubring ℂ) (u : ∀ l, V.valuation (θ l / θ j) ≤ 1) (i) :
    (∀ i', V.valuation (T.ev x (m.z i')) ≤ V.valuation (T.ev x (m.z i))) ↔ ∀ k, V.valuation (θ (e i k) / θ j) = 1 := by
  have l := (valuation_bounds h n V.valuation.toMonoidWithZeroHom u).1
  refine .trans ⟨fun q => (l i).antisymm (q _), fun q i' => (l i').trans_eq q.symm⟩ ?_
  change V.valuation _ = V.valuation _ ↔ _
  rw [ev_coord_eq_base_mul_prod h n i, map_mul, mul_eq_left₀ ((map_ne_zero _).2 (ev_base_coord_ne_zero h n)), map_prod, Finset.prod_eq_one_iff_of_le_one fun _ _ => u _]
  simp only [Finset.mem_univ, true_imp_iff]
end

theorem model_projection_properties : ModelProjectionProperties := by
  classical
  rintro T D D' o α C m ⟨d, h⟩ is
  obtain ⟨β, hb, b1, b2⟩ := exists_inverse_denomIso h
  obtain ⟨a, e, v, cd, ch⟩ := is.hVertical
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (point2 o α x) (e i j) := v
  have mem : ∀ x, point2 o α x ∈ D'.X := fun x => h.2.1.2 _ (o.im.1.le ⟨x, rfl⟩)
  have ne := (C.base 3 three_pos dvd_rfl).1.model.ne
  refine ⟨fun y k => ?_, fun x => ⟨mem x, fun r => ⟨mem x, fun l l' => ?_⟩, fun x' => ⟨fun q => (o.im.2 _ _).1 ?_, by
    rintro ⟨s, rfl⟩; exact (pointToModel_units_smul s x).symm⟩, fun p w => exists_smul_goodReduction_iff.trans ⟨fun ⟨c, k, b⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩⟩,
    fun d δ k => ?_, fun g δ x k => pointToModel_smul_of_intertwine k x, fun N p t => ?_⟩
  · obtain ⟨x, q⟩ := o.im.1.ge (hb.2.1.2 y k)
    obtain rfl : point2 o α x = y := (congrArg _ q).trans ((rational_action_mul α β y).symm.trans (by rw [b2, rational_action_one]))
    obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ k)
    refine ⟨(Units.mk0 _ (ev_base_coord_ne_zero (v x) n))⁻¹ • x, pointToModel_units_smul _ _, fun r i => ?_⟩
    rw [ev_smul_z, ev_coord_eq_base_mul_prod (v x) n i, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (ev_base_coord_ne_zero (v x) n)]
    exact prod_mem fun k _ => mem_algebraicClosure_iff.2 (r.2 _ _)
  · obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ (mem x))
    have := mem_algebraicClosure_iff.1 (div_mem (r (one2 e l j)) (r (one2 e l' j)))
    rwa [ev_monomial_eq (v x) n l, ev_monomial_eq (v x) n l', mul_div_mul_left _ _ (ev_base_coord_ne_zero (v x) n), div_self n, one_pow, mul_one, mul_one,
      div_div_div_cancel_right₀ n] at this
  · simpa only [point2, ← rational_action_mul, b1, rational_action_one] using congrArg (translateWitt β) q
  · obtain ⟨j, n, u⟩ := exists_dominant_index w.V.valuation.toMonoidWithZeroHom (ne _ (mem x))
    obtain ⟨A, k, c⟩ := ((ch c).1 k).2
    exact ⟨j, mem x, n, fun l => (w.V.valuation_le_one_iff _).1 (u l), A, k, fun l q => let ⟨i, s, t, z⟩ := c l q
      z ▸ (max_coord_iff_valuation_one (v x) n w.V u i).1 (b i s) t⟩
  · refine ⟨∑ l ∈ A, .single (one2 e l j) 1 + .single (one2 e j j) (m.e - A.card), (ch _).2 ⟨by
      rw [map_add, map_sum]
      simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.add_sub_cancel' (cd A k)], A, k, fun l q =>
      ⟨one2 e l j, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp [one2]⟩⟩, fun i s =>
        (max_coord_iff_valuation_one (v x) n w.V (fun l => (w.V.valuation_le_one_iff _).2 (u l)) i).2 ?_⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · obtain ⟨l, q, rfl⟩ : ∃ l, w.V.valuation (C.θ 3 (point2 o α x) l / C.θ 3 (point2 o α x) j) = 1 ∧ i = one2 e l j := by
        rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
        · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
          exact ⟨l, b l q, Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
        · exact ⟨j, by rw [div_self n, map_one], Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
      rw [one2, Equiv.apply_symm_apply]
      exact Fin.cases q fun _ => (congrArg _ (div_self n)).trans (map_one _)
  · obtain ⟨g, q⟩ := (o.inj.2 _).2 (isogeny_trans (isogeny_trans h k).choose_spec hb)
    exact ⟨g, by rw [q, ← Matrix.mul_assoc, b2, Matrix.one_mul]⟩
  · let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D'.level2 N, α * o.mat g = queryKey γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, intertwine_mul2 b d⟩⟩,
      1, one_mem _, mat_one_intertwines⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, intertwine_inv b⟩⟩
    obtain ⟨M, m1, -, hMSpec⟩ := (mul_eq_smul_one_of_reverse D D' α (equivariantBasisChange_of_height h)).2 N p
    have l : m.logT A := ⟨(o.op A).2 ⟨M, m1, fun g γ k q => (hMSpec γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩⟩, fun g ⟨γ, a, b⟩ =>
      (is.level2 g).2 ⟨γ, roundedWeight_le_scaled t a, b⟩, ⟨fun n ⟨γ, a, b⟩ g => let ⟨δ, c, f⟩ := (is.level2 g).1 g.2
        ⟨_, mem_of_congr (mul_mem (mul_mem c (roundedWeight_le_scaled t a)) (inv_mem c)) (by
          simpa only [Units.val_mul, mul_assoc] using congr_one_conj_of_mul_eq_one δ.mul_inv (congr_one_of_mem_congruence a)), intertwine_mul2 (intertwine_mul2 f b) (intertwine_inv f)⟩⟩⟩
    refine ⟨A, fun _ => Iff.rfl, l, fun q hq al hCond => ?_⟩
    obtain ⟨G, _, _, -, κ, hKappaSpec, hGroupProp, cd, -⟩ := l.embedInterval ⊤
    haveI := Fact.mk hq
    obtain ⟨s, hOrderS⟩ := exists_prime_orderOf_dvd_card' q (cd ▸ hCond)
    obtain ⟨g, rfl⟩ := hKappaSpec s
    obtain ⟨γ, c, f⟩ := (is.level2 g).1 g.2
    obtain ⟨n, n1, hPowEq⟩ := ord2 hq al (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ congr_refl2)
    exact n1 (hOrderS ▸ orderOf_dvd_of_pow_eq_one ((map_pow κ g n).symm.trans ((hGroupProp _).2 ⟨_, mem_of_congr (pow_mem c n) hPowEq, intertwine_pow3 f n⟩)))

theorem level3_galois_action_lift : Level3GaloisActionLift := by
  intro T D D' o α C m h is
  obtain ⟨b1, b2, -⟩ := model_projection_properties T D D' o α C m h is
  obtain ⟨ζ, hZeta, mk⟩ := is.positivePowerValues_transport
  refine ⟨ζ, hZeta, fun σ y y' u N A z k p lv l c => ?_⟩
  obtain ⟨Φ, hPhiMem, hPhiProp, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have hEvEquivariant : ∀ {x x'}, T.SingleStepContraction σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.z_mem_invariants i g (l.le a), hPhiProp]
  have key : ∀ x x' v, C.GaloisCompatibleData σ (point2 o α x) (point2 o α x') v → sameValueAt (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.SingleStepContraction σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (sameValueAt_trans b (sameValueAt_symm c))
    simpa [unit_eq_one_of_coords_fixed fun i => (hEvEquivariant q i).trans (e i).symm] using q
  refine ⟨Φ, hPhiMem, hPhiProp, fun f r g a => eq_of_agree_on_eigenvectors fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := exists_conj_preimage2 inverse_matching_holds (T := correspondenceOfDatum C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (b2 x').1
  obtain ⟨x, rfl, -⟩ := b1 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.level2 _).1 (inv_mem a)
  have hOneLeZ2 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [ev_smul_z, ← hEvEquivariant q i]
  rw [← pointToModel_units_smul (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (sameValueAt_trans e c) hOneLeZ2 _ (m.mem_integral_iff.1 (l.diagonal_equalizer_stable ⊤ a (mem_B_top_of_invariant r))).1, ev_rho, ev_rho]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (congr_one_conj_of_mul_eq_one γ.mul_inv (sameValueAt_trans e c)) (fun i => by rw [ev_smul_of_mem (inv_mem a), ev_smul_of_mem (inv_mem a), hOneLeZ2]) f r).symm
  rw [pointToModel_smul_of_intertwine w, pointToModel_smul_of_intertwine w, mulVec_castInt_eq, mulVec_castInt_eq]
  exact action_compatible ((inverse_matching_holds _ (correspondenceOfDatum C) _ _ _ _ n).2.2.1 γ t).2 t

theorem exists_linear_bound_by_max_coord (m : T.termModel) {f : T.R} (d : T.extendedDegree 1 f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x i, (∀ j, ‖T.ev x (m.z j)‖ ≤ ‖T.ev x (m.z i)‖) →
    ‖T.ev x f‖ ≤ c * ‖T.ev x (m.z i)‖ := by
  have k : ∀ a ∈ Algebra.adjoin AlgNumbers (Set.range m.z), ∃ c : ℝ, ∀ x, (∀ j, ‖T.ev x (m.z j)‖ ≤ 1) → ‖T.ev x a‖ ≤ c := fun a h => by
    induction h using Algebra.adjoin_induction with
    | mem a h => obtain ⟨i, rfl⟩ := h; exact ⟨1, fun x q => q i⟩
    | algebraMap c => exact ⟨_, fun x _ => (congrArg _ ((T.ev x).commutes c)).le⟩
    | add a b _ _ i j => exact ⟨_, fun x q => by rw [map_add]; exact norm_add_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
    | mul a b _ _ i j => exact ⟨_, fun x q => by rw [map_mul]; exact norm_mul_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
  obtain ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root f
  choose B hB using fun n => k _ ((m.full _).1 (c n).1)
  refine ⟨max 1 (∑ n ∈ Finset.range P.natDegree, B n), by positivity, fun x i q => ?_⟩
  obtain ⟨j, n⟩ := m.exists_ev_ne_zero x
  have n' := (norm_pos_iff.2 n).trans_le (q j)
  have sc : ∀ a, T.extendedDegree 1 a → ‖T.ev ((Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x) a‖ = ‖T.ev x a‖ / ‖T.ev x (m.z i)‖ := fun a d => by
    rw [show T.ev _ a = _ from d _ x]; simp [div_eq_inv_mul]
  rw [← div_le_iff₀ n', ← sc f d, le_max_iff, or_iff_not_imp_left, not_le]
  have q' := fun n => hB n _ fun j => (sc _ (m.hOneLeZ2 j)).trans_le (div_le_one_of_le₀ (q j) n'.le)
  generalize (Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x = y at q'
  intro l
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, a.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg'] at b
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans l) P.natDegree)
  conv_lhs => rw [← norm_pow, ← map_pow, b, map_neg, norm_neg, map_sum, ← norm_mul, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun n t => ?_
  rw [map_mul, map_pow, mul_left_comm, ← pow_succ', norm_mul, norm_pow]
  exact mul_le_mul (q' n) (pow_le_pow_right₀ l.le (Finset.mem_range.1 t)) (by positivity) ((norm_nonneg _).trans (q' n))
theorem hkBound5 (D : Datum2) : ∃ d, IsBoundedIsogeny D D d 1 := by simpa only [show queryKey (1 : IntGL D.n).1 = 1 from cast_integral_matrix_one] using exists_denomIso_of_mem_congruence (one_mem (D.level2 3))
theorem expTower (hDim10 : ExistsJointDomainModels) {D : Datum2} (C : D.ThetaFamilyData) : ∃ (T : AuxiliaryBounds) (o : TorsionExponents T D) (m : T.termModel), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := hDim10 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨hkBound5 D, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem theta_sum_eq_normalized {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} (𝒯 : Finset (Finset κ)) {y y' : Vec2 D.n ℝ} (h : Siegel2.NonzeroScalarProportional (θ y') (θ y)) {j : κ}
    (n : θ y' j ≠ 0) (u : ∀ l, nnnormHom (θ y' l / θ y' j) ≤ 1) : H.thetaMonomialSum D θ 𝒯 y = ∑ A ∈ 𝒯, ‖∏ l ∈ A, θ y' l / θ y' j‖ := by
  obtain ⟨s, s0, e⟩ := h
  have : ‖θ y'‖ = ‖θ y' j‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l =>
    (div_le_one (norm_pos_iff.2 n)).1 ((norm_div _ _).symm.trans_le (u l))) (norm_le_pi_norm _ j)
  simp [H.thetaMonomialSum, e, norm_smul, this, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

theorem similitude_valuation_squaring : SimilitudeSquaringFromInputs := by
  intro dep fin hDim10 hCover hLift monoElt D C
  obtain ⟨T, o, m, is⟩ := expTower hDim10 C
  obtain ⟨b1, b2, hFirstIndexCard, hConstructionCost, -⟩ := monoElt T D D o 1 C m (hkBound5 D) is
  obtain ⟨a, e, v, -⟩ := is.hVertical
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (point2 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, c, q0, c0, hd⟩ := dep D _ _ _ B 2
  obtain ⟨n, M, 𝒜, M0, -, f1, f2⟩ := fin D q q0
  choose d hk using fun i => exists_denomIso_of_equivariant ((f1 M M0 dvd_rfl).2.1.choose_spec.2 i).1.1
  choose g hg using fun i => hFirstIndexCard _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => exists_linear_bound_by_max_coord m (homogeneous_rho (g := g t.1) (m.hOneLeZ2 t.2))
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ hBaseMemX)
  obtain ⟨A₀, a0, -⟩ := B.model.ratIndicator _ hBaseMemX
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => hLift T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (segmentProfile e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using degree_mul4 (segmentProfile_homogeneous e t.1 t.2) (extended_degree_pow (m.hOneLeZ2 (one2 e t.2 t.2)) (C.r 3)))
    (fun i => extended_degree_pow (homogeneous_rho (segmentProfile_homogeneous _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (b2 x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := exists_dominant_index nnnormHom (B.model.ne _ (b2 x).1)
      obtain ⟨j', n', u'⟩ := exists_dominant_index nnnormHom (B.model.ne _ (b2 (g i • x)).1)
      obtain ⟨A, k', hMax2⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (point2 o 1 (g i • x)) l / C.θ 3 (point2 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [theta_sum_eq_normalized _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (theta_sum_eq_normalized _ ((B.sep _ (b2 (g i • x)).1 _ (k.1.2.2.2 _ (b2 x).1)).2
        ⟨δ, dl, (rational_action_mul _ _ _).trans (by rw [hConstructionCost _ _ x (hg i)]; exact mulVec_castInt_eq _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ hMax2) 2))
      have hBoundC := (c2 (i, one2 e j j) (g i • x) _ (valuation_bounds (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have hEvBound : ‖T.ev x (segmentProfile e t.1 t.2)‖ ≤ ‖T.ev x (m.z (one2 e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (point2 o 1 x) k / C.θ 3 (point2 o 1 x) j‖ := by
        exact_mod_cast (valuation_bounds (v x) n nnnormHom u).2 t.1 t.2
      have hEvLe : ‖_‖ ≤ ‖T.ev x (m.z (one2 e j j))‖ := (valuation_bounds (v x) n nnnormHom u).1 (one2 e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.ev_smul_action] at hBoundC
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, ev_rho, inv_inv, weights_eq_of_agree (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (hEvBound.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hBoundC _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (hEvLe.trans hBoundC) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have d0 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => (hk i).1
  refine ⟨_, d0, large_primes_mono_imp (large_primes_and_max (large_primes_forall_index key) (large_primes_forall_index fun i => (hCover T m m).1 (g i))) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, hOneLeZ2⟩ : ∃ x, point2 o 1 x = y ∧ T.ev x (m.z (one2 e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := b1 y hy
    exact ⟨(Units.mk0 _ (ev_base_coord_ne_zero (v x) n))⁻¹ • x, pointToModel_units_smul _ _, by simp [ev_smul_z, ev_base_coord_ne_zero (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := exists_dominant_index V.valuation.toMonoidWithZeroHom (B.model.ne _ (b2 (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (point2 o 1 (g i • x)) l / C.θ 3 (point2 o 1 (g i • x)) j', denomIso_of_dvd (hk i) d0 (Finset.dvd_prod_of_mem d (Finset.mem_univ i)), ?_⟩
  rw [← hConstructionCost _ _ x (hg i), ← (b2 _).2.2.2, ← (b2 _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.stabilizer_proj_eq_of_cond_indep _ _ _ ▸ t)⟩⟩
  have hValLe := (V.valuation_le_one_iff _).2 (ev_mem (fun i => by rw [ev_coord_eq_base_mul_prod (v x) n, hOneLeZ2, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (one2 e j' j')))).1 (by rw [rho_rho_inv]; exact m.A_top_le_B bot_le (m.z_mem2 V _))))
  rw [ev_rho, inv_inv] at hValLe
  rw [map_mul, map_pow, weights_eq_of_agree (v x) n, hOneLeZ2, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, ev_rho, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((valuation_bounds (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' hValLe _))) 2)

end PureShimura2.isBoundedMeasurable2
