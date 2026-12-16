/- Reading edition
Develops arithmetic bounds for generic values, expands differential rows under coordinate
changes and extends generic evaluation to the ambient fraction field.
-/

import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.P.PolynomialDescentAndMinimalPrimeSelection
import P.PureShimura.F.FrameRealizationComparison
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.C.GenericValueBounds
open Matrix MvPolynomial PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight
open MatrixGroup (AuxiliaryBounds AlgNumbers)
open M (hCrossIntegral FrobeniusNorm AlgRelTransitivity)
section
variable {s : Sc} {j k n R R' : ℕ} {α β σ : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] [Fintype σ] {a : α} {u : β} {c c' : ℂ} {z : σ → ℂ}
theorem algebraic_over_coords_mono2 (h : firstRadius ℂ R a u) (l : R ≤ R') : firstRadius ℂ R' a u := fun j => (h j).imp fun _ p => ⟨permutation_expansion_mono p.1 l, p.2⟩
theorem value_bound_zero (l : 1 ≤ R) : firstRadius ℂ R a (0 : ℂ) := dependent_of_nontrivial_root (φ := Prod.snd) (fun _ => K.P.identity_bound (K := ℂ) (α := α × ℂ) l (Sum.inr ())) rfl ⟨1, one_ne_zero⟩
theorem algebraic_over_coords_pi {f : σ → β} (h : ∀ i, firstRadius ℂ R a (f i)) : firstRadius ℂ R a f := fun j => h j.1 j.2
theorem algebraic_over_coords_prod2 {γ : Type} [FiniteCoords ℂ γ] {v : γ} (h : firstRadius ℂ R a u) (h' : firstRadius ℂ R a v) : firstRadius ℂ R a (u, v) := fun j => by cases j; exacts [h _, h' _]
theorem value_bound_coordinate [levelPowerOperator s (Fintype.card σ) 0] (i : σ) (l : 9 ≤ k := by omega) : firstRadius ℂ (s.affineLineGrading k) z (z i) :=
  dependent_of_nontrivial_root (φ := fun p : (σ → ℂ) × ℂ => p.2 - p.1 i) (bracket2 s k) (sub_self _) ⟨z i + 1, by simp⟩
variable (r1 : AlgRelTransitivity s.F)
include r1
theorem valClosure (φ : β → ℂ → ℂ) [h : Place2 ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : firstRadius ℂ (s.affineLineGrading k) a u) (e : φ u c = 0) (n : ∃ t, φ u t ≠ 0)
    (l : j ≤ k := by omega) : firstRadius ℂ (s.affineLineGrading (k + 1)) a c :=
  have b : lexKey ℂ α + lexKey ℂ β ≤ s.affineLineGrading k := Fintype.card_sum.ge.trans (le_of_add_le_left (Fintype.card_sum.ge.trans (h.up l).c))
  s.succ_of_scale_by_q k ▸ r1 α β _ (s.exists_model_with_given_periods k) (le_of_add_le_left b) (le_of_add_le_right b) a u c hu (dependent_of_nontrivial_root (h.up l).h e n)
variable [levelPowerOperator s (Fintype.card σ) 0] (h : firstRadius ℂ (s.affineLineGrading k) z c) (h' : firstRadius ℂ (s.affineLineGrading k) z c')
theorem value_bound_dot_product [levelPowerOperator s n 0] {f g : Fin n → ℂ} (h : ∀ i, firstRadius ℂ (s.affineLineGrading k) z (f i)) (h' : ∀ i, firstRadius ℂ (s.affineLineGrading k) z (g i)) (l : 9 ≤ k := by omega) :
    firstRadius ℂ (s.affineLineGrading (k + 1)) z (∑ i, f i * g i) :=
  valClosure r1 (fun u t => t - ∑ i, u.1 i * u.2 i) (algebraic_over_coords_prod2 (algebraic_over_coords_pi h) (algebraic_over_coords_pi h')) (sub_self _) ⟨∑ i, f i * g i + 1, by simp⟩
theorem value_bound_right_inverse_entry [levelPowerOperator s n 0] (a2 : ∀ x, A 2 x ≤ s.F x) {J Y : SquareMatrix n ℂ} (h : ∀ i j, firstRadius ℂ (s.affineLineGrading k) z (J i j)) (e : J * Y = 1) (i j)
    (l : 9 ≤ k := by omega) : firstRadius ℂ (s.affineLineGrading (k + 2)) z (Y i j) :=
  s.succ_of_scale_by_q (k + 1) ▸ r1 _ (SquareMatrix n ℂ) _ (s.exists_model_with_given_periods _) (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _) z J _ (algebraic_over_coords_mono2 (fun p => h p.1 p.2.1 p.2.2) s.up) (algebraic_over_coords_mono2 (fun _ => ((everyAtom.complex_fiber_witnesses
    ((σ → ℂ) × SquareMatrix n ℂ) (SquareMatrix n ℂ) _ (s.exists_model_with_given_periods k) (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _) (fun _ p => p.1.2 * p.2 = 1) (predicate_bound_at_level s k) () (z, J) Y e).2 (Set.Subsingleton.countable
      fun _ p _ q => (inv_eq_right_inv p).symm.trans (inv_eq_right_inv q))).1 (i, j, ())) ((a2 _).trans_eq (s.succ_of_scale_by_q k).symm))
theorem value_bound_of_pow [levelPowerOperator s n 0] (n0 : 0 < n) (h : firstRadius ℂ (s.affineLineGrading k) z (c ^ n)) (l : 9 ≤ k := by omega) : firstRadius ℂ (s.affineLineGrading (k + 1)) z c :=
  valClosure r1 (fun u t => t ^ n - u) h (sub_self _) ((eq_or_ne c 0).elim (fun e => ⟨1, by simp [e, n0.ne']⟩) fun e => ⟨0, by simp [e, n0.ne']⟩)
include h h'
theorem value_bound_mul (l : 9 ≤ k := by omega) : firstRadius ℂ (s.affineLineGrading (k + 1)) z (c * c') :=
  valClosure r1 (fun (u : ℂ × ℂ) t => t - u.1 * u.2) (algebraic_over_coords_prod2 h h') (sub_self _) ⟨c * c' + 1, by simp⟩
theorem value_bound_div (l : 9 ≤ k := by omega) : firstRadius ℂ (s.affineLineGrading (k + 1)) z (c / c') := by
  rcases eq_or_ne c' 0 with rfl | e
  · rw [div_zero]; exact value_bound_zero (K.P.eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods _))
  exact valClosure r1 (fun (u : ℂ × ℂ) t => t * u.2 - u.1) (algebraic_over_coords_prod2 h h') (by simp [e]) ⟨(c + 1) / c', by simp [e]⟩
end
theorem hAckNonneg {D : Datum2} {K : scaleFactor5.LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n : ℕ} (c c' : matrixSubring2.FiniteCoords μ n) {B : Type} [CommRing B] (ψ : B →+* μ.M) (d : Fin n → B → B)
    (hd : ∀ i f, ψ (d i f) = c.δ i (ψ f)) {J Y : SquareMatrix n B} (hIndexJ : ∀ b i, ψ (J b i) = c.δ i (c'.t b)) (hY : ∀ i j, ψ (Y i j) = c'.δ j (c.t i))
    (Q : ℕ → B → Prop) (q0 : ∀ k, Q k 0) (cartanForm_map_one : ∀ b i, Q 0 (J b i))
    (complement_mul_add : ∀ k f, Q k f → Q (k + 1) f ∧ ∀ j, Q (k + 1) (∑ i, Y i j * d i f) ∧ ∀ i, Q (k + 1) (Y i j * f)) (l : ℕ) (u : Fin l → Option (Fin n)) (b) :
    ∃ κ : (Fin l → Option (Fin n)) × Fin n → B, (∀ v, Q l (κ v)) ∧
      c'.row (List.ofFn u).reduceOption b = ∑ v, ψ (κ v) • c.row (List.ofFn v.1).reduceOption v.2 := by
  induction l with
  | zero => exact ⟨fun v => J b v.2, fun _ => cartanForm_map_one _ _, by
      rw [Fintype.sum_prod_type, Fintype.sum_unique]; simp only [List.ofFn_zero, hIndexJ]; exact row_nil_change b⟩
  | succ l ih =>
    obtain ⟨κ, a, e⟩ := ih fun i => u i.succ
    have S : ∀ G : (Fin (l + 1) → Option (Fin n)) × Fin n → Vec2 D.n μ.M, ∑ v, G v =
        ∑ v : (Fin l → Option (Fin n)) × Fin n, (G (Fin.cons none v.1, v.2) + ∑ i, G (Fin.cons (some i) v.1, v.2)) := fun G => by
      rw [Fintype.sum_prod_type, ← (Fin.consEquiv fun _ => Option (Fin n)).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Fintype.sum_option _)
    rw [List.ofFn_succ]
    cases u 0 with
    | none => exact ⟨fun v => (v.1 0).elim (κ (Fin.tail v.1, v.2)) fun _ => 0, fun v => by
        beta_reduce; cases v.1 0; exacts [(complement_mul_add _ _ (a _)).1, q0 _], by rw [S]; simpa [List.ofFn_succ] using e⟩
    | some j =>
      refine ⟨fun v => (v.1 0).elim (∑ i, Y i j * d i (κ (Fin.tail v.1, v.2))) fun i => Y i j * κ (Fin.tail v.1, v.2), fun v => by
        beta_reduce; cases v.1 0; exacts [((complement_mul_add _ _ (a _)).2 j).1, ((complement_mul_add _ _ (a _)).2 j).2 _], funext fun p => ?_⟩
      rw [S, List.reduceOption_cons_of_some, show c'.row (j :: _) b p = c'.δ j (c'.row _ b p) from rfl, derivation_expand_in_frame c c', e]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Derivation.leibniz, Finset.mul_sum,
        Finset.sum_mul, Fin.cons_zero, Fin.tail_cons, Option.elim, List.ofFn_succ, Fin.cons_succ, List.reduceOption_cons_of_none,
        List.reduceOption_cons_of_some, hd, hY, ← Finset.sum_add_distrib]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_)
      change _ = _ + _ * c.δ i (c.row _ _ p)
      ring
variable {T : AuxiliaryBounds} {m : T.termModel} {R R' : ℕ} {ξ x : T.X} {ε : T.F →+* ℂ}
theorem frobenius_norm_mono (h : FrobeniusNorm m R) (l : R ≤ R') : FrobeniusNorm m R' :=
  ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.predicate_bound_mono h.2.2.2.2.2 l⟩
theorem representation_bound_mono {f} (h : M.IsBoundedIntegral m R f) (l : R ≤ R') : M.IsBoundedIntegral m R' f :=
  h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).imp fun _ p => ⟨permutation_expansion_mono p.1 l, p.2⟩, k.2.2.2⟩
theorem exists_fraction_field_evaluation (h : FrameworkConditions ξ ε) : ∃ e : T.Ω →+* ℂ, (∀ f, e (T.ι f) = T.ev ξ f) ∧ ∀ f, e (T.φ f) = ε f :=
  have k := IsFractionRing.lift_algebraMap (K := T.Ω) (g := (T.ev ξ).toRingHom) h.1
  ⟨_, k, fun f => let ⟨_, A, _, B, _, _, _, n, e1, e2⟩ := h.2 f
    mul_right_cancel₀ n (((congrArg _ (k B).symm).trans ((map_mul _ _ _).symm.trans ((congrArg _ e1).trans (k A)))).trans e2.symm)⟩
theorem lead {e : T.Ω →+* ℂ} (he : ∀ f, e (T.ι f) = T.ev ξ f) {ω : T.Ω} (h : firstRadius ℂ R (hCrossIntegral m ξ) (e ω)) :
    ∃ P : MvPolynomial m.κ AlgNumbers, productCoeff R P ∧ aeval m.z P ≠ 0 ∧ ∃ u, ω * T.ι (aeval m.z P) = T.ι u := by
  obtain ⟨P, hP, e0, t, n⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgNumbers ℂ) (x := P)).2 fun c h => (mem_coeffs_iff.1 h).elim fun α k =>
    ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((hP.2 α).imp fun _ p => ⟨p.1, p.2.2.2⟩))⟩, k.2.symm⟩
  obtain ⟨p, -, p2, hOptSpec⟩ := K.R.opt P
  have hEvalEq : ∀ t, (p.map (aeval m.z).toRingHom).eval₂ (e.comp T.ι) t = ev (hCrossIntegral m ξ, t) (map (algebraMap AlgNumbers ℂ) P) := fun t => by
    rw [Polynomial.eval₂_map, show (e.comp T.ι).comp (aeval m.z).toRingHom = (aeval (hCrossIntegral m ξ) : MvPolynomial m.κ AlgNumbers →ₐ[AlgNumbers] ℂ).toRingHom from
      RingHom.ext fun G => (he _).trans (comp_aeval_apply _ _ G)]
    exact (hOptSpec ℂ _ t).trans <| Eq.trans (congrArg (aeval · P) (funext fun j => by cases j <;> rfl)) (eval_map _ _ _).symm
  generalize hq : p.map (aeval m.z).toRingHom = q at hEvalEq
  have k : aeval m.z (p.coeff q.natDegree) = q.leadingCoeff :=
    (Polynomial.coeff_map (aeval m.z).toRingHom _).symm.trans (congrArg (Polynomial.coeff · q.natDegree) hq)
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul q ω ((map_eq_zero e).1
    ((Polynomial.hom_eval₂ _ _ _ _).trans ((hEvalEq _).trans e0))))
  exact ⟨_, ⟨(p2 _).1.trans ((Finset.sup_mono (support_map_of_injective P (algebraMap AlgNumbers ℂ).injective).ge).trans hP.1), fun α =>
    ((p2 _).2 α).elim fun α' e => e ▸ K.P.bound_of_injective_map (algebraMap AlgNumbers ℂ) (coeff_map (algebraMap AlgNumbers ℂ) P α' ▸ hP.2 α')⟩, k.trans_ne
      (Polynomial.leadingCoeff_ne_zero.2 fun z => n (by rw [← hEvalEq, z, Polynomial.eval₂_zero])), u, by rw [k, hu, Algebra.smul_def, mul_comm]⟩

end PureShimuraBounds2.C.GenericValueBounds
