/- Reading edition
Proves compatibility of polynomial evaluation with ultrafilter representatives, transfers
preperiodicity through homogeneous maps commuting up to scale and establishes rational
coordinate normalization.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
import P.AdditionalResults.H.HomogeneousMapsAndJacobianIteration
import P.AdditionalResults.O.OrbitHeightsInUltraproducts
set_option autoImplicit false

namespace DerivationHeights.ProjPolynomial
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground
noncomputable section
variable {σ : InfiniteDepthScaling} {τ τ' : Type}

def weightedCopies {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) : τ → L := fun j => aeval x (a j)
theorem weightedCopies_smul {k L : Type} [Field k] [CommRing L] [Algebra k L] {a : τ → MvPolynomial τ' k} {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d)
    (c : L) (x : τ' → L) : weightedCopies a (c • x) = c ^ d • weightedCopies a x := funext fun j => aeval_smul_of_homogeneous2 (h j) c x
theorem aeval_weightedCopies {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) (G : MvPolynomial τ R) :
    aeval (weightedCopies a x) G = aeval x (bind₁ a G) := (aeval_bind₁ x a G).symm
theorem toFiltration_smul2 {k L : Type} [Field k] [CommRing L] [Algebra k L] {I : Ideal (MvPolynomial τ k)} (h : Hom I) {x : τ → L}
    (hx : ∀ G ∈ I, aeval x G = 0) (c : L) : ∀ G ∈ I, aeval (c • x) G = 0 := fun G g => by
  rw [← sum_homogeneousComponent G, map_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [aeval_smul_of_homogeneous2 (homogeneousComponent_isHomogeneous m G), hx _ (h G g m), mul_zero]

def intStep (p : MvPolynomial τ σ.Q) (i : σ.I) : MvPolynomial τ Qbar := ∑ α ∈ p.support, monomial α (σ.rep (p.coeff α) i)
def repTuple (x : τ → σ.Q) (i : σ.I) : τ → Qbar := fun j => σ.rep (x j) i
theorem eventually_rep_coeff2 (p : MvPolynomial τ σ.Q) (α : τ →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (p.coeff α) i = (intStep p i).coeff α := by
  classical
  simp only [intStep, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · exact .of_forall fun _ => rfl
  · rw [notMem_support_iff.1 h]; exact σ.zero_represents_zero
theorem homogeneous_rep_polynomial {p : MvPolynomial τ σ.Q} {d : ℕ} (h : p.IsHomogeneous d) (i : σ.I) : (intStep p i).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ a => isHomogeneous_monomial _ (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
theorem eventually_rep_aeval (p : MvPolynomial τ σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval x p) i = aeval (repTuple x i) (intStep p i) := by
  have e : ∀ a : σ.Q, Germ.coeRingHom (σ.U : Filter σ.I) (σ.rep a) = a := σ.coe_rep
  refine (σ.eventually_rep_eq_of_eq_coe (a := aeval x p) (f := ∑ α ∈ p.support, σ.rep (p.coeff α) * ∏ j ∈ α.support, σ.rep (x j) ^ α j) ?_).mono fun i h => ?_
  · change _ = Germ.coeRingHom (σ.U : Filter σ.I) _
    simp only [map_sum, map_mul, map_prod, map_pow, e]
    rw [aeval_def, eval₂_eq]; rfl
  · rw [h, intStep, map_sum]
    simp only [aeval_monomial, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]; rfl
theorem eventually_rep_eval_family [Finite τ] (a : τ → MvPolynomial τ' σ.Q) (x : τ' → σ.Q) :
    ∀ᶠ i in σ.U, repTuple (weightedCopies a x) i = weightedCopies (fun j => intStep (a j) i) (repTuple x i) :=
  (eventually_all.2 fun j => eventually_rep_aeval (a j) x).mono fun _ h => funext h
theorem eventually_rep_smul [Finite τ] (c : σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, repTuple (c • x) i = σ.rep c i • repTuple x i :=
  (eventually_all.2 fun j => σ.represents_real_smul c (x j)).mono fun _ h => funext h
theorem mapFilt (D : FrameReduction σ) (j) : (D.F j).IsHomogeneous D.δ := fun α h => by_contra fun n => by
  obtain ⟨i, a, b⟩ := ((D.lim j α).and (σ.eventually_rep_eq_zero_iff ((D.F j).coeff α))).exists
  exact h (b.1 (a.trans (by_contra fun e => n (D.fHomogeneous i j e))))
theorem eventually_f_eq_reduce (D : FrameReduction σ) : ∀ᶠ i in σ.U, D.f i = fun j => intStep (D.F j) i := by
  refine (eventually_all.2 fun j => (eventually_all_finite (Finsupp.finite_of_degree_le D.δ)).2 fun α _ =>
    (D.lim j α).and (eventually_rep_coeff2 (D.F j) α)).mono fun i h => funext fun j => MvPolynomial.ext _ _ fun α => ?_
  by_cases e : α.degree = D.δ
  · exact (h j α e.le).1.symm.trans (h j α e.le).2
  · exact ((D.fHomogeneous i j).coeff_eq_zero e).trans ((homogeneous_rep_polynomial (mapFilt D j) i).coeff_eq_zero e).symm
theorem eventually_rep_dynamics (D : FrameReduction σ) (x : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, repTuple (map_mem2 D.F x) i = map_mem2 (D.f i) (repTuple x i) := by
  filter_upwards [eventually_f_eq_reduce D, eventually_rep_eval_family D.F x] with i a b
  rw [a]; exact b
theorem exists_eventually_eq_rep_vector [Finite τ] (z : σ.I → τ → Qbar) : ∃ x : τ → σ.Q, ∀ᶠ i in σ.U, repTuple x i = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → Qbar) : σ.Q), (eventually_all.2 fun j => σ.rep_coe fun i => z i j).mono fun _ h => funext h⟩
theorem eventually_forall_of_forall_rep [Finite τ] {Φ : σ.I → (τ → Qbar) → Prop} (h : ∀ x : τ → σ.Q, ∀ᶠ i in σ.U, Φ i (repTuple x i)) : ∀ᶠ i in σ.U, ∀ z, Φ i z := by
  have : ∀ i, ∃ z, Φ i z → ∀ z', Φ i z' := fun i => by
    by_cases a : ∀ z', Φ i z'
    · exact ⟨0, fun _ => a⟩
    · obtain ⟨z, a⟩ := not_forall.1 a
      exact ⟨z, fun b => (a b).elim⟩
  choose z hz using this
  obtain ⟨x, hx⟩ := exists_eventually_eq_rep_vector z
  filter_upwards [h x, hx] with i a b
  exact hz i (b ▸ a)
theorem exists_zeroSet_characterization [Finite τ] (I : Ideal (MvPolynomial τ σ.Q)) :
    ∃ V : σ.I → Set (τ → Qbar), ∀ x : τ → σ.Q, I ≤ defectIdeal σ.Q x ↔ ∀ᶠ i in σ.U, repTuple x i ∈ V i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  refine ⟨fun i => {z | ∀ g ∈ s, aeval z (intStep g i) = 0}, fun x => Submodule.span_le.trans
    (Iff.trans (forall₂_congr fun g _ => ?_) (eventually_all_finset s).symm)⟩
  have e : ∀ᶠ i in σ.U, aeval (repTuple x i) (intStep g i) = 0 ↔ aeval x g = 0 := by
    filter_upwards [eventually_rep_aeval g x, σ.eventually_rep_eq_zero_iff (aeval x g)] with i a b
    rwa [← a]
  exact ⟨fun h => e.mono fun _ a => a.2 h, fun h => let ⟨_, a, b⟩ := (h.and e).exists; b.1 a⟩
theorem scaledGermValuation {k : Type} [Field k] (V : Set (τ' → k)) (f' : (τ' → k) → τ' → k) (f : (τ → k) → τ → k) (a : (τ' → k) → τ → k) {δ d : ℕ}
    (hf : ∀ (c : k) y, f (c • y) = c ^ δ • f y) (ha : ∀ (c : k) x, a (c • x) = c ^ d • a x)
    (h : ∀ z ∈ V, f' z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f' z) = c • f (a z)) {z} (hz : z ∈ V) {m n : ℕ} {c : k}
    (e : f'^[n] z = c • f'^[m] z) : ∃ c' : k, f^[n] (a z) = c' • f^[m] (a z) := by
  have l : ∀ n, f'^[n] z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f'^[n] z) = c • f^[n] (a z) := fun n => by
    induction n with
    | zero => exact ⟨hz, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨v, c, c0, e⟩ := ih
      obtain ⟨v', c', c1, e'⟩ := h _ v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨v', c' * c ^ δ, mul_ne_zero c1 (pow_ne_zero _ c0), by rw [e', e, hf, mul_smul]⟩
  obtain ⟨-, p, p0, hp⟩ := l n
  obtain ⟨-, q, -, hq⟩ := l m
  exact ⟨p⁻¹ * (c ^ d * q), by rw [mul_smul, mul_smul, ← hq, ← ha, ← e, hp, inv_smul_smul₀ p0]⟩
theorem maps_zero_set_to_self (D : FrameReduction σ) {x : Fin (D.M + 1) → σ.Q} (h : D.I ≤ defectIdeal σ.Q x) : D.I ≤ defectIdeal σ.Q (map_mem2 D.F x) := fun G g =>
  (aeval_weightedCopies D.F x G).trans (h (D.maps G g))
theorem mem_points_of_semiconjugacy (D D' : FrameReduction σ) (a : Fin (D.M + 1) → FinSuccPolynomial D'.M σ.Q) {d : ℕ} (ha : ∀ j, (a j).IsHomogeneous d)
    (h : ∀ x : Fin (D'.M + 1) → σ.Q, D'.I ≤ defectIdeal σ.Q x → ∃ c : σ.Q, c ≠ 0 ∧ weightedCopies a (map_mem2 D'.F x) = c • map_mem2 D.F (weightedCopies a x)) {x} (hx : x ∈ D'.P)
    (h0 : weightedCopies a x ≠ 0) (h1 : D.I ≤ defectIdeal σ.Q (weightedCopies a x)) (h2 : ∀ j, firstRadius (weightedCopies a x j)) : weightedCopies a x ∈ D.P := by
  obtain ⟨V, hV⟩ := exists_zeroSet_characterization D'.I
  have E : ∀ᶠ i in σ.U, ∀ z ∈ V i, map_mem2 (D'.f i) z ∈ V i ∧ ∃ c : Qbar, c ≠ 0 ∧
      weightedCopies (fun j => intStep (a j) i) (map_mem2 (D'.f i) z) = c • map_mem2 (D.f i) (weightedCopies (fun j => intStep (a j) i) z) :=
    eventually_forall_of_forall_rep fun x => Ultrafilter.eventually_imp.2 fun v => by
      have v := (hV x).2 v
      obtain ⟨c, c0, e⟩ := h x v
      filter_upwards [(hV _).1 (maps_zero_set_to_self D' v), eventually_rep_dynamics D' x, eventually_rep_eval_family a (map_mem2 D'.F x), eventually_rep_eval_family a x, eventually_rep_dynamics D (weightedCopies a x),
        eventually_rep_smul c (map_mem2 D.F (weightedCopies a x)), σ.eventually_rep_eq_zero_iff c] with i e1 e2 hMulLe63 hEvalEq58 hEval50 hComp30 hNonzero37
      rw [← e2, ← hMulLe63, ← hEvalEq58, ← hEval50]
      exact ⟨e1, _, fun z => c0 (hNonzero37.1 z), by rw [e, hComp30]⟩
  refine ⟨h0, h1, h2, ?_⟩
  filter_upwards [E, (hV x).1 hx.2.1, hx.2.2.2, eventually_rep_eval_family a x] with i e1 e2 ⟨m, n, c, combinedGeneratorSystem, hMulLe63⟩ hEvalEq58
  obtain ⟨c', e⟩ := scaledGermValuation (V i) _ _ _ (weightedCopies_smul (D.fHomogeneous i)) (weightedCopies_smul fun j => homogeneous_rep_polynomial (ha j) i) e1 e2 hMulLe63
  rw [← hEvalEq58] at e
  exact ⟨m, n, c', combinedGeneratorSystem, e⟩

theorem eventually_rational_ratCast (q : ℚ) : firstRadius (q : σ.Q) := (σ.represents_const q).mono fun _ h => ⟨q, by rwa [map_ratCast] at h⟩
theorem isAlgebraicOverCoords_add {a b : σ.Q} (h : firstRadius a) (h' : firstRadius b) : firstRadius (a + b) := by
  filter_upwards [h, h', σ.represents_add a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p + q, by rw [e2, e, e', Rat.cast_add]⟩
theorem isAlgebraicOverCoords_mul {a b : σ.Q} (h : firstRadius a) (h' : firstRadius b) : firstRadius (a * b) := by
  filter_upwards [h, h', σ.represents_real_smul a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p * q, by rw [e2, e, e', Rat.cast_mul]⟩
theorem isAlgebraicOverCoords_inv {a : σ.Q} (h : firstRadius a) : firstRadius a⁻¹ := by
  filter_upwards [h, σ.eventually_rep_inv a] with i ⟨p, e⟩ e2
  exact ⟨p⁻¹, by rw [e2, e, Rat.cast_inv]⟩
theorem isAlgebraicOverCoords_neg {a : σ.Q} (h : firstRadius a) : firstRadius (-a) := by simpa using isAlgebraicOverCoords_mul (eventually_rational_ratCast (-1)) h
theorem smul_mem_points (D : FrameReduction σ) {x} (hx : x ∈ D.P) {c : σ.Q} (c0 : c ≠ 0) (r : firstRadius c) : c • x ∈ D.P := by
  have e : ∀ y : Fin (D.M + 1) → σ.Q, weightedCopies (fun j => C c * X j) y = c • y := fun y => funext fun j => by simp [weightedCopies]
  have := mem_points_of_semiconjugacy D D (fun j => C c * X j) (fun j => (isHomogeneous_X _ j).C_mul c) (fun y _ => ⟨c * (c ^ D.δ)⁻¹,
    mul_ne_zero c0 (inv_ne_zero (pow_ne_zero _ c0)), by
      rw [e, e, mul_smul]
      exact congrArg _ ((eq_inv_smul_iff₀ (pow_ne_zero _ c0)).2 (weightedCopies_smul (mapFilt D) c y).symm)⟩) hx
  rw [e] at this
  exact this (smul_ne_zero c0 hx.1) (toFiltration_smul2 D.hom hx.2.1 c) fun j => isAlgebraicOverCoords_mul r (hx.2.2.1 j)
theorem normalize_coord_mem_points (D : FrameReduction σ) {x} (hx : x ∈ D.P) {j} (h : x j ≠ 0) : (x j)⁻¹ • x ∈ D.P ∧ ((x j)⁻¹ • x) j = 1 :=
  ⟨smul_mem_points D hx (inv_ne_zero h) (isAlgebraicOverCoords_inv (hx.2.2.1 j)), inv_mul_cancel₀ h⟩
theorem affine_height_comp_le [Fintype τ] [Fintype τ'] (x : τ → Qbar) (g : τ' → τ) : algebraicTupleLogHeight (x ∘ g) ≤ algebraicTupleLogHeight x :=
  (affineHeight_comp_embedding (HeightElimination.gen x) fun i => ⟨x (g i), HeightElimination.mem_gen2 x _⟩).trans_le
    (div_le_div_of_nonneg_right (Height.logHeight_comp_le g fun i => (⟨x i, HeightElimination.mem_gen2 x i⟩ : (HeightElimination.gen x).F)) (Nat.cast_nonneg _))
theorem finite_rational_bounded_height (B : ℝ) : {a : Qbar | (∃ q : ℚ, a = q) ∧ algebraicTupleLogHeight ![1, a] ≤ B}.Finite := by_contra fun h => by
  let e := Set.Infinite.natEmbedding _ h
  obtain ⟨m, n, combinedGeneratorSystem, c, hc⟩ := Scheme2.exists_proportional_of_bounded_height ⟨⊥, inferInstance⟩ (fun n => ![1, (e n).1])
    (fun n => Fin.forall_fin_two.2 ⟨one_mem _, by obtain ⟨q, hq⟩ := (e n).2.1; exact hq ▸ SubfieldClass.ratCast_mem _ q⟩)
    (fun n z => one_ne_zero (congrFun z 0)) B fun n => (e n).2.2
  have c1 : (1 : Qbar) = c * 1 := congrFun hc 0
  have c2 : (e m).1 = c * (e n).1 := congrFun hc 1
  exact combinedGeneratorSystem (e.injective (Subtype.ext (by rw [c2, ← mul_one c, ← c1, one_mul])))

end
end DerivationHeights.ProjPolynomial
