/- Reading edition
Proves frame derivations commute and expand in any other frame, and relates specialized
iterated derivatives of coordinate functions to vanishing of the period-map kernel at
regular points.
-/

import P.PureShimura.Q.QuasiPeriodicFieldsAndJetRows
import P.PureShimura.S.SquareZeroLieFrameLifting
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.W.WronskianJacobianDeterminants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Complex Filter Topology PureShimura2.L
open scaleFactor5 (LocalAlgebraicChart)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (w0 negI_mul_negI ResidueVector shift adjoint_holoProj_eigen adjoint_antiholoProj_eigen holoProj_eq_self_of_eigen mem_periodPoints_of_mem_domain holoProj_mulVec_eq antiholoProj_mulVec_eq)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n n' : ℕ} (c : FiniteCoords μ n) {y : Vec2 D.n ℝ} {x : Vec2 D.n ℂ}

theorem bracket_eq_zero_of_neg_I_eigen (h : y ∈ D.X) {u z : Vec2 D.n ℂ} (a : D.complexAdjoint y *ᵥ u = -I • u) (b : D.complexAdjoint y *ᵥ z = -I • z) : ad D.L ℂ u *ᵥ z = 0 :=
  w0 (E := (D.complexAdjoint y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) negI_mul_negI (ResidueVector (mem_periodPoints_of_mem_domain h)) (shift a) b
theorem basis_neg_I_eigen_at_basepoint (p : Fin K.N) : D.complexAdjoint D.y₀ *ᵥ K.Bᵀ p = -I • K.Bᵀ p := by
  have := FunctionalTranscendence.WronskianJacobian.adjoint_mulVec_basis_eq_neg_I K.toThetaCoordinateChange (Pi.single p 1)
  rwa [mulVec_single_one] at this
theorem sum_derivations_expand (s : Fin K.N → μ.M) (a : μ.M) :
    ∑ p, s p * μ.ξ (K.Bᵀ p) a = ∑ i, (∑ p, s p * μ.ξ (K.Bᵀ p) (c.t i)) * c.δ i a := by
  simp only [c.ch _ a, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
theorem derivation_expand_in_frame (c' : FiniteCoords μ n') (j : Fin n') (a : μ.M) : c'.δ j a = ∑ i, c'.δ j (c.t i) * c.δ i a := by
  rw [c'.sp j a, sum_derivations_expand c]
  simp only [← c'.sp]
theorem frame_derivations_commute (i j : Fin n) (a : μ.M) : c.δ i (c.δ j a) = c.δ j (c.δ i a) := by
  have e : ∀ i j a, c.δ i (c.δ j a) = ∑ p, c.δ i (c.δ j (μ.v p)) * μ.ξ (K.Bᵀ p) a +
      ∑ p, ∑ q, c.δ j (μ.v p) * c.δ i (μ.v q) * μ.ξ (K.Bᵀ q) (μ.ξ (K.Bᵀ p) a) := fun i j a => by
    rw [c.sp j a, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Derivation.leibniz, c.sp i (μ.ξ _ _), smul_eq_mul, smul_eq_mul, mul_sum, add_comm, mul_comm]
    simp only [mul_assoc]
  have k : ∀ a, c.δ i (c.δ j a) - c.δ j (c.δ i a) =
      ∑ p, (c.δ i (c.δ j (μ.v p)) - c.δ j (c.δ i (μ.v p))) * μ.ξ (K.Bᵀ p) a := fun a => by
    rw [e i j a, e j i a, sum_comm]
    simp only [sub_mul, sum_sub_distrib]
    refine (congrArg (_ + · - _) (sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_)).trans (add_sub_add_right_eq_sub _ _ _)
    have := μ.monoElt (K.Bᵀ p) (K.Bᵀ q) a
    rw [bracket_eq_zero_of_neg_I_eigen EntrywiseAnalyticAt.P.base_point_mem_domain (basis_neg_I_eigen_at_basepoint p) (basis_neg_I_eigen_at_basepoint q), map_zero, Derivation.zero_apply, neg_zero, sub_eq_zero] at this
    rw [this, mul_comm (c.δ j _)]
  rw [← sub_eq_zero, k, sum_derivations_expand c]
  simp [← k, c.dt, apply_ite (c.δ _)]

theorem vanishing_of_lattice_translates : EffectiveBoundStatement := fun D K μ n c => ⟨frame_derivations_commute c, fun n' c' B h k => by
  have hRowSpanAux : ∀ {k} {b r}, b ∈ B → r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} →
      b • r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} := fun p q => Submodule.smul_mem _ (⟨_, p⟩ : B) q
  have hDeltaSmul : ∀ i (b : μ.M) (r : Vec2 D.n μ.M), c.δ i ∘ (b • r) = b • c.δ i ∘ r + c.δ i b • r := fun i b r =>
    funext fun l => by simp [mul_comm]
  have up : ∀ k i, ∀ r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a},
      c.δ i ∘ r ∈ Submodule.span B {r | ∃ u a, u.length < k + 1 ∧ r = c.row u a} := fun k i r m => by
    induction m using Submodule.span_induction with
    | mem r a => obtain ⟨u, a, p, rfl⟩ := a; exact Submodule.subset_span ⟨i :: u, a, Nat.succ_lt_succ p, rfl⟩
    | zero => exact (congrArg (· ∈ _) (funext fun l => map_zero (c.δ i))).mpr (zero_mem _)
    | add r r' _ _ a b => exact (congrArg (· ∈ _) (funext fun l => map_add (c.δ i) _ _)).mpr (add_mem a b)
    | smul b r m a => exact (congrArg (· ∈ _) (hDeltaSmul i b r)).mpr (add_mem (hRowSpanAux b.2 a) (hRowSpanAux ((h i).1 _ b.2)
        (Submodule.span_mono (by rintro _ ⟨u, a, p, e⟩; exact ⟨u, a, p.trans k.lt_succ_self, e⟩) m)))
  induction k with
  | zero => exact fun w b => (congrArg (· ∈ _) (funext fun l => by simp [FiniteCoords.row, c.ch _ (c'.t b), mul_comm])).mpr (zero_mem _)
  | succ k ih =>
    intro w b
    refine (congrArg (· ∈ _) (funext fun l => ?_)).mpr (sum_mem (t := univ) fun i _ => hRowSpanAux ((h i).2 (w 0)).2 (add_mem
      (up k i _ (ih (fun j => w j.succ) b)) (sum_mem (t := univ) fun u : Fin k → Fin n => fun _ => sum_mem (t := univ) fun a _ =>
        hRowSpanAux ((h i).1 _ (B.mul_mem (B.prod_mem (t := univ) fun j _ => ((h (u j)).2 (w j.succ)).2) ((h a).2 b).1))
          (Submodule.subset_span ⟨List.ofFn u, a, by simp, rfl⟩))))
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, List.ofFn_succ, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_apply, show c'.row (_ :: _) b l = c'.δ (w 0) (c'.row _ b l) from rfl, derivation_expand_in_frame c c', ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_sub, map_sum, smul_eq_mul,
      show ∀ u a, c.row (i :: u) a l = c.δ i (c.row u a l) from fun _ _ => rfl, fun x u a => (c.δ i).leibniz x (c.row u a l)]
    rw [sub_add, mul_sub, ← sum_sub_distrib, mul_sum]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a _ => by ring⟩

variable (μ y) in
def consistentBlockSum (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
section
variable (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem consistentBlockSum.add (h : consistentBlockSum μ y a z) (h' : consistentBlockSum μ y a' z') : consistentBlockSum μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem consistentBlockSum.mul (h : consistentBlockSum μ y a z) (h' : consistentBlockSum μ y a' z') : consistentBlockSum μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem consistentBlockSum.const (z : ℂ) : consistentBlockSum μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem consistentBlockSum.topPath : consistentBlockSum μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ consistentBlockSum.const hy 0
theorem consistentBlockSum.one2 : consistentBlockSum μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ consistentBlockSum.const hy 1
theorem consistentBlockSum.smul (s : ℂ) (h : consistentBlockSum μ y a z) : consistentBlockSum μ y (s • a) (s * z) := Algebra.smul_def s a ▸ (consistentBlockSum.const hy s).mul hy h
theorem consistentBlockSum.neg2 (h : consistentBlockSum μ y a z) : consistentBlockSum μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem consistentBlockSum.sum2 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, consistentBlockSum μ y (a i) (z i)) (s : Finset ι) :
    consistentBlockSum μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact consistentBlockSum.topPath hy
  | cons i s m ih => rw [sum_cons, sum_cons]; exact (h i).add hy ih
theorem consistentBlockSum.abelianProd {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, consistentBlockSum μ y (a i) (z i)) (s : Finset ι) :
    consistentBlockSum μ y (∏ i ∈ s, a i) (∏ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact consistentBlockSum.one2 hy
  | cons i s m ih => rw [prod_cons, prod_cons]; exact (h i).mul hy ih
theorem consistentBlockSum.sum_mul2 {ι : Type} [Fintype ι] {a b : ι → μ.M} (h : ∀ i, a i ∈ μ.O y ∧ consistentBlockSum μ y (b i) 0) : consistentBlockSum μ y (∑ i, a i * b i) 0 := by
  simpa using consistentBlockSum.sum2 hy (fun i => consistentBlockSum.mul hy ⟨(h i).1, rfl⟩ (h i).2) univ
theorem xi_mem_local_ring (h : a ∈ μ.O y) (x : Vec2 D.n ℂ) : μ.ξ x a ∈ μ.O y := ((μ.hom y hy).2.2.2 a h).2.1 x
theorem xi_basis_specializes (x : Vec2 D.n ℂ) (p : Fin K.N) : consistentBlockSum μ y (μ.ξ x (μ.v p)) ((K.A *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x) p) := by
  have mv : ∀ {ι κ : Type} [Fintype κ] {S : Matrix ι κ μ.M} {S' : Matrix ι κ ℂ} {u u'}, (∀ i j, consistentBlockSum μ y (S i j) (S' i j)) →
      (∀ j, consistentBlockSum μ y (u j) (u' j)) → ∀ i, consistentBlockSum μ y ((S *ᵥ u) i) ((S' *ᵥ u') i) := fun h h' i =>
    consistentBlockSum.sum2 hy (fun j => (h i j).mul hy (h' j)) univ
  have Z : ∀ i j, consistentBlockSum μ y (ad D.L μ.M (K.B.map (algebraMap ℂ μ.M) *ᵥ μ.v) i j) (ad D.L ℂ (D.co D.y₀ y) i j) := fun i j => by
    rw [← (K.bij.2 y hy).2.2, ad, ad, Matrix.sum_apply, Matrix.sum_apply]
    exact consistentBlockSum.sum2 hy (fun k => (mv (fun i j => consistentBlockSum.const hy (K.B i j)) (μ.hom y hy).2.1 k).mul hy
      ((congrArg (consistentBlockSum μ y · _) (map_intCast (algebraMap ℂ μ.M) (D.L.c k i j))).mp (consistentBlockSum.const hy _))) univ
  have hConstEval := fun j => consistentBlockSum.const (μ := μ) hy (x j)
  rw [congrFun (μ.periodVariable x) p, Datum2.e2, ad_neg, neg_sq, sub_eq_add_neg]
  simp only [add_mulVec, one_mulVec, neg_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  exact mv (fun i j => consistentBlockSum.const hy (K.A i j)) (fun j => ((hConstEval j).add hy ((mv Z hConstEval j).neg2 hy)).add hy
    (consistentBlockSum.mul hy (by simpa only [map_inv₀, map_ofNat] using consistentBlockSum.const (μ := μ) hy 2⁻¹) (mv Z (mv Z hConstEval) j))) p
end

theorem row_dotProduct (w : List (Fin n)) (b : Fin n) (x : Vec2 D.n ℂ) :
    c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = w.foldr (c.δ · ·) (μ.ξ x (c.t b)) := by
  induction w with
  | nil =>
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    exact (sum_congr rfl fun k _ => by rw [map_smul, Derivation.smul_apply, Algebra.smul_def, mul_comm]; rfl).trans
      (derivation_finset_sum_apply6 _ _ _).symm
  | cons i w ih =>
    rw [List.foldr_cons, ← ih, dotProduct, dotProduct, map_sum]
    exact sum_congr rfl fun k _ => by simp [FiniteCoords.row, mul_comm]
variable {c}
theorem foldr_mem (r : c.weightedSimplex y) (w : List (Fin n)) {a : μ.M} (h : a ∈ μ.O y) : w.foldr (c.δ · ·) a ∈ μ.O y := by
  induction w with
  | nil => exact h
  | cons i w ih => exact (r.2 i).2 _ ih
theorem row_mem2 (r : c.weightedSimplex y) (w : List (Fin n)) (b : Fin n) (k : Fin D.n) : c.row w b k ∈ μ.O y :=
  foldr_mem r w (xi_mem_local_ring r.1 (r.2 b).1 _)
theorem iterated_derivation_specializes (r : c.weightedSimplex y) (w : List (Fin n)) (b : Fin n) (x : Vec2 D.n ℂ) :
    consistentBlockSum μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) ((μ.val y ∘ c.row w b) ⬝ᵥ x) :=
  row_dotProduct c w b x ▸ consistentBlockSum.sum2 r.1 (fun k => consistentBlockSum.mul r.1 ⟨row_mem2 r w b k, rfl⟩ (consistentBlockSum.const r.1 (x k))) univ
theorem vanishing_order_iff_iterated (r : c.weightedSimplex y) {k : ℕ} : c.AnnihilatesRows y k x ↔ ∀ (w : List (Fin n)) b, w.length ≤ k →
    consistentBlockSum μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) 0 :=
  forall₃_congr fun w b _ => ⟨fun e => e ▸ iterated_derivation_specializes r w b x, fun e => (iterated_derivation_specializes r w b x).2.symm.trans e.2⟩

variable (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties)
include ch idealUnit
theorem mulVec_eq_zero_iff (hy : y ∈ D.X) : D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := by
  have m := EntrywiseAnalyticAt.P.chart_single_step_contraction ch idealUnit hy
  have i := mul_nonsing_inv _ m.u
  have p := (((ch D).1 _ EntrywiseAnalyticAt.P.base_point_mem_domain).2 y hy).1
  rw [← inv_eq_left_inv (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.e2_neg_mul_self D.mem (p ▸ adjoint_holoProj_eigen D.mem _))]
  have k : ∀ u z, FunctionalTranscendence.WronskianJacobian.bounded_generated_field_properties D (EntrywiseAnalyticAt.P.E D y *ᵥ u) z = FunctionalTranscendence.WronskianJacobian.bounded_generated_field_properties D u ((EntrywiseAnalyticAt.P.E D y)⁻¹ *ᵥ z) := fun u z => by
    conv_lhs => rw [← one_mulVec z, ← i, ← mulVec_mulVec, FunctionalTranscendence.WronskianJacobian.killingForm_mulVec_mulVec, harm.killingMatrix2 (EntrywiseAnalyticAt.P.chart2 ch idealUnit hy).1.2 i]
    exact (toBilin'_apply' _ _ _).symm
  have nd : ∀ z, (∀ u, FunctionalTranscendence.WronskianJacobian.bounded_generated_field_properties D u z = 0) → z = 0 := fun z h => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (funext fun j =>
    (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (h _)))
  refine ⟨fun h => nd _ fun u => ?_, fun h => nd _ fun u => ?_⟩
  · rw [FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, ← mul_nonsing_inv_cancel_left _ (D.bracket2 y) m.u, ← m.b, ← mulVec_mulVec, k, ← mulVec_mulVec,
      ← FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, h, map_zero]
  · rw [FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, ← k, mulVec_mulVec, ← m.a, ← mulVec_mulVec, ← FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, h, map_zero]
theorem derivations_vanish_iff (hy : y ∈ D.X) : (∀ a ∈ μ.O y, consistentBlockSum μ y (μ.ξ x a) 0) ↔ D.pm y *ᵥ x = 0 := by
  rw [← mulVec_eq_zero_iff ch idealUnit hy, ← K.exists_fourth_roots.2, ← mulVec_mulVec]
  refine ⟨fun h => by rw [funext fun p => (xi_basis_specializes hy x p).2.symm.trans (h _ ((μ.hom y hy).2.1 p).1).2]; exact mulVec_zero _,
    fun h a m => ?_⟩
  have := K.op.2.2.2.1 (h.trans (mulVec_zero _).symm)
  rw [μ.ch]
  simpa only [mul_comm] using consistentBlockSum.sum_mul2 hy fun p => ⟨xi_mem_local_ring hy m (K.Bᵀ p), (congrArg (consistentBlockSum μ y _) (congrFun this p)).mp (xi_basis_specializes hy x p)⟩
theorem kernel_of_eigen_conditions (sp : SpanCongruenceBound) (hy : y ∈ D.X) (h : ∀ z, D.complexAdjoint y *ᵥ z = -I • z → D.pm y *ᵥ D.e2 z *ᵥ x = 0) : stripRegion D x :=
  sp D x (.inl fun y' m => (mulVec_eq_zero_iff (D := EntrywiseAnalyticAt.P.channelSide hy) ch idealUnit ((EntrywiseAnalyticAt.P.rebased_domain_eq hy).ge m)).1 (h _ (by
    change D.complexAdjoint y *ᵥ -D.co y y' = -I • -D.co y y'
    rw [← (((ch D).1 _ hy).2 y' m).1, mulVec_neg, smul_neg]; exact congrArg _ (adjoint_holoProj_eigen (mem_periodPoints_of_mem_domain hy) _))))

theorem jets (sp : SpanCongruenceBound) : DerivationFromBoundedRelations := fun D K μ n c => by
  have hPmZeroOfAdjointZero : ∀ x y, D.complexAdjoint y *ᵥ x = 0 → D.pm y *ᵥ x = 0 := fun x y h => by simp [holoProj_mulVec_eq, h]
  have z : ∀ x, stripRegion D x → ∀ (w : List (Fin n)) a, w.foldr (c.δ · ·) (μ.ξ x a) = 0 := fun x h w a => by
    rw [μ.ch, sum_eq_zero fun p _ => mul_eq_zero_of_left (((μ.hom _ EntrywiseAnalyticAt.P.base_point_mem_domain).2.2.2 _ (xi_basis_specializes EntrywiseAnalyticAt.P.base_point_mem_domain x p).1).2.2.2.2.1
      (eventually_mem_nhdsWithin.mono fun y hy => ((derivations_vanish_iff ch idealUnit hy).2 (hPmZeroOfAdjointZero x y (h y hy)) _ ((μ.hom y hy).2.1 p).1).2)) _]
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih, map_zero]
  refine ⟨fun x h w b => (row_dotProduct c w b x).trans (z x h w _), fun y r => ?_⟩
  have hy := r.1
  have t := fun x b => xi_mem_local_ring hy (r.2 b).1 x
  have d := fun i => (r.2 i).2
  have ex : ∀ x, (∀ b, consistentBlockSum μ y (μ.ξ x (c.t b)) 0) → D.pm y *ᵥ x = 0 := fun x h => (derivations_vanish_iff ch idealUnit hy).1 fun a m => by
    rw [c.ch]; simpa only [mul_comm] using consistentBlockSum.sum_mul2 hy fun b => ⟨d b a m, h b⟩
  have monoElt : ∀ x z b, μ.ξ (ad D.L ℂ z *ᵥ x) (c.t b) = ∑ i, c.δ i (μ.ξ z (c.t b)) * μ.ξ x (c.t i) +
      -∑ i, μ.ξ z (c.t i) * c.δ i (μ.ξ x (c.t b)) := fun x z b => by
    simp only [mul_comm (c.δ _ _), ← c.ch]
    linear_combination μ.monoElt z x (c.t b)
  have s0 : ∀ x, c.AnnihilatesRows y 1 x → D.pm y *ᵥ x = 0 ∧ ∀ z, D.pm y *ᵥ ad D.L ℂ z *ᵥ x = 0 := fun x h =>
    have h := (vanishing_order_iff_iterated r).1 h
    ⟨ex x fun b => h [] b zero_le_one, fun z => ex _ fun b => by
      simpa only [monoElt, neg_zero, add_zero, List.foldr] using (consistentBlockSum.sum_mul2 hy fun i => ⟨d i _ (t z b), h [] i zero_le_one⟩).add hy
        ((consistentBlockSum.sum_mul2 hy fun i => ⟨t z i, h [i] b le_rfl⟩).neg2 hy)⟩
  have hOrderOneOfVanish : ∀ x, (∀ b, consistentBlockSum μ y (μ.ξ x (c.t b)) 0 ∧ ∀ i, consistentBlockSum μ y (c.δ i (μ.ξ x (c.t b))) 0) → c.AnnihilatesRows y 1 x := fun x h =>
    (vanishing_order_iff_iterated r).2 fun w b l => match w, l with
      | [], _ => (h b).1
      | [i], _ => (h b).2 i
  have one : ∀ x (s : ℂ), D.pm y *ᵥ x = 0 → (∀ z, D.pm y *ᵥ (ad D.L ℂ z *ᵥ x + s • z) = 0) → ∀ i b,
      consistentBlockSum μ y (c.δ i (μ.ξ x (c.t b)) + -(s • c.δ i (c.t b))) 0 := fun x s h h' i b => by
    rw [c.sp i (μ.ξ _ _), c.sp i (c.t b), smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    simp only [← mul_smul_comm, ← mul_neg, ← mul_add]
    refine consistentBlockSum.sum_mul2 hy fun p => ⟨d i _ ((μ.hom y hy).2.1 p).1, ?_⟩
    have := ((derivations_vanish_iff ch idealUnit hy).2 h _ (t (K.Bᵀ p) b)).add hy (((derivations_vanish_iff ch idealUnit hy).2 (h' (K.Bᵀ p)) _ (r.2 b).1).neg2 hy)
    rw [neg_zero, add_zero, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply] at this
    exact (congrArg (consistentBlockSum μ y · 0) (by linear_combination μ.monoElt (K.Bᵀ p) x (c.t b))).mpr this
  have hAtY := ResidueVector (mem_periodPoints_of_mem_domain hy)
  have mp : ∀ x, D.pm y *ᵥ D.bracket2 y *ᵥ x = 0 := fun x => by
    rw [holoProj_mulVec_eq, adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain hy), sub_eq_zero.2 (by rw [mulVec_smul, adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain hy)]), smul_zero]
  have hPmAdMulVecZero : ∀ x z, D.pm y *ᵥ ad D.L ℂ z *ᵥ D.bracket2 y *ᵥ x = 0 := fun x z => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change FunctionalTranscendence.WronskianJacobian.bounded_generated_field_properties D _ _ = 0
      rw [FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, ad_mul_vec_antisymm, map_neg, FunctionalTranscendence.WronskianJacobian.killingForm_ad_skew, mulVec_mulVec, EntrywiseAnalyticAt.P.exists_fourth_roots hy (adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain hy) x), zero_mulVec]
      simp)))
  refine ⟨fun x => ⟨⟨fun h => ex x fun b => (vanishing_order_iff_iterated r).1 h [] b le_rfl, fun h => (vanishing_order_iff_iterated r).2 fun w b l =>
    List.length_eq_zero_iff.1 (Nat.le_zero.1 l) ▸ (derivations_vanish_iff ch idealUnit hy).2 h _ (r.2 b).1⟩, ⟨fun h => kernel_of_eigen_conditions ch idealUnit sp hy fun u e => ?_,
      fun h w b l => ?_⟩, fun h => kernel_of_eigen_conditions ch idealUnit sp hy fun u _ => ?_, fun h => (vanishing_order_iff_iterated r).2 fun w b _ =>
        (z x h w _).symm ▸ consistentBlockSum.topPath hy⟩, fun i b => ?_⟩
  · obtain ⟨h0, h1⟩ := s0 x h
    have a0 : D.complexAdjoint y *ᵥ (x - D.bracket2 y *ᵥ x) = 0 := by
      rw [holoProj_mulVec_eq, smul_eq_zero_iff_right (by simp), sub_eq_zero] at h0
      rw [mulVec_sub, adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain hy), antiholoProj_mulVec_eq, ← h0, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, smul_neg, smul_smul, I_mul_I]
      simp
    have a1 : ad D.L ℂ u *ᵥ (x - D.bracket2 y *ᵥ x) = 0 := by
      rw [← holoProj_eq_self_of_eigen ((shift e _).trans (by rw [show ad D.L ℂ (permutationTags y) *ᵥ _ = 0 from a0, mulVec_zero, zero_add])), mulVec_sub,
        mulVec_sub, h1, hPmAdMulVecZero, sub_zero]
    simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, hPmZeroOfAdjointZero _ _ a0]
  · rw [← sub_add_cancel x (D.bracket2 y *ᵥ x), dotProduct_add, ← (iterated_derivation_specializes r w b _).2, z _ h, (consistentBlockSum.topPath hy).2, zero_add]
    exact hOrderOneOfVanish _ (fun b => ⟨(derivations_vanish_iff ch idealUnit hy).2 (mp x) _ (r.2 b).1, fun i => by
      simpa using one _ 0 (mp x) (fun z => by rw [zero_smul, add_zero, hPmAdMulVecZero]) i b⟩) w b l
  · obtain ⟨h0, h1⟩ := s0 x fun w b l => h w b (l.trans one_le_two)
    have h := (vanishing_order_iff_iterated r).1 h
    have h2 := (s0 _ (hOrderOneOfVanish (ad D.L ℂ u *ᵥ x) fun b => ⟨(derivations_vanish_iff ch idealUnit hy).2 (h1 u) _ (r.2 b).1, fun j => by
      simp only [monoElt, map_add, map_neg, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib,
        fun i => mul_comm (μ.ξ x (c.t i)), fun i => mul_comm (c.δ i (μ.ξ x (c.t b)))]
      simpa only [neg_zero, add_zero, List.foldr] using ((consistentBlockSum.sum_mul2 hy fun i => ⟨d i _ (t u b), h [j] i one_le_two⟩).add hy
          (consistentBlockSum.sum_mul2 hy fun i => ⟨d j _ (d i _ (t u b)), h [] i zero_le_two⟩)).add hy (((consistentBlockSum.sum_mul2 hy fun i =>
            ⟨t u i, h [j, i] b le_rfl⟩).add hy (consistentBlockSum.sum_mul2 hy fun i => ⟨d j _ (t u i), h [i] b one_le_two⟩)).neg2 hy)⟩)).2 u
    simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, h0, h1, h2, smul_zero,
      add_zero]
  · have := (one (permutationTags y) (-I) (hPmZeroOfAdjointZero _ _ (funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_antisymm (permutationTags y) (permutationTags y)) k))) (fun z => by
      rw [ad_mul_vec_antisymm, holoProj_mulVec_eq]
      simp only [Datum2.complexAdjoint, mulVec_add, mulVec_neg, mulVec_smul, hAtY]
      match_scalars <;> ring_nf <;> simp) i b).add hy (consistentBlockSum.smul hy (-I) (a := c.δ i (c.t b)) (z := if i = b then 1 else 0) (by
        rw [c.dt]; split_ifs; exacts [consistentBlockSum.one2 hy, consistentBlockSum.topPath hy]))
    rw [neg_add_cancel_right] at this
    exact (iterated_derivation_specializes r [i] b _).2.symm.trans (this.2.trans (by split_ifs <;> simp))

end PureShimura2.matrixSubring2.P
