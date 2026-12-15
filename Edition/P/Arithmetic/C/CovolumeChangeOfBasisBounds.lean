/- Reading edition
Bounds vanishing-order loss in subspaces, computes log covolume under an invertible change
of an orthonormal basis via the determinant, builds dual functionals for orthonormal
matrices, and assembles the main volume statement.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField Module
open scoped NNReal Classical

namespace CovolumeBounds

open Finset

variable {L K X : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] [AddCommGroup X] [Module L X]
  [Module.Finite L X]

theorem exists_submodule_increasing_order (hC : FunctionFieldInputs) (P : Place5 L K) (l : X →ₗ[L] K) (m : ℤ) (U : Submodule L X)
    (h : ∀ u ∈ U, P.OrderAtLeast3 m (l u)) (k : ℕ) :
    ∃ U' ≤ U, finrank L U ≤ finrank L U' + k ∧ ∀ u ∈ U', P.OrderAtLeast3 (m + k) (l u) := by
  induction k with
  | zero => exact ⟨U, le_rfl, le_rfl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨U', h1, h2, h3⟩ := ih
    have z0 := P.uniformizer_ne_zero4 hC.valNeZero
    have hTailPow : ∀ n : ℤ, P.OrderAtLeast3 n (P.uniformizer5 ^ n) := fun n =>
      .inr (by rw [P.order_zpow2 hC.existence3 z0, P.order_uniformizer hC.valNeZero, mul_one])
    have reg : ∀ u : U', P.OrderAtLeast3 0 (l u * P.uniformizer5 ^ (-(m + k))) := fun u =>
      add_neg_cancel (m + k) ▸ P.bounded_mul67 hC.existence3 (h3 u u.2) (hTailPow _)
    let f : U' →ₗ[L] L := ⟨⟨fun u => P.val (l u * P.uniformizer5 ^ (-(m + k))), fun u v => by
      rw [← P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (reg u) (reg v), ← add_mul, ← map_add]
      rfl⟩, fun c u => by
      simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul]
      rw [Algebra.smul_def, mul_assoc, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul
        (P.ordGe_zero_algebraMap hC.valZero c) (reg u), P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]⟩
    refine ⟨(LinearMap.ker f).map U'.subtype, (Submodule.map_subtype_le _ _).trans h1, ?_, ?_⟩
    · have h4 := f.finrank_range_add_finrank_ker
      have h5 := (LinearMap.range f).finrank_le
      rw [finrank_self] at h5
      rw [Submodule.finrank_map_subtype_eq]
      omega
    · rintro _ ⟨u, hu, rfl⟩
      have h4 := P.sub_val_upperTail hC.valMul (reg u)
      rw [show P.val _ = 0 from hu, map_zero, sub_zero] at h4
      have h5 := P.bounded_mul67 hC.existence3 h4 (hTailPow (m + k))
      rw [mul_assoc, ← zpow_add₀ z0, neg_add_cancel, zpow_zero, mul_one] at h5
      exact P.bounded_mono232 (by push_cast; omega) h5

theorem exists_submodule_increasing_orders (hC : FunctionFieldInputs) {ι : Type} (P : ι → Place5 L K) (l : ι → X →ₗ[L] K) (m : ℤ) (k : ι → ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ u, (P i).OrderAtLeast3 m (l i u)) :
    ∃ U : Submodule L X, finrank L X ≤ finrank L U + ∑ i ∈ s, k i ∧ ∀ i ∈ s, ∀ u ∈ U, (P i).OrderAtLeast3 (m + k i) (l i u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨U, h1, h2⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨U', h3, h4, h5⟩ := exists_submodule_increasing_order hC (P i) (l i) m U (fun u _ => h i (mem_insert_self _ _) u) (k i)
    refine ⟨U', by rw [sum_insert hi]; omega, fun j hj u hu => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact h5 u hu
    · exact h2 j hj u (h3 hu)

theorem log_covolume_of_basis_change {Ω V : Type} [Field Ω] (b : Valuation Ω ℝ≥0)
    [AddCommGroup V] [Module Ω V] (h : LocalNormProperties Ω V V b) {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    {g : Matrix (Fin r) (Fin r) Ω} (hg : g.det ≠ 0) (on : IsOrthonormal2 b ν fun i => ∑ j, g i j • e j) :
    size2 (determinantNorm Ω ν e) = -size2 (b g.det) ∧
      Submodule.span Ω (Set.range fun i => ∑ j, g i j • e j) = .span Ω (Set.range e) := by
  have e1 : ∀ i, ∑ j, g⁻¹ i j • ∑ k, g j k • e k = e i := fun i => by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (Ne.isUnit hg), Matrix.one_apply]
  have := h.change2 ν r _ g⁻¹ on
  simp only [e1] at this
  refine ⟨by rw [this, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, neg_log_inv],
    le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩ <;> rintro _ ⟨i, rfl⟩
  · exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact e1 i ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem det_dual_functionals_of_orthonormal {N : Type} [Field N] (b : Valuation N ℝ≥0) {r : ℕ} (h : LocalNormProperties N (Fin r → N) (Fin r → N) b)
    (μ : (Fin r → N) → ℝ≥0) (g : Matrix (Fin r) (Fin r) N) (hg : IsOrthonormal2 b μ g) :
    g.det ≠ 0 ∧ ∃ (l : Fin r → (Fin r → N) →ₗ[N] N) (c : Fin r → N), (∀ i, c i ≠ 0) ∧
      size2 (b g.det) = ∑ i, size2 (b (c i)) ∧ (∀ a s, (∀ i, b (a i) ≤ s) → ∀ i, b (l i a) ≤ s) ∧
      ∀ a s, (∀ i, b (l i a / c i) ≤ s) → μ a ≤ s := by
  have row : ∀ g : Matrix (Fin r) (Fin r) N, (fun i => ∑ j, g i j • (Pi.single j 1 : Fin r → N)) = g := fun g => by
    ext i j
    simp [Finset.sum_apply, Pi.single_apply]
  have dt : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, IsOrthonormal2 b μ g → g.det ≠ 0 := fun h =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h.linear_independent2)).ne_zero
  have hOrthoImp : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, IsOrthonormal2 b μ g →
      size2 (determinantNorm N μ fun j => Pi.single j 1) = -size2 (b g.det) := fun k =>
    (log_covolume_of_basis_change b h (dt k) (by rwa [row])).1
  have sp : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, IsOrthonormal2 b μ g → HasOrthogonalBasis b μ ⊤ := fun k =>
    ⟨r, _, Submodule.eq_top_of_finrank_eq (by rw [HasOrthogonalBasis.finrank_eq_of_span_eq k rfl]; simp), k⟩
  have hOrthoOne : IsOrthonormal2 b (fun a => univ.sup fun i => b (a i)) (1 : Matrix (Fin r) (Fin r) N) := fun a => by
    simp [Finset.sum_apply, Matrix.one_apply]
  obtain ⟨r', f, c, f1, f2, hCommon, -⟩ := h.common _ μ ⊤ (sp hOrthoOne) (sp hg)
  obtain rfl : r = r' := by simpa using HasOrthogonalBasis.finrank_eq_of_span_eq f2 f1
  have c0 : ∀ i, c i ≠ 0 := fun i e => hCommon.linear_independent2.ne_zero i (by rw [e, zero_smul])
  let B := Basis.mk f2.linear_independent2 f1.ge
  have hB : ∀ a, ∑ i, B.coord i a • f i = a := fun a => by simpa [B] using B.sum_repr a
  refine ⟨dt hg, B.coord, c, c0, ?_, fun a s ha i => ?_, fun a s ha => ?_⟩
  · have h1 := (hOrthoImp hg).symm.trans (hOrthoImp (g := .of fun i j => c i * Matrix.of f i j) hCommon)
    have h2 := (hOrthoImp hOrthoOne).symm.trans (hOrthoImp (g := .of f) f2)
    rw [Matrix.det_mul_column, map_mul, map_prod, neg_log_mul (prod_ne_zero_iff.2 fun i _ => b.ne_zero_iff.2 (c0 i))
      (b.ne_zero_iff.2 (dt (g := .of f) f2)), dim_prod2 _ _ fun i _ => b.ne_zero_iff.2 (c0 i)] at h1
    rw [Matrix.det_one, map_one, neg_log_one] at h2
    linarith
  · have := f2 fun i => B.coord i a
    rw [hB] at this
    exact ((le_sup (f := fun i => b (B.coord i a)) (mem_univ i)).trans_eq this.symm).trans
      (Finset.sup_le fun i _ => ha i)
  · have := hCommon fun i => B.coord i a / c i
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _), hB] at this
    exact this.trans_le (Finset.sup_le fun i _ => ha i)

end CovolumeBounds

set_option maxHeartbeats 800000 in
open CovolumeBounds Finset in
theorem main_volume_assembly : SiegelLemmaStep := by
  intro hN hM hC _ hB hL L Ω _ _ _ t hb N
  have hSlot := hM L Ω t hb
  obtain ⟨cur, π, πs, hPiLift, hPiProp, hLocal27, -⟩ := hSlot.slot_optional_label_card_le N
  have fin := N.2
  have hFinrankPos : (0 : ℝ) < finrank L⟮t⟯ N.1 := Nat.cast_pos.2 finrank_pos
  refine ⟨(genus2 L N.1 + 1) / finrank L⟮t⟯ N.1, fun V _ _ ν r e hRE li ⟨rat, hRat⟩ ad => ?_⟩
  obtain ⟨-, mv, -, hMv⟩ := hB L Ω t hb V V V ν r e ad li
  let B : NormalizedPlace L t → ℤ → ℝ≥0 := fun b m => ⟨Real.exp (-(m * b.positiveOrderInf N)), (Real.exp_pos _).le⟩
  have hValB : ∀ b m, size2 (B b m) = m * b.positiveOrderInf N := fun b m => by
    change -Real.log (Real.exp _) = _
    rw [Real.log_exp, neg_neg]
  have ge : ∀ (b : NormalizedPlace L t) m (x : N.1), (π b).OrderAtLeast3 m x ↔ b.1 x ≤ B b m := fun b m x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp [Place5.OrderAtLeast3]
    have h1 : (0 : ℝ) < b.1 x := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (b.1.ne_zero_iff.2 (by simpa using h)))
    rw [(π b).upperTail_iff_of_ne_zero h, ← NNReal.coe_le_coe, show (B b m : ℝ) = Real.exp _ from rfl,
      ← Real.log_le_iff_le_exp h1, le_neg, ← size2, hPiProp, mul_le_mul_iff_left₀ (hSlot.exists_local_uniformizer_pow_factorization N b).1, Int.cast_le]
  have comb : ∀ (a : Fin r → Ω) (g : Matrix (Fin r) (Fin r) Ω),
      ∑ i, a i • ∑ j, g i j • e j = ∑ j, (∑ i, a i * g i j) • e j := fun a g => by
    simp only [smul_sum, smul_smul, sum_smul]
    exact sum_comm
  have loc : ∀ P : Place5 L N.1, ∃ (l : Fin r → (Fin r → N.1) →ₗ[N.1] N.1) (o : Fin r → ℤ),
      (∀ a m, (∀ i, P.OrderAtLeast3 m (a i)) → ∀ i, P.OrderAtLeast3 m (l i a)) ∧ ∀ b, π b = P →
        size2 (determinantNorm Ω (ν b) e) = -(∑ i, o i : ℤ) * b.positiveOrderInf N ∧
        ∀ a m, (∀ i, P.OrderAtLeast3 (m + o i) (l i a)) → ν b (∑ i, (a i : Ω) • e i) ≤ B b m := fun P => by
    obtain ⟨b, rfl⟩ := πs P
    obtain ⟨g, g1, g2⟩ := hRat b
    obtain ⟨g, rfl⟩ : ∃ g' : Matrix (Fin r) (Fin r) N.1, (algebraMap N.1 Ω).mapMatrix g' = g :=
      ⟨fun i j => ⟨_, g1 i j⟩, rfl⟩
    obtain ⟨d0, l, c, c0, s1, s2, hDecomp⟩ := det_dual_functionals_of_orthonormal (b.1.comap (algebraMap N.1 Ω)) (hN _ _ _ _)
      (fun a => ν b (∑ i, (a i : Ω) • e i)) g fun a => by
        refine Eq.trans (congrArg (ν b) ?_) (g2 fun i => a i)
        rw [comb]
        simp [Finset.sum_apply]
    refine ⟨l, fun i => (π b).order3 (c i), fun a m h i => (ge _ _ _).2 (s2 a _ (fun i => (ge _ _ _).1 (h i)) i),
      fun b' h => ?_⟩
    have hEqLift := (hPiLift b b').1 h.symm
    obtain ⟨γ, hγ⟩ := hSlot.conj N b b' hEqLift
    have hu : b'.positiveOrderInf N = b.positiveOrderInf N := by
      obtain ⟨z, hz⟩ := hC.valNeZero L N.1 (π b)
      simpa [h, hz] using (hPiProp b' z).symm.trans ((congrArg size2 (hEqLift z z.2).symm).trans (hPiProp b z))
    refine ⟨?_, fun a m ha => ?_⟩
    · rw [(log_covolume_of_basis_change b'.1 (hN _ _ _ _) (g := (algebraMap N.1 Ω).mapMatrix g) (by
        rw [← RingHom.map_det]; exact (_root_.map_ne_zero _).2 d0) fun a => by
          rw [comb, rat γ b b' hγ]
          simp only [map_sum, map_mul, hγ (a _), RingHom.mapMatrix_apply, Matrix.map_apply, AlgEquiv.commutes]
          exact (congrArg (ν b) (comb _ _).symm).trans (g2 fun i => γ (a i))).1, ← RingHom.map_det, hu,
        Int.cast_sum, neg_mul, sum_mul]
      exact congrArg _ (((congrArg size2 (hEqLift _ g.det.2).symm).trans s1).trans (sum_congr rfl fun i _ => hPiProp b _))
    · rw [rat γ b b' hγ, show B b' m = B b m from NNReal.eq (congrArg (fun x => Real.exp (-(m * x))) hu)]
      refine (le_of_eq (congrArg (ν b) (sum_congr rfl fun i _ => congrArg (· • e i) (γ.commutes (a i))))).trans
        (hDecomp a _ fun i => (ge b m (l i a / c i)).1 ?_)
      simpa [div_eq_mul_inv] using (π b).bounded_mul67 hC.existence3 (ha i) (.inr ((π b).valuation_order_inv hC.existence3 (c0 i)).ge)
  choose l o l1 routing_lower_bound using loc
  obtain ⟨s, hs⟩ := hSlot.finite N _ hMv
  obtain ⟨P₀⟩ := (hC.liftExt L N.1).nonempty
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset (Place5 L N.1), P₀ ∈ S ∧ ∀ b, π b ∉ S → IsOrthonormal2 b.1 (ν b) e :=
    ⟨insert P₀ (s.image π), mem_insert_self _ _, fun b h => (hs b).resolve_right fun ⟨b', h1, h2⟩ =>
      h (mem_insert_of_mem (mem_image.2 ⟨b', h1, ((hPiLift b b').2 h2).symm⟩))⟩
  have ind : ∀ {R : Type} [AddCommMonoid R] (f : Place5 L N.1 → R) P,
      (∑ Q ∈ S, Finsupp.single Q (f Q)) P = if P ∈ S then f P else 0 := fun f P => by
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  have tot : ∀ {R : Type} [AddCommMonoid R] (f : Place5 L N.1 → R),
      (∑ Q ∈ S, Finsupp.single Q (f Q)).sum (fun _ x => x) = ∑ Q ∈ S, f Q := fun f => by
    rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp
  have dA : avgLogCovolume ν (.span Ω (Set.range e)) = -(∑ P ∈ S, ∑ i, o P i : ℤ) / finrank L⟮t⟯ N.1 := by
    rw [mv, Int.cast_sum, ← sum_neg_distrib, ← tot, ← (hLocal27 _).2]
    refine congrArg mean2 (funext fun b => ?_)
    rw [ind]
    split_ifs with h
    · exact (routing_lower_bound _ b rfl).1
    · simpa [Matrix.one_apply, neg_log_one] using congrArg size2 ((hN Ω V V b.1).change2 _ _ _ 1 (S1 b h))
  generalize hD : ∑ P ∈ S, ∑ i, o P i = D at dA
  have r1 : (0 : ℤ) < r := by exact_mod_cast hRE
  have n1 := Int.mul_ediv_self_le (x := -D - r * genus2 L N.1) r1.ne'
  have hLtDiv := Int.lt_mul_ediv_self_add (x := -D - r * genus2 L N.1) r1
  generalize (-D - r * genus2 L N.1) / r = n at n1 hLtDiv
  obtain ⟨c, c1, c2⟩ : ∃ c : ℤ, 2 * genus2 L N.1 ≤ c ∧
      ∀ p ∈ S ×ˢ univ, 0 ≤ c + (Finsupp.single P₀ n p.1 + o p.1 p.2) := by
    obtain ⟨c, hc⟩ := ((S ×ˢ univ).image fun p => -(Finsupp.single P₀ n p.1 + o p.1 p.2)).exists_le
    exact ⟨max _ c, le_max_left _ _, fun p hp => by have := hc _ (mem_image_of_mem _ hp); omega⟩
  let E : Divisor2 L N.1 := ∑ Q ∈ S, .single Q c
  have hTotEq : E.indexWeight = S.card * c := (tot _).trans (by simp)
  have hCardPos : (1 : ℤ) ≤ S.card := by exact_mod_cast card_pos.2 ⟨_, S0⟩
  have rk := hC.weightData L N.1 E (by nlinarith)
  have := hC.finiteDim L N.1 E
  have : Module.Free L (riemannRochSpace2 L E) := .of_divisionRing L _
  have mem : ∀ (u : Fin r → riemannRochSpace2 L E) i (P : Place5 L N.1), P.OrderAtLeast3 (-if P ∈ S then c else 0) (u i).1 := fun u i P =>
    ind (fun _ => c) P ▸ (hC.spaceMono _ _ _ _).1 (u i).2 P
  obtain ⟨U, u1, hU⟩ := exists_submodule_increasing_orders hC (X := Fin r → riemannRochSpace2 L E) (fun p : Place5 L N.1 × Fin r => p.1)
    (fun p => (l p.1 p.2).restrictScalars L ∘ₗ (riemannRochSpace2 L E).subtype.compLeft (Fin r)) (-c)
    (fun p => (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat) (S ×ˢ univ) fun p hp u =>
      l1 _ _ _ (fun i => by simpa [(mem_product.1 hp).1] using mem u i p.1) _
  have hSumCast : ((∑ p ∈ S ×ˢ univ, (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat : ℕ) : ℤ) =
      r * (S.card * c) + r * n + D := by
    rw [Nat.cast_sum, sum_congr rfl fun p hp => Int.toNat_of_nonneg (c2 p hp), sum_product, ← hD]
    simp [sum_add_distrib, Finsupp.single_apply, S0]
    ring
  obtain ⟨u, hu, u0⟩ := U.exists_mem_ne_zero_of_ne_bot (by
    rintro rfl
    rw [finrank_bot, zero_add, finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← Nat.cast_le (α := ℤ), hSumCast, Nat.cast_mul, rk, hTotEq] at u1
    linarith)
  have m : ∑ i, ((u i).1 : Ω) • e i ∈ Submodule.span Ω (Set.range e) :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have z : ∑ i, ((u i).1 : Ω) • e i ≠ 0 := fun h => u0 (funext fun i => by
    simpa using Fintype.linearIndependent_iff.1 li _ h i)
  obtain ⟨s1, m1⟩ := hLocal27 (.single P₀ n)
  refine ⟨_, m, z, le_trans ?_ (hSlot.linear2.mono hSlot.both s1 (hL L Ω t hb V V V ν _ _ ad m z).1 fun b => ?_)⟩
  · have r2 : (0 : ℝ) < r := by exact_mod_cast hRE
    have hNegLt : (-D - r * genus2 L N.1 : ℝ) < r * n + r := by exact_mod_cast hLtDiv
    rw [m1, dA, Finsupp.sum_single_index rfl, div_right_comm, ← sub_div]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.2 ((div_le_iff₀ r2).2 ?_)) hFinrankPos.le
    linarith
  · have pos : 0 < ν b (∑ i, ((u i).1 : Ω) • e i) := pos_iff_ne_zero.2 fun h => z (by
      obtain ⟨r', f, f1, f2⟩ := ad.1 b
      obtain ⟨a, ha⟩ := IsOrthonormal2.mem_span_of _ (f1.ge m)
      have := ((f2 a).symm.trans (congrArg (ν b) ha.symm)).trans h
      rw [ha]
      exact sum_eq_zero fun i _ => by
        rw [b.1.zero_iff.1 (le_zero_iff.1 ((le_sup (f := fun i => b.1 (a i)) (mem_univ i)).trans_eq this)), zero_smul])
    refine le_trans (le_of_eq ?_) (neg_log_le_of_le pos (y := B b (Finsupp.single P₀ n (π b))) ?_)
    · simp [hValB, Finsupp.single_apply]
    by_cases h : π b ∈ S
    · refine (routing_lower_bound _ b rfl).2 (fun i => (u i).1) _ fun i => ?_
      have h1 := mem_product.2 (show (π b, i).1 ∈ S ∧ (π b, i).2 ∈ univ from ⟨h, mem_univ i⟩)
      have := hU _ h1 u hu
      rwa [Int.toNat_of_nonneg (c2 _ h1), neg_add_cancel_left] at this
    · rw [S1 b h, Finsupp.single_eq_of_ne (show π b ≠ P₀ from fun e => h (e ▸ S0))]
      exact Finset.sup_le fun i _ => (ge _ _ _).1 (by simpa [h] using mem u i (π b))

end ArithmeticCore.ValuedFunctionFields
