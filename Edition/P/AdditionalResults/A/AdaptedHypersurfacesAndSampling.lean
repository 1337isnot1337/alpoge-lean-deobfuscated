/- Reading edition
Bounds affine heights of coordinate vectors, shows adapted hypersurfaces are closed under
degree increase, products, and pullback, then samples generic points giving nonvanishing
determinants and height estimates.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
set_option autoImplicit false

namespace ValuationHeights3.CompatibleReduction
end ValuationHeights3.CompatibleReduction
namespace DynamicalHeightDescent.CompatibleReduction
open ValuationHeights3 ValuationHeights3.CompatibleReduction
variable [HeightEliminationData]
open MvPolynomial BoundContext ArithmeticBackground Matrix DerivationHeights SupplementaryConsequences
open Fintype (card)
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree
theorem hNz2 {n : ℕ} (u : Fin n → Qbar) : algebraicTupleLogHeight (Fin.cons 1 u : Fin (n + 1) → Qbar) ≤ ∑ i, algebraicTupleLogHeight ![1, u i] := by
  induction n with
  | zero => exact ((congrArg algebraicTupleLogHeight (_root_.funext (Fin.cases rfl (·.elim0)) : (Fin.cons 1 u : Fin 1 → Qbar) = _)).trans (affineHeight_const 1)).le
  | succ n ih =>
    have := ProjPolynomial.affine_height_comp_le (fun p : Fin 2 × Fin (n + 1) => ![1, u 0] p.1 * (Fin.cons 1 (Fin.tail u) : Fin (n + 1) → Qbar) p.2)
      (Fin.cons (0, 0) (Fin.cons (1, 0) fun i : Fin n => (0, i.succ)) : Fin (n + 2) → _)
    rw [affineHeight_mul_outer (fun e => one_ne_zero (congrFun e 0)) fun e => one_ne_zero (congrFun e 0)] at this
    rw [Fin.sum_univ_succ]
    exact ((congrArg algebraicTupleLogHeight (_root_.funext (Fin.cases (one_mul _).symm (Fin.cases (mul_one _).symm fun _ =>
      (one_mul _).symm)))).trans_le this).trans (add_le_add_right (ih _) _)
theorem hWitness {n : ℕ} {u v : Fin n → Qbar} (p : ∀ i, u i ≠ 0) (q : ∀ i, v i ≠ 0) :
    algebraicTupleLogHeight (fun i => (u i)⁻¹ * v i) ≤ ∑ j, ∑ i, algebraicTupleLogHeight ![v j * u i, u j * v i] := by
  cases n with
  | zero => exact ((congrArg algebraicTupleLogHeight (Subsingleton.elim _ _)).trans (affineHeight_const 1)).le
  | succ n =>
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => normalized_log_height_nonneg3 _) (Finset.mem_univ 0))
    rw [← affineHeight_smul3 _ (div_ne_zero (p 0) (q 0))]
    refine ((ProjPolynomial.affine_height_comp_le (Fin.cons 1 _ : Fin (n + 2) → Qbar) Fin.succ).trans (hNz2 _)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← affineHeight_smul3 _ (mul_ne_zero (q 0) (p i))]
    have := p i
    have := q 0
    exact congrArg algebraicTupleLogHeight (_root_.funext (Fin.forall_fin_two.2 ⟨mul_one _, by simp; field_simp⟩))
variable {M κ δ k g g' e r : ℕ} {D : depth4 M κ δ} {H H' : FinSuccPolynomial M Qbar} {Y : Set (ProjCoords M)}
theorem le_pow_of_isHomogeneous_independent_mod_ideal {m : Fin r → FinSuccPolynomial M Qbar} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin r → Qbar, ∑ l, C (a l) * m l ∈ D.I → a = 0) :
    r ≤ (e + 1) ^ (M + 1) := by
  simpa using (Fintype.linearIndependent_iff.2 fun a z => congrFun (i a (by
    rw [MvPolynomial.ext (∑ l, C (a l) * m l) 0 fun α => ?_]
    · exact zero_mem _
    by_cases d : α.degree = e
    · simpa [coeff_sum] using congrFun z fun i => ⟨α i, Nat.lt_succ_of_le (d ▸ α.le_degree i)⟩
    · exact (IsHomogeneous.sum _ _ _ fun l _ => (h l).C_mul _).coeff_eq_zero d)) : LinearIndependent Qbar fun l
      (μ : Fin (M + 1) → Fin (e + 1)) => (m l).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i)).fintype_card_le_finrank
theorem is_adapted_mono (h : D.IsAdapted g H) (l : g ≤ g') : D.IsAdapted g' H := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem is_adapted_mul (h : D.IsAdapted g H) (h' : D.IsAdapted g' H') : D.IsAdapted (g + g') (H * H') :=
  let ⟨_, a, b⟩ := h.2; let ⟨_, c, d⟩ := h'.2
  ⟨fun m => (D.prime.mem_or_mem m).elim h.1 h'.1, _, add_le_add a c, b.mul d⟩
theorem is_adapted_prod {ι : Type} [Fintype ι] {H : ι → FinSuccPolynomial M Qbar} (h : ∀ i, D.IsAdapted g (H i)) : D.IsAdapted (card ι * g) (∏ i, H i) := by
  choose e a b using fun i => (h i).2
  have := D.prime
  exact ⟨fun m => let ⟨i, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; (h i).1 m, _, Finset.sum_le_card_nsmul _ _ _ fun i _ => a i,
    .prod _ _ _ fun i _ => b i⟩
theorem is_adapted_bind (h : D.IsAdapted g H) : D.IsAdapted (δ * g) (bind₁ D.F H) :=
  let ⟨_, a, b⟩ := h.2
  ⟨fun m => h.1 (Compatibility.hermitianDomain2 D.prime D.hom D.mapFilt (by have := D.two; omega) D.maps D.nd m), _, Nat.mul_le_mul_left _ a, b.aeval _ D.mapFilt⟩
theorem evalAt (x : ProjCoords M) : eval x (bind₁ D.F H) = eval (map_mem2 D.F x) H := aeval_bind₁ (R := Qbar) x D.F H
theorem exists_eval_det_ne_zero {p : Fin r → FinSuccPolynomial M Qbar} (h : ∀ l, (p l).IsHomogeneous e) (i : ∀ a : Fin r → Qbar, ∑ l, C (a l) * p l ∈ D.I → a = 0)
    (d : D.Lower2 k Y) (o : D.IsAdapted g H) (l : e + g ≤ k) :
    ∃ y : Fin r → ProjCoords M, (∀ i, y i ∈ Y ∧ eval (y i) H ≠ 0) ∧ (of fun i l => eval (y i) (p l)).det ≠ 0 := by
  obtain ⟨f, m, -, n⟩ := Submodule.exists_fun_fin_finrank_span_eq Qbar ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0})
  have t : Submodule.span Qbar ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0}) = ⊤ := by_contra fun t => by
    obtain ⟨φ, z, u⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 t)
    obtain ⟨x, a, b⟩ := d _ (is_adapted_mono (is_adapted_mul (g := e) ⟨fun q => z (LinearMap.pi_ext' fun l => LinearMap.ext_ring (congrFun
      (i (fun l => φ (Pi.single l 1)) q) l)), e, le_rfl, .sum _ _ _ fun l _ => (h l).C_mul _⟩ o) l)
    rw [map_mul, mul_ne_zero_iff] at b
    refine b.1 (Eq.trans ?_ ((congrArg φ (pi_eq_sum_univ' fun l => eval x (p l)).symm).trans (u (Submodule.subset_span ⟨x, ⟨a, b.2⟩, rfl⟩))))
    simp only [map_sum, map_mul, eval_C, map_smul, smul_eq_mul, mul_comm]
  have c := (congrArg (fun V : Submodule Qbar _ => Module.finrank Qbar V) t).trans ((finrank_top _ _).trans (Module.finrank_fin_fun _))
  choose y a b using fun i => m (Fin.cast c.symm i)
  exact ⟨y, a, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ((_root_.funext b).symm ▸
    n.comp _ (Fin.cast_injective c.symm) : LinearIndependent Qbar fun i l => eval (y i) (p l)))).ne_zero⟩
variable (A : IncidenceData D.I) {N : ℕ}
abbrev AdjointAuxIndex (N : ℕ) := (Σ a, Fin (A.r a)) ⊕ Option (Bool × Fin N)
def ψ (a : Fin 2) (z : ProjCoords M) (l : Fin (A.r a)) : Qbar := eval z (A.P a l)
variable {A}
def survives (b : AdjointAuxIndex A N → ProjCoords M) (a : Fin 2) : Matrix (Fin (A.r a)) (Fin (A.r a)) Qbar := of fun i => ψ A a (b (.inl ⟨a, i⟩))
def coordWeight (b : AdjointAuxIndex A N → ProjCoords M) (a : Fin 2) (t : Option (Bool × Fin N)) : Fin (A.r a) → Qbar := (survives b a)ᵀ.adjugate *ᵥ ψ A a (b (.inr t))
theorem coord_weight_eq_pow_mul (b : AdjointAuxIndex A N → ProjCoords M) (a i t) : (of fun l => ψ A a (b (if l = i then .inr t else .inl ⟨a, l⟩))).det = coordWeight b a t i := by
  rw [coordWeight, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
  exact congrArg det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [survives, updateRow_apply, e])
structure boxTensor (m : Fin N → FinSuccPolynomial M Qbar) (b : AdjointAuxIndex A N → ProjCoords M) : Prop where
  fr : ∀ a, (survives b a)ᵀ.adjugate.det ≠ 0
  coordWeight : ∀ a t i, coordWeight b a t i ≠ 0
  im : ∀ s, b (.inr (some (true, s))) = map_mem2 D.F (b (.inr (some (false, s)))) ∧ D.I ≤ defectIdeal Qbar (b (.inr (some (false, s))))
  down2 : (of fun s l => eval (b (.inr (some (false, s)))) (m l)).det ≠ 0
theorem matrixBlock {G G' j : ℕ} {m : Fin N → FinSuccPolynomial M Qbar} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin N → Qbar, ∑ l, C (a l) * m l ∈ D.I → a = 0)
    (ok : D.withinBounds k G) (le : A.e + A.r 0 + A.r 1 ≤ j) (o : D.IsAdapted g H) (l : e + (g + j * (j + 2) + δ * (g + j * (j + 2))) ≤ G)
    (l' : δ * G' ≤ G) :
    ∃ b : AdjointAuxIndex A N → ProjCoords M, boxTensor m b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : Qbar, c • b t ∈ D.P G' := by
  have hBound := D.lower_left_trace_eq_zero ((Nat.le_mul_of_pos_left G' (two_pos.trans_le D.two)).trans l')
  have iA : ∀ a (c : Fin (A.r a) → Qbar), ∑ l, C (c l) * A.P a l ∈ D.I → c = 0 := fun a c q => _root_.funext
    (Fintype.linearIndependent_iff.1 (A.ind a) c (Eq.trans (by
      simp only [C_mul', ← Ideal.Quotient.mkₐ_eq_mk Qbar, map_sum, map_smul]) (Ideal.Quotient.eq_zero_iff_mem.2 q)))
  have := A.ne
  have := Nat.le_mul_of_pos_left (j + 2) (show 0 < j by omega)
  choose y one_le_y y2 using fun a => exists_eval_det_ne_zero (A.hom a) (iA a) ok.dense o (by omega)
  have f : ∀ a, (of fun i => ψ A a (y a i))ᵀ.adjugate.det ≠ 0 := fun a => by
    rw [det_adjugate, det_transpose]; exact pow_ne_zero _ (y2 a)
  have hSupported := is_adapted_mono (is_adapted_mul o (is_adapted_prod (g := j + 2) (H := fun t : Σ a, Fin (A.r a) =>
    ∑ l, C ((of fun i => ψ A t.1 (y t.1 i))ᵀ.adjugate t.2 l) * A.P t.1 l) fun t => ⟨fun q => f t.1 (det_eq_zero_of_row_eq_zero t.2
      (congrFun (iA _ _ q))), _, by omega, .sum _ _ _ fun l _ => (A.hom t.1 l).C_mul _⟩)) (g' := g + j * (j + 2))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simp; omega)) _)
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := ok.dense _ (is_adapted_mono hSupported (by omega))
  obtain ⟨z, hZMem, hZSpec⟩ := exists_eval_det_ne_zero h i ok.dense (is_adapted_mul hSupported (is_adapted_bind hSupported)) l
  let w : Option (Bool × Fin N) → ProjCoords M := fun t => t.elim x fun t => cond t.1 (map_mem2 D.F (z t.2)) (z t.2)
  have hEvalNeZero : ∀ t, eval (w t) _ ≠ 0 ∧ ∃ c : Qbar, c • w t ∈ D.P G' := Option.forall.2 ⟨⟨scaled_C_zero_add_beta_le_C_zero_aux, 1, (one_smul Qbar x).symm ▸ hBound x1⟩, Prod.forall.2
    (Bool.forall_bool.2 ⟨fun s => ⟨left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (hZMem s).2), 1, (one_smul Qbar (z s)).symm ▸ hBound (hZMem s).1⟩,
      fun s => ⟨(evalAt _).symm.trans_ne (right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (hZMem s).2)), ok.next (D.lower_left_trace_eq_zero l' (hZMem s).1)⟩⟩)⟩
  simp only [map_mul, map_prod, map_sum, eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hEvalNeZero
  exact ⟨Sum.elim (fun t => y t.1 t.2) w, ⟨f, fun a t i => (hEvalNeZero t).1.2 ⟨a, i⟩ (Finset.mem_univ _), fun s => ⟨rfl, (hZMem s).1.2.1⟩, hZSpec⟩,
    Sum.forall.2 ⟨fun t => ⟨(one_le_y _ _).2, 1, (one_smul Qbar (y t.1 t.2)).symm ▸ hBound (one_le_y _ _).1⟩, fun t => ⟨(hEvalNeZero t).1.1, (hEvalNeZero t).2⟩⟩⟩
theorem chain_of_normal {j n G' : ℕ} {Θ : ℝ} (K : TensorHeightCertificate D j n G' Θ) {B : Type} [Fintype B] [Nonempty B] {Q : (B → ProjCoords M) → Prop}
    (h : ∀ H, D.IsAdapted (card B ^ n * G') H → ∃ b, Q b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : Qbar, c • b t ∈ D.P G') (l : ℕ) (u : l ≤ n) :
    ∃ b : Fin l → B → ProjCoords M, (∀ i, Q (b i)) ∧ ∀ s : Fin l → B, K.TaggedIndex l fun i => b i (s i) := by
  classical
  induction l with
  | zero => exact ⟨Fin.elim0, (·.elim0), fun s => (congrArg (K.TaggedIndex 0) (Subsingleton.elim _ _)).mp K.nil⟩
  | succ l ih =>
    obtain ⟨b, q, p⟩ := ih (Nat.le_of_succ_le u)
    choose H o v using fun s => K.snoc l u _ (p s)
    obtain ⟨b', q', p'⟩ := h _ (is_adapted_mono (is_adapted_prod o) (Nat.mul_le_mul_right _ (by
      simpa using Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_succ_le u))))
    refine ⟨Fin.snoc b b', Fin.lastCases (by simpa using q') (by simpa using q), fun s => ?_⟩
    obtain ⟨z, c, m⟩ := p' (s (.last l))
    have c0 : c ≠ 0 := fun t => m.1 (by rw [t, zero_smul])
    obtain ⟨e, -, d⟩ := (o (Fin.init s)).2
    rw [map_prod] at z
    convert K.smul _ _ (Fin.snoc 1 c⁻¹) (Fin.lastCases (by simpa using c0) (by simp)) (v _ _ m ((SmallAdjointValuesOnOrbit.aeval_smul_of_isHomogeneous25 d c _).trans_ne
      (mul_ne_zero (pow_ne_zero _ c0) (Finset.prod_ne_zero_iff.1 z _ (Finset.mem_univ _))))) using 2 with i
    induction i using Fin.lastCases <;> simp [c0, Fin.init]
theorem sum_height_cross_le (det : ImportedArithmeticInput) {j n G' : ℕ} {Θ : ℝ} (K : TensorHeightCertificate D j n G' Θ) (t0 : 0 ≤ Θ) {m : Fin N → FinSuccPolynomial M Qbar} {b : Fin n → AdjointAuxIndex K.A N → ProjCoords M}
    (q : ∀ l, boxTensor m (b l)) (p : ∀ s : Fin n → _, K.TaggedIndex n fun l => b l (s l)) (a t i i') :
    ∑ l, algebraicTupleLogHeight ![coordWeight (b l) a t i * coordWeight (b l) a none i', coordWeight (b l) a none i * coordWeight (b l) a t i'] ≤ 2 * j * (Θ + n * j) := by
  let ν : Fin 2 × Fin (K.A.r a) → AdjointAuxIndex K.A N := fun u => if u = (0, i) then .inr t else if u = (1, i') then .inr none else .inl ⟨a, u.2⟩
  have e : ∀ k, ν (0, k) = (if k = i then .inr t else .inl ⟨a, k⟩) ∧ ν (1, k) = (if k = i' then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (0, k)) = (if k = i then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (1, k)) = if k = i' then .inr t else .inl ⟨a, k⟩ := fun k =>
    ⟨by simp [ν], by simp [ν], by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i' <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have := det _ n (K.C a) (fun l u => ψ K.A a (b l (ν u))) (fun _ => Equiv.swap (0, i) (1, i')) Θ (K.det a) (fun l => by
    simp only [Fin.forall_fin_two, e, coord_weight_eq_pow_mul]
    exact ⟨⟨(q l).coordWeight _ _ _, (q l).coordWeight _ _ _⟩, (q l).coordWeight _ _ _, (q l).coordWeight _ _ _⟩) t0 fun u => K.ht _ (p fun l => ν (u l)) a
  simp only [Fin.prod_univ_two, e, coord_weight_eq_pow_mul] at this
  have r : (K.A.r a : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by have := K.le; omega) a)
  exact this.trans (by gcongr)
theorem realPeriodCoords (det : ImportedArithmeticInput) : IsKeyConsistent := fun M κ δ D k G ok j n G' Θ hParam n0 hG t0 K => by
  classical
  obtain ⟨N, m, m1, hBasis, hGenerates⟩ := SmallAdjointValuesOnOrbit.x_transcendence_basis_of_generators D.I (T 10 j)
  have := ok.le
  have le := K.le
  have hN : N ≤ T 13 j := (le_pow_of_isHomogeneous_independent_mod_ideal m1 hBasis).trans (boostedConfig 3 10 (((Le.pairSub le_rfl).add Le.discriminant_estimates_le_bound).pow ((Le.pairSub (le_tower3 10)).add Le.discriminant_estimates_le_bound)))
  obtain ⟨b, q, p⟩ := chain_of_normal K (B := AdjointAuxIndex K.A N) (fun H o => matrixBlock m1 hBasis ok le o (le_trans (by
    have c : Le 7 (T 13 (j + n + G')) (card (AdjointAuxIndex K.A N) ^ n * G' + j * (j + 2)) := ((((Le.pairSub (le_tower3 13 (a := j))).add ((Le.mul Le.discriminant_estimates_le_bound
      (Le.pairSub (le_T_of_le_T hN))).add Le.discriminant_estimates_le_bound)).of_le2 (b := j + (2 * N + 1)) (by simp; omega)).pow (.pairSub (le_tower3 13))).mul (.pairSub (le_tower3 13))
        |>.add ((Le.pairSub (le_tower3 13)).mul ((Le.pairSub (le_tower3 13)).add Le.discriminant_estimates_le_bound))
    exact boostedConfig 10 13 ((Le.pairSub (le_T_of_le_T le_rfl)).add ((c.mono (k := 8)).add ((Le.pairSub (le_tower3 13)).mul c)))) hG)
      (le_trans (boostedConfig 1 0 ((Le.pairSub (le_tower3 0)).mul (Le.pairSub (le_tower3 0)))) hG)) n le_rfl
  let S := fun l (u : Fin 2 × Bool × Fin N) => ∑ i, ∑ i', algebraicTupleLogHeight ![coordWeight (b l) u.1 (some u.2) i * coordWeight (b l) u.1 none i',
    coordWeight (b l) u.1 none i * coordWeight (b l) u.1 (some u.2) i']
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨l, -, s⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun l => ∑ u, S l u)
      (g := fun _ => (T 20 j : ℕ) * (Θ / n + 1)) (by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (j * (j * (2 * j * (Θ + n * j)))) fun u _ => ?_).trans ?_
    · have r : (K.A.r u.1 : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by omega) _)
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_comm.trans_le (Finset.sum_le_card_nsmul _ _ _ fun i' _ =>
        sum_height_cross_le det K t0 q p _ _ i i')).trans ?_
      simp only [Finset.card_fin, nsmul_eq_mul]
      gcongr
    · have a : Le 0 (T 13 j) j := .pairSub (le_tower3 13)
      have c : ((4 * N * (j * (j * (2 * j * (j + 1)))) : ℕ) : ℝ) ≤ (T 20 j : ℕ) := Nat.cast_le.2 (boostedConfig 5 13 ((Le.mul Le.discriminant_estimates_le_bound (.pairSub hN)).mul
        ((a.mono (k := 3)).mul ((a.mono (k := 2)).mul ((Le.mul Le.discriminant_estimates_le_bound a).mul (a.add Le.discriminant_estimates_le_bound))))))
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm (n : ℝ), mul_add (n : ℝ), mul_div_cancel₀ _ n1.ne']
      refine le_trans ?_ (mul_le_mul_of_nonneg_right c (by positivity))
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      have : 0 ≤ (N : ℝ) * j * j * j * (j * Θ + n) := by positivity
      nlinarith)
  refine ⟨K.A, fun a => diagonal (fun i => (coordWeight (b l) a none i)⁻¹) * (survives (b l) a)ᵀ.adjugate, Finset.univ.image fun s =>
    b l (.inr (some (false, s))), le, Finset.card_image_le.trans ((Finset.card_fin N).trans_le (le_T_of_le_T hN)), fun a => ?_, fun H o => ?_,
      Finset.forall_mem_image.2 fun t _ => ⟨((q l).im t).2, fun a z h => ?_⟩⟩
  · rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((q l).coordWeight _ _ _)) ((q l).fr a)
  · by_contra! c
    obtain ⟨x, x1, -⟩ := ok.dense H (is_adapted_mono o ((le_T_of_le_T le_rfl).trans hG))
    obtain ⟨i, scaled_C_zero_add_beta_le_C_zero_aux⟩ := Function.ne_iff.1 x1.1
    obtain ⟨e, e1, e2⟩ := o.2
    obtain ⟨a, w⟩ := hGenerates _ (Nat.sub_add_cancel e1 ▸ (isHomogeneous_X_pow i (T 10 j - e)).mul e2)
    obtain rfl := eq_zero_of_mulVec_eq_zero (q l).down2 (v := a) (_root_.funext fun t => by
      simpa [c _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)), defectIdeal, mulVec, dotProduct, mul_comm, aeval_eq_eval] using ((q l).im t).2 w)
    refine (D.prime.mem_or_mem (by simpa using w)).elim (fun h => scaled_C_zero_add_beta_le_C_zero_aux ?_) o.1
    simpa [defectIdeal] using x1.2.1 (D.prime.mem_of_pow_mem _ h)
  · obtain ⟨β, rfl⟩ : ∃ β, z = b l (.inr (some (β, t))) := h.elim (⟨false, ·⟩) fun h => ⟨true, h.trans ((q l).im t).1.symm⟩
    rw [← mulVec_mulVec]
    exact ((congrArg algebraicTupleLogHeight (_root_.funext (mulVec_diagonal _ _))).trans_le (hWitness ((q l).coordWeight a none) ((q l).coordWeight a (some (β, t))))).trans
      ((Finset.single_le_sum (f := S l) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg3 _)
        (Finset.mem_univ (a, β, t))).trans s)
end
end DynamicalHeightDescent.CompatibleReduction
