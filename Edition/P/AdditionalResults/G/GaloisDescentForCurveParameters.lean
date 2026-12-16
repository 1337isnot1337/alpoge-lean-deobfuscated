/- Reading edition
Studies lifts of field automorphisms fixing curve coordinates, descends values at
invariant places, and constructs homogeneous maps relating invariant minimal pole
functions.
-/

import P.AdditionalResults.P.PlaneCurvePointsAndBezoutBounds
import P.AdditionalResults.H.HeightReductionStatementsForMaps
set_option autoImplicit false

namespace SupplementaryConditions.C
open ArithmeticBackground MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]
abbrev PrimeFieldClosure (K : Type) [Field K] : Type := AlgebraicClosure K
def up {ι : Type} (x : ι → K) : ι → PrimeFieldClosure K := fun i => algebraMap K _ (x i)
def AuxiliaryBounds (P : CoordinateFamily (PrimeFieldClosure K) 2) (σ : PrimeFieldClosure K ≃ₐ[K] PrimeFieldClosure K) (τ : P.Φ →+* P.Φ) : Prop :=
  (∀ a, τ (algebraMap (PrimeFieldClosure K) P.Φ a) = algebraMap (PrimeFieldClosure K) P.Φ (σ a)) ∧ ∀ j, τ (P.y j) = P.y j
def sectionDefect (P : CoordinateFamily (PrimeFieldClosure K) 2) : Prop := ∀ σ, ∃ τ, AuxiliaryBounds P σ τ
def Invariant2 (P : CoordinateFamily (PrimeFieldClosure K) 2) (v : IndexSet (PrimeFieldClosure K) P.Φ) : Prop := ∀ σ τ, AuxiliaryBounds P σ τ → ∀ u, v.ord2 (τ u) = v.ord2 u
def FiniteCoords (P : CoordinateFamily (PrimeFieldClosure K) 2) (O : IndexSet (PrimeFieldClosure K) P.Φ) (x : P.Φ) : Prop := MinimalPoleFunction O x ∧ ∀ σ τ, AuxiliaryBounds P σ τ → τ x = x
def Val (P : CoordinateFamily (PrimeFieldClosure K) 2) (x : P.Φ) (v : IndexSet (PrimeFieldClosure K) P.Φ) (c : K) : Prop :=
  v.OrderGE (x - algebraMap (PrimeFieldClosure K) P.Φ (algebraMap K _ c)) 1
variable {P P' : CoordinateFamily (PrimeFieldClosure K) 2} {σ : PrimeFieldClosure K ≃ₐ[K] PrimeFieldClosure K} {τ : P.Φ →+* P.Φ} {v O : IndexSet (PrimeFieldClosure K) P.Φ} {x : P.Φ}

section
omit [CharZero K]
theorem mem_subfield_of_constants_and_coords (S : Subfield P.Φ) (h1 : ∀ a, algebraMap (PrimeFieldClosure K) P.Φ a ∈ S) (h2 : ∀ j, P.y j ∈ S) (u : P.Φ) : u ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField h1)).2 (Set.range_subset_iff.2 h2) (P.gen.ge trivial)
theorem AuxiliaryBounds.surjective4 (h : AuxiliaryBounds P σ τ) : Function.Surjective τ :=
  mem_subfield_of_constants_and_coords τ.fieldRange (fun a => ⟨_, (h.1 _).trans (congrArg _ (σ.apply_symm_apply a))⟩) fun j => ⟨_, h.2 j⟩
def AuxiliaryBounds.bracket2 (h : AuxiliaryBounds P σ τ) (v : IndexSet (PrimeFieldClosure K) P.Φ) : IndexSet (PrimeFieldClosure K) P.Φ :=
  ⟨v.val.comap τ, v.surj.comp h.surjective4, fun c hc => (congrArg v.val (h.1 c)).trans (v.const _ ((map_ne_zero σ).2 hc))⟩
theorem Invariant2.dominatesIterates_map_iff (h : Invariant2 P v) (t : AuxiliaryBounds P σ τ) (u : P.Φ) (n : ℤ) : v.OrderGE (τ u) n ↔ v.OrderGE u n := by
  rw [v.ordGe_iff, v.ordGe_iff, h σ τ t, map_eq_zero]
theorem AuxiliaryBounds.aeval (h : AuxiliaryBounds P σ τ) (F : MvPolynomial (Fin 3) K) :
    τ (aeval P.y (map (algebraMap K (PrimeFieldClosure K)) F)) = aeval P.y (map (algebraMap K (PrimeFieldClosure K)) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, h.1, σ.commutes]
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h.2]
theorem fixedByStabilizer_of_unique {p : Fin 3 → K} (h : v.orthogonalCore P.y (up p)) (u : ∀ w : IndexSet (PrimeFieldClosure K) P.Φ, w.orthogonalCore P.y (up p) → w = v) :
    Invariant2 P v := fun σ τ t a => by
  obtain ⟨h0, c, hc⟩ := h
  obtain ⟨c, rfl⟩ := t.surjective4 c
  refine congrArg (IndexSet.ord2 · a) (u (t.bracket2 v) ⟨h0, c, fun i => ?_⟩)
  change v.OrderGE (τ _) 1
  rw [map_sub, map_mul, t.1, t.2, up, σ.commutes]
  exact hc i
theorem residue_unique4 {c c' : PrimeFieldClosure K} (h : v.OrderGE (x - algebraMap _ P.Φ c) 1) (h' : v.OrderGE (x - algebraMap _ P.Φ c') 1) : c = c' := by
  have h1 := h'.sub2 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.ordGe_one_algebraMap_iff, sub_eq_zero] at h1
end

theorem exists_lifts_of_many_rational_points {ι : Type} (t : Finset ι) (p : ι → Fin 3 → K) (ht : P.e * P.e < t.card)
    (hx : ∀ i j, ∀ c : PrimeFieldClosure K, up (p i) = c • up (p j) → i = j)
    (h : ∀ j ∈ t, ∃ v : IndexSet (PrimeFieldClosure K) P.Φ, v.orthogonalCore P.y (up (p j))) : sectionDefect P := fun σ => by
  obtain ⟨τ, a, b⟩ := hom P ((algebraMap _ P.Φ).comp (σ : PrimeFieldClosure K →+* PrimeFieldClosure K)) P.y (by
    rw [← eval₂_map]
    refine aeval_eq_zero_of_many_zeros P (P.curveEq_isForm.2.map _) t _ ht hx fun j hj => ⟨?_, h j hj⟩
    obtain ⟨v, hWitness⟩ := h j hj
    have h1 := (hWitness.vanishes_iff_zero_or_le_order P.curveEq_isForm.2).1 ((IndexSet.vanishes_iff_zero_or_le_order P.curveEq_isForm.2).2 (by
      rw [(P.homogeneous_aeval_eq_zero_iff P.curveEq_isForm.2).2 dvd_rfl]; exact v.order_ge_zero_left _))
    have h2 := MvPolynomial.map_eval (σ : PrimeFieldClosure K →+* PrimeFieldClosure K) (up (p j)) P.H
    rw [h1, map_zero, show (σ : PrimeFieldClosure K →+* PrimeFieldClosure K) ∘ up (p j) = up (p j) from funext fun i => σ.commutes _] at h2
    exact h2.symm) fun c x => not_defined_over_base P c fun j => σ (x j)
  exact ⟨τ, a, fun j => by rw [b, P.one, inv_one, one_mul]⟩

theorem exists_regular_of_order_bound (hO : Invariant2 P O) (h : MinimalPoleFunction O x) {m : ℕ} (hm : -(m : ℤ) ≤ O.ord2 x) (S : Finset (IndexSet (PrimeFieldClosure K) P.Φ))
    (hS : O ∉ S) (hn : m * 1 < S.card) (hF : ∀ v ∈ S, Invariant2 P v) : ∃ x', FiniteCoords P O x' ∧ -(m : ℤ) ≤ O.ord2 x' := by
  obtain ⟨V, h1, h2⟩ := h.alg_closed_points_very_dense hm S hS hn
  obtain ⟨c₀, a₀, c₁, a₁, ne⟩ := Finset.one_lt_card.1 h1
  obtain ⟨v₀, b₀, e₀⟩ := h2 c₀ a₀
  obtain ⟨v₁, b₁, e₁⟩ := h2 c₁ a₁
  have d := sub_ne_zero.2 ne.symm
  obtain ⟨h3, h4⟩ := h.affine_transform (inv_ne_zero d) (-((c₁ - c₀)⁻¹ * c₀))
  have ev : ∀ {v : IndexSet (PrimeFieldClosure K) P.Φ} {x : P.Φ} {c : PrimeFieldClosure K} (α β : PrimeFieldClosure K), v.OrderGE (x - algebraMap _ P.Φ c) 1 →
      v.OrderGE (α • x + algebraMap _ P.Φ β - algebraMap _ P.Φ (α * c + β)) 1 := fun α β e => by
    convert e.smul α using 1
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  have f₀ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₀
  have f₁ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₁
  rw [add_neg_cancel] at f₀
  rw [← sub_eq_add_neg (_ * c₁), ← mul_sub, inv_mul_cancel₀ d] at f₁
  refine ⟨_, ⟨h3, fun σ τ t => ?_⟩, h4.symm ▸ hm⟩
  generalize (c₁ - c₀)⁻¹ • x + algebraMap _ P.Φ (-((c₁ - c₀)⁻¹ * c₀)) = y at h3 f₀ f₁
  obtain ⟨α, β, e⟩ := h3.ratio_scalar_descends (a := τ y) (fun v hWitness => h3.reg (t.bracket2 v) fun e => hWitness (IndexSet.eq_of_regular_imp_regular fun u hu => by
    obtain ⟨u, rfl⟩ := t.surjective4 u
    rw [hO.dominatesIterates_map_iff t, ← e]
    exact hu)) (hO σ τ t y).ge
  have g₀ := ((hF _ b₀).dominatesIterates_map_iff t _ _).2 f₀
  have g₁ := ((hF _ b₁).dominatesIterates_map_iff t _ _).2 f₁
  rw [map_sub, t.1, e] at g₀ g₁
  have k₀ := residue_unique4 g₀ (ev α β f₀)
  have k₁ := residue_unique4 g₁ (ev α β f₁)
  rw [map_zero, mul_zero, zero_add] at k₀
  rw [map_one, mul_one, ← k₀, add_zero] at k₁
  rw [e, ← k₀, ← k₁, one_smul, map_zero, add_zero]

theorem FiniteCoords.val (h : FiniteCoords P O x) (d : sectionDefect P) (hWitness : Invariant2 P v) {c : PrimeFieldClosure K} (e : v.OrderGE (x - algebraMap _ P.Φ c) 1) :
    ∃ a, algebraMap K _ a = c := (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 fun σ => by
  obtain ⟨τ, t⟩ := d σ
  have h1 := (hWitness.dominatesIterates_map_iff t _ _).2 e
  rw [map_sub, t.1, h.2 σ τ t] at h1
  exact residue_unique4 h1 e

variable {f : ArithmeticBackground.HomogeneousSelfMap (PrimeFieldClosure K) 2} (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (PrimeFieldClosure K)) F) (o : Over f P' P)
include hf
omit [CharZero K] in
theorem map_phi_comm {τ' : P'.Φ →+* P'.Φ} (t' : AuxiliaryBounds P' σ τ') (t : AuxiliaryBounds P σ τ) (u : P.Φ) : τ' (o.φ u) = o.φ (τ u) := by
  have h1 : ∀ i, τ' (f.map_mem2 P'.y i) = f.map_mem2 P'.y i := fun i => by
    obtain ⟨F, e⟩ := hf i
    rw [ArithmeticBackground.HomogeneousSelfMap.map_mem2, e]
    exact t'.aeval F
  have h2 := eq_inv_of_mul_eq_one_left ((o.eq P.b).symm.trans (by rw [P.one, map_one]))
  refine mem_subfield_of_constants_and_coords (RingHom.eqLocusField (τ'.comp o.φ) ((o.φ : P.Φ →+* P'.Φ).comp τ)) (fun a => ?_) (fun j => ?_) u
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.1, o.φ.commutes, o.φ.commutes, t'.1]
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.2, o.eq, h2, map_mul, map_inv₀, h1, h1]
theorem Invariant2.upper_companion (d : sectionDefect P') {w : IndexSet (PrimeFieldClosure K) P'.Φ} (h : Invariant2 P' w) : Invariant2 P (upper_companion o.φ w) := fun σ τ t u => by
  obtain ⟨τ', t'⟩ := d σ
  have h1 := h σ τ' t' (o.φ u)
  rw [map_phi_comm hf o t' t, order_map, order_map] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (ramIndex_pos _ _).ne') h1

theorem exists_local_lift_map (d' : sectionDefect P') (d : sectionDefect P) {O : IndexSet (PrimeFieldClosure K) P'.Φ} {x : P'.Φ} {z : P.Φ} (h : FiniteCoords P' O x)
    (h' : FiniteCoords P (upper_companion o.φ O) z) (le : (upper_companion o.φ O).ord2 z ≤ O.ord2 x) : ∃ (m : ℕ) (ψ : HomogeneousSelfMap K 1 m), 0 < m ∧ m ≤ growthRate o.φ ∧
      (m = 1 → growthRate o.φ = 1) ∧ aeval ![x, 1] (map (algebraMap K (PrimeFieldClosure K)) (ψ.F 0)) =
        aeval ![x, 1] (map (algebraMap K (PrimeFieldClosure K)) (ψ.F 1)) * o.φ z ∧ ∀ w (c c' : K), Val P' x w c → Val P z (upper_companion o.φ w) c' →
        ∃ a : K, a ≠ 0 ∧ a • ψ.act2 ![c, 1] = ![c', 1] := by
  obtain ⟨m, α, β, m0, m1, hRhoInv, rel, hRelAux, hWittPullback⟩ := (minimalPoleFunction_ord_le_and_relation o.φ h.1 h'.1).2 le
  have fx : ∀ σ : PrimeFieldClosure K ≃ₐ[K] PrimeFieldClosure K, ∀ i < m, σ (α i) - α i = 0 ∧ σ (β i) - β i = 0 := fun σ => by
    obtain ⟨τ', t'⟩ := d' σ
    obtain ⟨τ, t⟩ := d σ
    have h1 := congrArg τ' rel
    simp only [Algebra.smul_def, map_add, map_sum, map_mul, map_pow, map_zero, t'.1, h.2 σ τ' t', map_phi_comm hf o t' t,
      h'.2 σ τ t] at h1 rel
    refine hRelAux _ _ (Eq.trans ?_ (sub_eq_zero.2 (h1.trans rel.symm)))
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_sub, map_sub]; ring
  choose! a ha using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (α i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).1
  choose! b hb using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (β i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).2
  obtain ⟨G, hG⟩ : ∃ G : (ℕ → K) → ProjPolynomial K 1, ∀ a, G a = ∑ i ∈ Finset.range m, C (a i) * (X 0 ^ i * X 1 ^ (m - i)) :=
    ⟨_, fun _ => rfl⟩
  have g1 : ∀ a, (G a).IsHomogeneous m := fun a => by
    rw [hG]
    refine IsHomogeneous.sum _ _ _ fun i hi => IsHomogeneous.C_mul ?_ _
    simpa only [Nat.add_sub_cancel' (Finset.mem_range.1 hi).le] using
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 (m - i))
  have g2 : ∀ {a : ℕ → K} {α : ℕ → PrimeFieldClosure K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) → ∀ c : PrimeFieldClosure K,
      aeval ![c, 1] (G a) = ∑ i ∈ Finset.range m, α i * c ^ i := fun e c => by
    rw [hG, map_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
  have hNegHomog : (-(X 0 ^ m + G b)).IsHomogeneous m := ((isHomogeneous_X_pow 0 m).add (g1 b)).neg
  have hAevalEval : ∀ c : PrimeFieldClosure K, aeval ![c, 1] (-(X 0 ^ m + G b)) = -(c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i) := fun c => by
    rw [map_neg, map_add, g2 hb]; simp
  refine ⟨m, ⟨![-(X 0 ^ m + G b), G a], Fin.forall_fin_two.2 ⟨hNegHomog, g1 a⟩, fun y hy => ?_⟩, m0, m1, hRhoInv, ?_,
    fun w c c' e e' => ?_⟩
  · have hy0 : aeval y (-(X 0 ^ m + G b)) = 0 := hy 0
    have hGaY : aeval y (G a) = 0 := hy 1
    have y2 : y 1 = 0 := by_contra fun n => by
      have e : (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] := funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩)
      refine hWittPullback ((y 1)⁻¹ * y 0) (neg_eq_zero.1 ?_) ?_
      · rw [← hAevalEval, ← e, aeval_smul_of_is_homogeneous hNegHomog, hy0, mul_zero]
      · rw [← g2 ha, ← e, aeval_smul_of_is_homogeneous (g1 a), hGaY, mul_zero]
    rw [hG, map_neg, map_add, map_sum, Finset.sum_eq_zero fun i hi => by
      simp [y2, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]] at hy0
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [m0.ne'] using hy0, y2⟩)
  · have hMapSum : ∀ {a : ℕ → K} {α : ℕ → PrimeFieldClosure K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) →
        aeval ![x, 1] (map (algebraMap K (PrimeFieldClosure K)) (G a)) = ∑ i ∈ Finset.range m, algebraMap _ _ (α i) * x ^ i := fun e => by
      rw [hG, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
    change aeval _ (map _ (-(X 0 ^ m + G b))) = aeval _ (map _ (G a)) * _
    rw [map_neg, map_neg, map_add, map_add, hMapSum ha, hMapSum hb, neg_eq_iff_add_eq_zero, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    exact Eq.trans (congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring)) rel
  have hEvalMap : ∀ A : ProjPolynomial K 1, algebraMap K (PrimeFieldClosure K) (eval ![c, 1] A) = aeval ![algebraMap K (PrimeFieldClosure K) c, 1] A := fun A =>
    (algHom_aeval (Algebra.ofId K (PrimeFieldClosure K)) _ A).trans
      (congrArg (aeval · A) (funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)))
  have hPhiSpec := (ordGe_one_map_iff o.φ w _).2 e'
  rw [map_sub, o.φ.commutes] at hPhiSpec
  have hBound := IndexSet.aeval_close_of_coords_close (v := w) (y := ![x, o.φ z]) (x := ![algebraMap K _ c, algebraMap K _ c'])
    (Fin.forall_fin_two.2 ⟨e, hPhiSpec⟩) (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i)
  rw [show aeval ![x, o.φ z] (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i) = 0 by
    simpa [Algebra.smul_def] using rel, zero_sub, ← map_neg, w.ordGe_one_algebraMap_iff, neg_eq_zero] at hBound
  have hEvalRel : eval ![c, 1] (-(X 0 ^ m + G b)) = eval ![c, 1] (G a) * c' := (algebraMap K (PrimeFieldClosure K)).injective (by
    rw [map_mul, hEvalMap, hEvalMap, hAevalEval, g2 ha, neg_eq_iff_add_eq_zero, ← hBound, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib,
      map_add, map_sum]
    exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by simp; ring))
  have hGaNe : eval ![c, 1] (G a) ≠ 0 := fun n => hWittPullback (algebraMap K _ c)
    (neg_eq_zero.1 (by rw [← hAevalEval, ← hEvalMap, hEvalRel, n, zero_mul, map_zero])) (by rw [← g2 ha, ← hEvalMap, n, map_zero])
  exact ⟨_, inv_ne_zero hGaNe, funext (Fin.forall_fin_two.2
    ⟨(congrArg (_ * ·) hEvalRel).trans (inv_mul_cancel_left₀ hGaNe c'), inv_mul_cancel₀ hGaNe⟩)⟩

end
end SupplementaryConditions.C
