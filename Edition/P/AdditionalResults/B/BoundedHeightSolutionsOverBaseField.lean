/- Reading edition
Repeats the height budget calculus over an abstract base field, showing stability under
products, sums and form evaluation, and producing small normalized solutions and power
cofactors modulo an ideal.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.L.LinearProjectionChartToolsBaseField
import P.AdditionalResults.B.BoundedIntegerPolynomialArithmetic
set_option autoImplicit false

namespace ValuationHeights3.M.Approx4
end ValuationHeights3.M.Approx4
namespace DynamicalHeightDescent.M.Approx4
open ValuationHeights3 ValuationHeights3.M.Approx4
variable [HeightEliminationData]
attribute [local irreducible] SupplementaryConsequences.slotDegree
open MvPolynomial BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta SupplementaryConsequences.C.Construction16
open SupplementaryConsequences.C (polynomialFromCoefficients)
open Fintype (card)
noncomputable section
def Condition (k j : ℕ) (U : ℝ) (a : BaseField) : Prop := SupplementaryConditions.logHouse ![1, a] ≤ ((T 37 k : ℕ) : ℝ) ^ j * U
def flipFirstBlock (N d : ℕ) : (ExponentVector N d → Qbar) →ₗ[Qbar] FinSuccPolynomial N Qbar :=
  ⟨⟨polynomialFromCoefficients, fun a b => by simp [polynomialFromCoefficients, add_smul, Finset.sum_add_distrib]⟩, fun c a => by simp [polynomialFromCoefficients, mul_smul, Finset.smul_sum]⟩
variable {k j N d M κ δ G : ℕ} {U : ℝ} {a b : BaseField} {ι : Type} [Fintype ι]
theorem scaleChain {i n : ℕ} (h : n ≤ 65536) : n ≤ T i k := h.trans (large_T i k)
theorem one_le_cast_tower_bound : (1 : ℝ) ≤ (T 37 k : ℕ) := Nat.one_le_cast.2 (scaleChain (by norm_num))
theorem budget (h : N ≤ T 20 k) (h' : d ≤ T 20 k) : card (ExponentVector N d) ≤ T 23 k :=
  (show _ = (d + 1) ^ (N + 1) by simp).trans_le (boostedConfig 3 20 (Le.pow (Le.add (.pairSub h') .discriminant_estimates_le_bound) (Le.add (.pairSub h) .discriminant_estimates_le_bound)))
theorem toFamily2 (h : M ≤ k) {i : ℕ} (h' : card ι ≤ T (i + 1) k) : card (Fin (M + 1) × ι) ≤ T (i + 2) k :=
  (show _ = (M + 1) * card ι by simp).trans_le (boostedConfig 1 (i + 1) (Le.mul (.pairSub (boostedConfig 1 0 (Le.add (.pairSub (le_tower3 0)) .discriminant_estimates_le_bound))) (.pairSub h')))
theorem eval_homogeneous_form_cast (fr : AnalyticFrameCoordinates) (w : Fin (N + 1) → BaseField) (u : ExponentVector N d → BaseField) :
    eval (fun i => (w i : Qbar)) (polynomialFromCoefficients fun μ => (u μ : Qbar)) = (eval w (polynomialFromCoefficients u) : BaseField) :=
  (congrArg (eval _) (((fr BaseField N d).1 u).2 Qbar (algebraMap BaseField Qbar)).symm).trans (map_eval (algebraMap BaseField Qbar) w _).symm
variable (u1 : 1 ≤ U)
include u1
theorem one2 : 1 ≤ ((T 37 k : ℕ) : ℝ) ^ j * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_cast_tower_bound) u1
theorem up {j' : ℕ} (h : Condition k j U a) (l : j ≤ j') : Condition k j' U a :=
  h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_cast_tower_bound l) (zero_le_one.trans u1))
theorem intStep {c : ℕ} (l : c ≤ T 37 k) (h : SupplementaryConditions.logHouse ![1, a] ≤ c * (((T 37 k : ℕ) : ℝ) ^ j * U)) : Condition k (j + 1) U a := h.trans (by
  rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans (one2 u1)))
theorem lo (h : SupplementaryConditions.logHouse ![1, a] ≤ U) : Condition k j U a := h.trans (le_mul_of_one_le_left (zero_le_one.trans u1) (one_le_pow₀ one_le_cast_tower_bound))
variable (ev : LogHouseArithmeticBounds)
include ev
theorem block_ite_one_zero (p : Prop) [Decidable p] : Condition k j U (if p then 1 else 0) := lo u1 (by
  have a := ev.2.2 1
  have b := ev.2.2 0
  rw [Nat.cast_one, Nat.cast_one] at a
  rw [Nat.cast_zero, Nat.cast_zero] at b
  split_ifs
  exacts [a.trans u1, b.trans (zero_le_one.trans u1)])
theorem block_aeval_of_bounded {g : ℕ} {R : MvPolynomial ι ℤ} {c : ι → BaseField} (l : card ι ≤ T 26 k) (b : Bounded2 g R) (l' : g ≤ T 26 k)
    (h : ∀ i, Condition k j U (c i)) : Condition k (j + 1) U (aeval c R) := intStep u1 (le_T_of_le_T (T_comp_le le_rfl)) (ev.1 ι _ R c _ l (bounded_mono184 l' b) (one2 u1) h)
theorem block_mul_sub_mul {c d : BaseField} (p : Condition k j U a) (q : Condition k j U b) (r : Condition k j U c) (s : Condition k j U d) : Condition k (j + 1) U (a * b - c * d) := by
  simpa using block_aeval_of_bounded u1 ev (c := ![a, b, c, d]) (scaleChain (by simp)) (bounded_sub7 (bounded_mul50 (bounded_X8 0) (bounded_X8 1)) (bounded_mul50 (bounded_X8 2) (bounded_X8 3))) (scaleChain (by norm_num))
    fun i => by fin_cases i; exacts [p, q, r, s]
theorem block_sum_mul {a b : ι → BaseField} (l : card ι ≤ T 24 k) (p : ∀ i, Condition k j U (a i)) (q : ∀ i, Condition k j U (b i)) : Condition k (j + 1) U (∑ i, a i * b i) := by
  simpa using block_aeval_of_bounded u1 ev (c := Sum.elim a b) (Fintype.card_sum.trans_le (boostedConfig 1 24 (Le.add (.pairSub l) (.pairSub l))))
    (bounded_sum_and_prod2 (g := 1 + 1) (f := fun i => X (Sum.inl i) * X (Sum.inr i)) fun i => bounded_mul50 (bounded_X8 _) (bounded_X8 _)).1
    (boostedConfig 1 24 (Le.add .discriminant_estimates_le_bound (.pairSub l))) (Sum.rec p q)
theorem degree_le_of_bounded_shear {w : ι → BaseField} {μ : ι → ℕ} (l : card ι ≤ T 24 k) (l' : d ≤ T 24 k) (m : ∀ i, μ i ≤ d) (p : ∀ i, Condition k j U (w i)) :
    Condition k (j + 1) U (∏ i, w i ^ μ i) := by
  simpa using block_aeval_of_bounded u1 ev (le_T_of_le_T l) (bounded_sum_and_prod2 fun i => bounded_mono184 ((mul_one _).trans_le (m i)) (bounded_pow3 (bounded_X8 i) (μ i))).2
    (boostedConfig 1 24 (Le.mul (.pairSub l) (.pairSub l'))) p
theorem block_eval_homogeneous_form {w : Fin (N + 1) → BaseField} {u : ExponentVector N d → BaseField} (h : N ≤ T 20 k) (h' : d ≤ T 20 k) (p : ∀ i, Condition k j U (u i)) (q : ∀ i, Condition k j U (w i)) :
    Condition k (j + 2) U (eval w (polynomialFromCoefficients u)) := by
  simp only [polynomialFromCoefficients, map_sum, smul_eval]
  refine block_sum_mul u1 ev (le_T_of_le_T (budget h h')) (fun i => up u1 (p i) j.le_succ) fun μ => ?_
  unfold SupplementaryConditions.combinedGeneratorSystem
  split_ifs
  · simpa using degree_le_of_bounded_shear u1 ev ((Fintype.card_fin _).trans_le (boostedConfig 1 20 (Le.add (.pairSub h) .discriminant_estimates_le_bound))) (le_T_of_le_T h') (fun i => Nat.le_of_lt_succ (μ i).2) q
  · simpa using block_ite_one_zero u1 ev False
variable (li : GaloisAnnihilatorHeightBound) {D : depth4 M κ δ} {Y : Set (ProjCoords M)} (down2 : D.Lower2 G Y) (hIdealLe9 : ∀ x ∈ Y, D.I ≤ defectIdeal Qbar x)
include li down2 hIdealLe9
section
variable {γ : Type} (l : card ι ≤ T 26 k) (Φ : γ → (ι → Qbar) →ₗ[Qbar] FinSuccPolynomial M Qbar) (hWeightBound14 : d ≤ G) (hh : ∀ r u, (Φ r u).IsHomogeneous d)
  (hWitness : ∀ x ∈ Y, ∃ c ≠ 0, ∀ r (u : ι → BaseField), (∀ i, Condition k 0 U (u i)) → ∃ v : BaseField, Condition k j U v ∧ c * eval x (Φ r fun i => u i) = v)
  {u : ι → Qbar} (h : ∀ r, Φ r u ∈ D.I)
include l hWeightBound14 hh hWitness h
theorem rankStructure {V : Type} [AddCommGroup V] [Module Qbar V] (φ : (ι → Qbar) →ₗ[Qbar] V) (z : φ u ≠ 0) : ∃ u' : ι → BaseField,
    (∀ i, Condition k (j + 1) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ φ (fun i => u' i) ≠ 0 ∧ ∀ i, u i = 0 → u' i = 0 := by
  classical
  choose c c0 hWitness using hWitness
  choose v v1 v2 using fun (a : Y × γ) i => hWitness a.1 a.1.2 a.2 (fun i' => if i = i' then 1 else 0) fun _ => block_ite_one_zero u1 ev _
  have e : ∀ (a : Y × γ) u, c a.1 a.1.2 * eval a.1 (Φ a.2 u) = ∑ i, u i * v a i := fun a u => by
    rw [LinearMap.pi_apply_eq_sum_univ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eval, mul_left_comm, ← v2]
    simp only [apply_ite (Subtype.val : BaseField → Qbar), OneMemClass.coe_one, ZeroMemClass.coe_zero]
  obtain ⟨u', p1, p2, dyadic_theta_dependence_of_components, hLinRel⟩ := li _ ι V v φ u _ (one2 u1) v1 (fun a => by rw [← e, Compatibility.On2.ev (hIdealLe9 _ a.1.2) (h _), mul_zero]) z
  refine ⟨u', fun i => intStep u1 (T_comp_le l) (p1 i), fun r => by_contra fun n => ?_, dyadic_theta_dependence_of_components, hLinRel⟩
  obtain ⟨x, m, q⟩ := down2 _ ⟨n, _, hWeightBound14, hh _ _⟩
  exact mul_ne_zero (c0 x m) q ((e (⟨x, m⟩, r) _).trans ((map_sum (algebraMap BaseField Qbar) (fun i => u' i * v (⟨x, m⟩, r) i) _).symm.trans
    (congrArg (algebraMap BaseField Qbar) (p2 (⟨x, m⟩, r)))))
theorem exists_normalized_bounded_relation {μ : ι} (z : u μ ≠ 0) : ∃ u' : ι → BaseField,
    (∀ i, Condition k (j + 2) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ u' μ = 1 ∧ ∀ i, u i = 0 → u' i = 0 := by
  obtain ⟨u', p1, p2, dyadic_theta_dependence_of_components, hLinRel⟩ := rankStructure u1 ev li down2 hIdealLe9 l Φ hWeightBound14 hh hWitness h (LinearMap.proj μ) z
  refine ⟨fun i => u' i / u' μ, fun i => intStep u1 (c := 2) (scaleChain (by norm_num)) ((ev.2.1 _ _).trans ((add_le_add (p1 i) (p1 μ)).trans_eq
    (two_mul _).symm)), fun r => ?_, div_self fun z => dyadic_theta_dependence_of_components (congrArg Subtype.val z), fun i o => by simp [hLinRel i o]⟩
  rw [show (fun i => ((u' i / u' μ : BaseField) : Qbar)) = (u' μ : Qbar)⁻¹ • fun i => (u' i : Qbar) from _root_.funext fun i =>
    (map_div₀ (algebraMap BaseField Qbar) _ _).trans (div_eq_inv_mul _ _), map_smul]
  exact Submodule.smul_of_tower_mem _ _ (p2 r)
end
theorem boundedCoannihilator (fr : AnalyticFrameCoordinates) (l : M ≤ k) (l1 : N ≤ T 20 k) (routing_lower_bound : d ≤ T 20 k) (π : FinSuccPolynomial N Qbar →ₐ[Qbar] FinSuccPolynomial M Qbar)
    (hπ : ∀ P, P.IsHomogeneous d → (π P).IsHomogeneous d) {Z : Fin (M + 1) → FinSuccPolynomial M Qbar} {z : ℕ} (hDataZ : ∀ i, (Z i).IsHomogeneous z)
    (hWeightBound14 : d + z ≤ G) (hWitness : ∀ x ∈ Y, ∃ (w : Fin (N + 1) → BaseField) (q : Fin (M + 1) → BaseField) (c : Qbar), c ≠ 0 ∧ (∀ i, Condition k 2 U (w i)) ∧
      Lower U q ∧ (∀ P, eval x (π P) = eval (fun i => (w i : Qbar)) P) ∧ ∀ i, c * eval x (Z i) = q i) {γ : Type} (r s : γ → Fin (M + 1))
    {a : Fin (M + 1) → ExponentVector N d → Qbar} (h : ∀ g, π (polynomialFromCoefficients (a (r g))) * Z (s g) - π (polynomialFromCoefficients (a (s g))) * Z (r g) ∈ D.I) {i}
    (o : π (polynomialFromCoefficients (a i)) ∉ D.I) : ∃ a' : Fin (M + 1) × ExponentVector N d → BaseField, (∀ i, Condition k 6 U (a' i)) ∧ (∀ g, π (polynomialFromCoefficients fun μ => a' (r g, μ)) * Z (s g) -
      π (polynomialFromCoefficients fun μ => a' (s g, μ)) * Z (r g) ∈ D.I) ∧ π (polynomialFromCoefficients fun μ => a' (i, μ)) ∉ D.I := by
  let L i : (Fin (M + 1) × ExponentVector N d → Qbar) →ₗ[Qbar] FinSuccPolynomial M Qbar := π.toLinearMap ∘ₗ flipFirstBlock N d ∘ₗ LinearMap.funLeft Qbar Qbar (Prod.mk i)
  have hL : ∀ i u, (L i u).IsHomogeneous d := fun i u => hπ _ ((fr Qbar N d).1 _).1
  refine (rankStructure u1 ev li down2 hIdealLe9 (j := 5) (le_T_of_le_T (toFamily2 l (budget l1 routing_lower_bound))) (fun g => LinearMap.mulRight Qbar (Z (s g)) ∘ₗ L (r g) -
    LinearMap.mulRight Qbar (Z (r g)) ∘ₗ L (s g)) hWeightBound14 (fun g u => ((hL _ u).mul (hDataZ _)).sub ((hL _ u).mul (hDataZ _))) (fun x m => ?_)
    (u := fun p => a p.1 p.2) h ((Ideal.Quotient.mkₐ Qbar D.I).toLinearMap ∘ₗ L i) (mt Ideal.Quotient.eq_zero_iff_mem.1 o)).imp
      fun _ p => ⟨p.1, p.2.1, mt Ideal.Quotient.eq_zero_iff_mem.2 p.2.2.1⟩
  obtain ⟨w, q, c, c0, h1, h2, h3, h4⟩ := hWitness x m
  have t := fun (u : Fin (M + 1) × ExponentVector N d → BaseField) (p : ∀ i, Condition k 0 U (u i)) i => block_eval_homogeneous_form u1 ev l1 routing_lower_bound (fun μ => up u1 (p (i, μ)) zero_le_two) h1
  refine ⟨c, c0, fun g u p => ⟨_, block_mul_sub_mul u1 ev (t u p (r g)) (lo u1 (h2 (s g))) (t u p (s g)) (lo u1 (h2 (r g))), ?_⟩⟩
  show c * eval x (π (polynomialFromCoefficients fun μ => (u (r g, μ) : Qbar)) * _ - π (polynomialFromCoefficients fun μ => (u (s g, μ) : Qbar)) * _) = _
  rw [map_sub, map_mul, map_mul, h3, h3, eval_homogeneous_form_cast fr, eval_homogeneous_form_cast fr, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul, ← h4, ← h4]
  ring
theorem exists_bounded_pow_expression_mod_ideal (fr : AnalyticFrameCoordinates) (l : M ≤ k) (l1 : δ ≤ T 20 k) (routing_lower_bound : d ≤ T 20 k) (hWeightBound14 : d + δ ≤ G)
    (hWitness : ∀ x ∈ Y, ∃ p : Fin (M + 1) → BaseField, Lower U p ∧ x = fun i => (p i : Qbar)) {f : Fin (M + 1) × ExponentVector M δ → BaseField} (c1 : ∀ i, Condition k 6 U (f i))
    {c : Qbar} (c0 : c ≠ 0) (hc : ∀ i, (polynomialFromCoefficients fun μ => (f (i, μ) : Qbar)) - C c * D.F i ∈ D.I) {i} {g : Fin (M + 1) → FinSuccPolynomial M Qbar}
    (h : X i ^ (d + δ) - ∑ l, g l * D.F l ∈ D.I ∧ ∀ l, (g l).IsHomogeneous d) : ∃ g' : Fin (M + 1) × ExponentVector M d → BaseField, (∀ q, Condition k 12 U (g' q)) ∧
      X i ^ (d + δ) - ∑ l, (polynomialFromCoefficients fun μ => (g' (l, μ) : Qbar)) * polynomialFromCoefficients (fun μ => (f (l, μ) : Qbar)) ∈ D.I := by
  have hf := fun N d u => ((fr Qbar N d).1 u).1
  choose γ hγ using fun l => (fr Qbar M d).2.1 _ (h.2 l)
  obtain ⟨Φ, e⟩ : ∃ Φ : (Option (Fin (M + 1) × ExponentVector M d) → Qbar) →ₗ[Qbar] FinSuccPolynomial M Qbar, ∀ u, Φ u = u none • X i ^ (d + δ) -
      ∑ l, (polynomialFromCoefficients fun μ => u (some (l, μ))) * polynomialFromCoefficients (fun μ => (f (l, μ) : Qbar)) := ⟨(LinearMap.proj none).smulRight _ - ∑ l,
    LinearMap.mulRight Qbar _ ∘ₗ flipFirstBlock M d ∘ₗ LinearMap.funLeft Qbar Qbar fun μ => some (l, μ), fun u => by
      rw [LinearMap.sub_apply, LinearMap.sum_apply]; rfl⟩
  refine (exists_normalized_bounded_relation u1 ev li down2 hIdealLe9 (j := 10) (Fintype.card_option.trans_le (boostedConfig 1 24 (Le.add (.pairSub (toFamily2 l (budget (le_tower3 20) routing_lower_bound)))
    .discriminant_estimates_le_bound))) (fun _ : Unit => Φ) hWeightBound14 (fun _ u => e u ▸ IsHomogeneous.sub ((homogeneousSubmodule _ _ _).smul_mem _ (isHomogeneous_X_pow _ _))
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _))) (fun x m => ?_) (u := fun o => o.elim c fun q => γ q.1 q.2) (fun _ => ?_) (μ := none) c0).elim
      fun u ⟨p, q, r, _⟩ => ⟨fun q => u (some q), fun _ => p _, by simpa only [e, r, OneMemClass.coe_one, one_smul] using q ()⟩
  · obtain ⟨p, h, rfl⟩ := hWitness x m
    refine ⟨1, one_ne_zero, fun _ u q => ⟨_, block_mul_sub_mul u1 ev (up u1 (q none) (Nat.zero_le _)) (degree_le_of_bounded_shear u1 ev (w := fun _ : Unit => p i) (scaleChain (by simp))
      (boostedConfig 1 20 (Le.add (.pairSub routing_lower_bound) (.pairSub l1))) (fun _ => le_rfl) fun _ => lo u1 (h i)) (block_sum_mul u1 ev ((Fintype.card_fin _).trans_le
        (boostedConfig 1 0 (Le.add (.pairSub (le_tower3 0)) .discriminant_estimates_le_bound))) (fun l => block_eval_homogeneous_form u1 ev (le_tower3 20) routing_lower_bound (fun μ => up u1 (q (some (l, μ))) (Nat.zero_le 6))
          fun i => lo u1 (h i)) fun l => block_eval_homogeneous_form u1 ev (le_tower3 20) l1 (fun μ => c1 (l, μ)) fun i => lo u1 (h i)) (block_ite_one_zero u1 ev True), ?_⟩⟩
    simp [e, eval_homogeneous_form_cast fr]
  · convert sub_mem (D.I.mul_mem_left (C c) h.1) (sum_mem fun l (_ : l ∈ Finset.univ) => D.I.mul_mem_left (g l) (hc l)) using 1
    simp only [e, Option.elim, hγ, smul_eq_C_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (g _)]
    ring
end
theorem associated_of_dvd_of_support_subset (fr : AnalyticFrameCoordinates) {κ d : ℕ} {u u' : ExponentVector (κ + 1) d → Qbar} {μ : ExponentVector (κ + 1) d} (m : ∑ i, (μ i : ℕ) = d) (o : u' μ ≠ 0)
    (s : ∀ i, u i = 0 → u' i = 0) (h : dehomogenize11 (polynomialFromCoefficients u) ∣ dehomogenize11 (polynomialFromCoefficients u')) : Associated (dehomogenize11 (polynomialFromCoefficients u)) (dehomogenize11 (polynomialFromCoefficients u')) := by
  obtain ⟨Q, q⟩ := h
  have f := (fr Qbar κ d).2.2.2
  have z : dehomogenize11 (polynomialFromCoefficients u') ≠ 0 := fun z => o (((f u').2.1 μ m).symm.trans (by rw [z]; rfl))
  have dg : (dehomogenize11 (polynomialFromCoefficients u')).totalDegree ≤ (dehomogenize11 (polynomialFromCoefficients u)).totalDegree := totalDegree_le_of_support_subset fun α m => by
    obtain ⟨ν, v1, v2⟩ := (f _).2.2 α m
    obtain rfl : α = Finsupp.equivFunOnFinite.symm fun i => (ν i.succ : ℕ) := Finsupp.ext v2
    rw [mem_support_iff, (f _).2.1 ν v1] at m ⊢
    exact mt (s ν) m
  rw [q] at z dg ⊢
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at dg
  rw [totalDegree_eq_zero_iff_eq_C.1 (by omega : Q.totalDegree = 0)] at z ⊢
  exact associated_mul_unit_right _ _ ((Ne.isUnit (C_ne_zero.1 (right_ne_zero_of_mul z))).map C)
theorem chartData2 (par : ExistsBoundedHypersurfacePresentation) (bounded_integral_coefficient_space : EffectiveNullstellensatz5) (pt : BoundedPointLowerBound) (li : GaloisAnnihilatorHeightBound) (ev : LogHouseArithmeticBounds) (fr : AnalyticFrameCoordinates) : ExistsBoundedPresentation := fun M κ δ D k G ok hParam U u1 low => by
  obtain ⟨d, chainDim, e, n, u, a, μ, nd, p, μ1, μ2, hParSpec⟩ := par M κ δ D k G ok
  obtain ⟨t, hTSpec, C₀, ce⟩ := bounded_integral_coefficient_space M κ δ D k G ok
  have down2 := pt M κ δ D k G ok ((self_le_T 40 k).trans hParam) U low
  have le := ok.le
  have hMLeK : M ≤ k := by omega
  have hKappaLeM : κ ≤ M := by simpa using Fintype.card_le_of_embedding e
  have hCardLe : card (Fin (M + 1)) ≤ T 20 k := (Fintype.card_fin _).trans_le (boostedConfig 1 0 (Le.add (.pairSub (le_tower3 0)) .discriminant_estimates_le_bound))
  have l1 : κ + 1 ≤ T 20 k := boostedConfig 1 0 (Le.add (.pairSub (le_tower3 0)) .discriminant_estimates_le_bound)
  have hMLeT : M ≤ T 20 k := le_tower3 20
  have hDeltaLeT : δ ≤ T 20 k := le_tower3 20
  have lt : t ≤ T 20 k := le_T_of_le_T hTSpec
  have g : ∀ {a b}, a ≤ T 20 k → b ≤ T 20 k → a + b ≤ G := fun h h' => (boostedConfig 1 20 (Le.add (.pairSub h) (.pairSub h'))).trans hParam
  have hf := fun N d u => ((fr Qbar N d).1 u).1
  have nn : ∀ i, Condition k 1 U (n i) := fun i => intStep u1 (le_T_of_le_T ((nd i).trans chainDim))
    ((ev.2.2 _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one2 u1)))
  have hw : ∀ p : Fin (M + 1) → BaseField, Lower U p → ∃ w : Fin (κ + 1 + 1) → BaseField, (∀ i, Condition k 2 U (w i)) ∧
      ∀ P, eval (fun i => (p i : Qbar)) (blockProjectionMatrix e (fun i => (n i : Qbar)) P) = eval (fun i => (w i : Qbar)) P := fun p h =>
    ⟨Fin.cons (p (e 0)) (Fin.cons (∑ i, n i * p i) fun j => p (e j.succ)), fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
      exacts [lo u1 (h _), block_sum_mul u1 ev (le_T_of_le_T hCardLe) nn fun i => lo u1 (h i), lo u1 (h _)], fun P => (eval_block_projection _ _ _ P).trans
        (congrArg (eval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))⟩
  obtain ⟨u', a1, a2, a3, hUSpec⟩ := exists_normalized_bounded_relation u1 ev li down2 (fun _ => And.left) (j := 4) (le_T_of_le_T (budget l1 chainDim))
    (fun _ : Unit => (blockProjectionMatrix e fun i => (n i : Qbar)).toLinearMap ∘ₗ flipFirstBlock _ d) (d := d) (g chainDim (Nat.zero_le _)) (fun _ u => is_homogeneous_block_projection _ _ (hf _ _ u))
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, hWLowerBound, two_mul_dist_le_of_geodesics⟩ := hw p h; ⟨1, one_ne_zero, fun _ u q => ⟨_, block_eval_homogeneous_form u1 ev l1 chainDim
      (fun i => up u1 (q i) zero_le_two) hWLowerBound, by rw [one_mul, r]; exact (two_mul_dist_le_of_geodesics _).trans (eval_homogeneous_form_cast fr _ _)⟩⟩)
    (fun _ => (p.key _ _ (hf _ _ u)).2 dvd_rfl) hParSpec
  have as := associated_of_dvd_of_support_subset fr (u' := fun i => u' i) μ1 (by simp [a3]) (fun i o => by simp [hUSpec i o]) ((p.key _ _ (hf _ _ _)).1 (a2 ()))
  obtain ⟨a', hScaledLe, hTagCapacity, hFirstIdxCard⟩ := boundedCoannihilator u1 ev li down2 (fun _ => And.left) fr hMLeK l1 chainDim _ (fun _ => is_homogeneous_block_projection _ _) (isHomogeneous_X Qbar)
    (g chainDim (scaleChain (by norm_num))) (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, hWLowerBound, two_mul_dist_le_of_geodesics⟩ := hw p h
      ⟨w, p, 1, one_ne_zero, hWLowerBound, h, r ▸ two_mul_dist_le_of_geodesics, fun i => by simp [r]⟩) id (fun _ => e 0) p.eq p.off
  choose f hF using fun i => (fr Qbar M δ).2.1 _ (D.mapFilt i)
  have hNotMemI : D.F (e 0) ∉ D.I := fun m => variable_not_mem_of_rename e p.ind (Compatibility.hermitianDomain2 D.prime D.hom D.mapFilt (two_pos.trans_le D.two).ne' D.maps D.nd
    ((bind₁_X_right D.F _).symm ▸ m))
  obtain ⟨f', c1, c2, hFSpec⟩ := boundedCoannihilator u1 ev li down2 (fun _ => And.left) fr hMLeK hMLeT hDeltaLeT (AlgHom.id _ _) (fun _ => id) D.mapFilt (g hDeltaLeT hDeltaLeT)
    (fun x ⟨_, p, q, c, h, h', c0, r, r'⟩ => ⟨p, q, c, c0, fun i => lo u1 (h i), h', fun P => by rw [r]; rfl, congrFun r'⟩)
    Prod.fst Prod.snd (a := f) (fun g => by simp [hF, mul_comm]) (i := e 0) (by rwa [hF])
  obtain ⟨c, hc⟩ := Compatibility.joinedRays D.prime D.hom D.mapFilt (F' := fun i => polynomialFromCoefficients fun μ => (f' (i, μ) : Qbar)) (fun _ => hf _ _ _) D.nd
    (fun i j => c2 (i, j)) hNotMemI
  have c0 : c ≠ 0 := fun z => hFSpec (by simpa [z] using hc (e 0))
  choose g' d1 d2 using fun i => exists_bounded_pow_expression_mod_ideal u1 ev li down2 (fun _ => And.left) fr hMLeK hDeltaLeT lt (g lt hDeltaLeT)
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => ⟨p, h, r⟩) c1 c0 hc (ce i)
  let B := Sum.elim (fun i => (n i : BaseField)) (Sum.elim u' (Sum.elim a' (Sum.elim f' fun q : _ × _ => g' q.1 q.2)))
  have hB : ∀ i, Condition k 12 U (B i) := Sum.rec (fun i => up u1 (nn i) (by norm_num)) (Sum.rec (fun i => up u1 (a1 i) (by norm_num))
    (Sum.rec (fun i => up u1 (hScaledLe i) (by norm_num)) (Sum.rec (fun i => up u1 (c1 i) (by norm_num)) fun q => d1 _ _)))
  obtain ⟨s, ε, hs⟩ : ∃ s, ∃ _ : Fin (M + 1) ⊕ ExponentVector (κ + 1) d ⊕ Fin (M + 1) × ExponentVector (κ + 1) d ⊕ Fin (M + 1) × ExponentVector M δ ⊕
      Fin (M + 1) × Fin (M + 1) × ExponentVector M t ≃ Fin s, M + δ + s + d + t ≤ T 30 k := ⟨_, Fintype.equivFin _, by
    have : _ ≤ T 25 k := le_T_of_le_T (budget l1 chainDim)
    have : _ ≤ T 25 k := le_T_of_le_T (toFamily2 hMLeK (budget l1 chainDim))
    have : _ ≤ T 25 k := le_T_of_le_T (toFamily2 hMLeK (budget hMLeT hDeltaLeT))
    have : _ ≤ T 25 k := toFamily2 hMLeK (toFamily2 hMLeK (budget hMLeT lt))
    have : T 20 k ≤ T 25 k := le_T_of_le_T le_rfl
    have : 9 * T 25 k ≤ T 30 k := boostedConfig 1 25 (Le.mul .discriminant_estimates_le_bound (.pairSub le_rfl))
    simp only [Fintype.card_sum]
    omega⟩
  refine ⟨⟨s, d, t, e, fun i => ε (.inl i), fun μ => ε (.inr (.inl μ)), fun i μ => ε (.inr (.inr (.inl (i, μ)))),
    fun i μ => ε (.inr (.inr (.inr (.inl (i, μ))))), fun i l μ => ε (.inr (.inr (.inr (.inr (i, l, μ))))), μ, μ1, μ2⟩, B ∘ ε.symm, hs,
    fun i => (hB _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (boostedConfig 2 37 (Le.pow (.pairSub le_rfl) .discriminant_estimates_le_bound) : T 37 k ^ 12 ≤ T 40 k))
      (zero_le_one.trans u1)), ?_, ?_, c, c0, fun i => ?_⟩
  · simp [B, a3]
  · unfold TaggedSlotIndex.A
    simp only [TaggedSlotIndex.H, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr, SubringClass.coe_natCast]
    exact ⟨p.ind, as.irreducible p.dehomogenization_irreducible, fun R m h => (p.key R m h).trans as.dvd_iff_dvd_left, hTagCapacity, hFirstIdxCard⟩
  · simp only [TaggedSlotIndex.F, TaggedSlotIndex.squareSlot, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr]
    exact ⟨hc i, d2 i⟩
end DynamicalHeightDescent.M.Approx4
