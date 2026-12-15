/- Reading edition
Develops normalized logarithmic height inequalities for scaling, products, matrices and
monomials, then derives upper and lower height bounds for images of points under
homogeneous maps via linear relations.
-/

import P.AdditionalResults.G.GeneralPositionAndHomogeneousMaps
import P.AdditionalResults.S.SiegelLemmaForCurveInterpolation
import P.AdditionalResults.H.HeightUnderFieldExtension

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (CoordSpace K N)}
open Height
variable [NumberField K] [NumberField L] {ι κ : Type} [Fintype ι] [Fintype κ] {U V : ℝ}

def logHouse (x : ι → K) : ℝ := logHeight x / finrank ℚ K
theorem ht_eq_logHouse (x : CoordSpace K N) : ht x = logHouse x := rfl
theorem finrank_rat_pos (K : Type) [Field K] [NumberField K] : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
theorem logHouse_nonneg2 (x : ι → K) : 0 ≤ logHouse x := div_nonneg (logHeight_nonneg x) (finrank_rat_pos K).le
theorem logHouse_smul (x : ι → K) {c : K} (h : c ≠ 0) : logHouse (c • x) = logHouse x := by rw [logHouse, logHeight_smul_eq_logHeight x h, logHouse]
theorem logHouse_pow (x : ι → K) (n : ℕ) : logHouse (x ^ n) = n * logHouse x := by rw [logHouse, logHeight_pow, mul_div_assoc, logHouse]
theorem logHouse_comp_ringHom (s : K →+* L) (x : ι → K) : logHouse (s ∘ x) = logHouse x := by
  rw [logHouse, logHouse, div_eq_div_iff (finrank_rat_pos L).ne' (finrank_rat_pos K).ne', mul_comm, mul_comm (logHeight x)]
  exact TwoEmbeddingInterpolation.M.logHeight_base_change_scaling K L ι s x
theorem log_house_zero : logHouse (0 : ι → K) = 0 := by rw [logHouse, logHeight_zero, zero_div]
theorem logHouse_mul_le2 (x : ι → K) (y : κ → K) : logHouse (fun a : ι × κ => x a.1 * y a.2) ≤ logHouse x + logHouse y := by
  have z := add_nonneg (logHouse_nonneg2 x) (logHouse_nonneg2 y)
  obtain rfl | a := eq_or_ne x 0
  · simp only [Pi.zero_apply, zero_mul]; exact log_house_zero.trans_le z
  obtain rfl | b := eq_or_ne y 0
  · simp only [Pi.zero_apply, mul_zero]; exact log_house_zero.trans_le z
  rw [logHouse, logHeight_fun_mul_eq a b, add_div]; rfl
theorem logHouse_le_of_signed_entries {x : ι → K} {y : κ → K} (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : logHouse y ≤ logHouse x := by
  have : ∀ a, ∃ s : Fin 2 × ι ⊕ Unit, y a = Sum.elim (fun p => ![-1, 1] p.1 * x p.2) (0 : Unit → K) s := fun a => by
    rcases h a with h | ⟨b, h | h⟩
    exacts [⟨.inr (), h⟩, ⟨.inl (1, b), by simpa using h⟩, ⟨.inl (0, b), by simpa using h⟩]
  choose g hg using this
  have := logHouse_mul_le2 ![-1, 1] x
  rw [show logHouse ![(-1 : K), 1] = 0 by rw [logHouse, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one, zero_div],
    zero_add] at this
  rw [show y = _ ∘ g from funext hg]
  exact (div_le_div_of_nonneg_right ((logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq _).le) (finrank_rat_pos K).le).trans this
theorem logHouse_mulVec_le [Nonempty κ] (A : ι × κ → K) (x : κ → K) :
    logHouse (fun j => ∑ i, A (j, i) * x i) ≤ Fintype.card κ + logHouse A + logHouse x := by
  have := logHeight_linearMap_apply_le A x
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card] at this
  rw [logHouse, logHouse, logHouse, add_assoc, ← add_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀' (finrank_rat_pos K)]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (Fintype.card κ))) (finrank_rat_pos K).le]
theorem small {ρ W : Type} [AddCommGroup W] [Module K W] (R : ρ → κ → K) {J : ℝ} (hJNonneg6 : 0 ≤ J) (hR : ∀ i, logHouse (R i) ≤ J)
    (φ : (κ → K) →ₗ[K] W) (h : ∃ v, φ v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v, φ v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧ logHouse v ≤ Fintype.card κ * J + Fintype.card κ ^ 2 := by
  classical
  obtain ⟨v, ⟨v1, v2⟩, combinedGeneratorSystem⟩ := (measure fun v : κ → K => (Finset.univ.filter fun a => v a ≠ 0).card).wf.has_min _ h
  obtain ⟨w, hWNonzero, hWidthBound, hWSmall⟩ := TwoEmbeddingInterpolation.exists_small_height_kernel_vector (Sum.elim R fun a : {a // v a = 0} => Pi.single a.1 1) (J * finrank ℚ K)
    (mul_nonneg hJNonneg6 (finrank_rat_pos K).le) (by
      rintro (i | a) <;> refine (div_le_iff₀ (finrank_rat_pos K)).1 ?_
      · exact hR i
      · refine le_trans (logHouse_le_of_signed_entries (x := (0 : Unit → K) ^ 0) fun b => ?_) (by rwa [logHouse_pow, Nat.cast_zero, zero_mul])
        by_cases c : b = a <;> simp [c])
    ⟨v, fun z => v1 (by rw [z, map_zero]), by rintro (i | a); exacts [v2 i, by simp [a.2]]⟩
  have hWVanish : ∀ a, v a = 0 → w a = 0 := fun a z => by simpa using hWidthBound (.inr ⟨a, z⟩)
  refine ⟨w, fun z => ?_, fun i => hWidthBound (.inl i), ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hWNonzero
    replace ha : w a ≠ 0 := ha
    refine combinedGeneratorSystem (v - (v a / w a) • w) ⟨by rwa [map_sub, map_smul, z, smul_zero, sub_zero], fun i => by
      rw [dotProduct_sub, dotProduct_smul, v2, show R i ⬝ᵥ w = 0 from hWidthBound (.inl i), smul_zero, sub_zero]⟩
      (Finset.card_lt_card ⟨fun b => ?_, fun c => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mt fun c => by simp [c, hWVanish b c]
    · simpa [ha] using c (Finset.mem_filter.2 ⟨Finset.mem_univ a, mt (hWVanish a) ha⟩)
  · have : Real.log ((Fintype.card κ).factorial : ℝ) ≤ Fintype.card κ ^ 2 :=
      (Real.log_le_log (by positivity) (show _ ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ by
        exact_mod_cast Nat.factorial_le_pow _)).trans (by
        rw [Real.log_pow, sq]
        exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [logHouse, div_le_iff₀ (finrank_rat_pos K)]
    nlinarith [finrank_rat_pos K]
def combinedGeneratorSystem (K : Type) [Field K] (N m : ℕ) (μ : Fin (N + 1) → Fin (m + 1)) : ProjPolynomial K N :=
  if ∑ i, (μ i : ℕ) = m then ∏ i, MvPolynomial.X i ^ (μ i : ℕ) else 0
omit [NumberField K] in
theorem monomial_isHomogeneous (μ) : (combinedGeneratorSystem K N m μ).IsHomogeneous m := by
  unfold combinedGeneratorSystem
  split_ifs with h
  · have := IsHomogeneous.prod (R := K) Finset.univ _ _ fun i _ => isHomogeneous_X_pow i (μ i : ℕ)
    rwa [h] at this
  · exact isHomogeneous_zero _ _ _
omit [NumberField K] in
theorem exists_monomial_expansion2 {G : ProjPolynomial K N} (h : G.IsHomogeneous m) : ∃ c : _ → K, ∑ μ, c μ • combinedGeneratorSystem K N m μ = G := by
  rw [← Submodule.mem_span_range_iff_exists_fun, G.as_sum]
  refine Submodule.sum_mem _ fun ν z => ?_
  have d : ν.degree = m := by_contra fun w => mem_support_iff.1 z (h.coeff_eq_zero w)
  rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (d ▸ ν.le_degree i)⟩,
    if_pos (ν.degree_eq_sum.symm.trans d)⟩)
theorem logHouse_monomials_le (x : CoordSpace K N) (h : x ≠ 0) : logHouse (fun μ => eval x (combinedGeneratorSystem K N m μ)) ≤ m * ht x := by
  have := logHeight_fun_prod_eq (K := K) (α := Fin m) (ι := fun _ => Fin (N + 1)) (x := fun _ => x) fun _ => h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [ht, ← mul_div_assoc, ← this]
  refine logHouse_le_of_signed_entries fun μ => ?_
  unfold combinedGeneratorSystem
  split_ifs with c
  · let j : Fin m ≃ Σ i, Fin (μ i) := Fintype.equivOfCardEq (by simp [c])
    refine .inr ⟨fun a => (j a).1, .inl ?_⟩
    rw [j.prod_comp fun p => x p.1, Fintype.prod_sigma]
    simp
  · exact .inl (map_zero _)
def realPeriodCoords (y : CoordSpace K N) (b : κ → K) (i j : Fin (N + 1)) (q : Fin (N + 1) × κ) : K :=
  ((if q.1 = j then y i else 0) - if q.1 = i then y j else 0) * b q.2
omit [NumberField K] in
theorem cross_dotProduct_eq (y : CoordSpace K N) (b : κ → K) (i j c) :
    realPeriodCoords y b i j ⬝ᵥ c = y i * ∑ a, c (j, a) * b a - y j * ∑ a, c (i, a) * b a := by
  simp only [realPeriodCoords, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc, mul_comm (b _)]
theorem logHouse_cross_le (y : CoordSpace K N) (b : κ → K) (i j) : logHouse (realPeriodCoords y b i j) ≤ ht y + logHouse b :=
  (logHouse_mul_le2 (fun l => (if l = j then y i else 0) - if l = i then y j else 0) b).trans (add_le_add_left (logHouse_le_of_signed_entries fun l => by
    split_ifs with a b b
    exacts [.inl (by rw [← a, ← b, sub_self]), .inr ⟨_, .inl (sub_zero _)⟩, .inr ⟨_, .inr (zero_sub _)⟩,
      .inl (sub_self _)]) _)
theorem rel (t : HomogeneousSelfMap K N m) (B : κ → ProjPolynomial K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : GeneralPosition2 (2 * m) X) {J : ℝ} (hJNonneg6 : 0 ≤ J)
    (h : ∀ x ∈ X, ht (t.act2 x) + logHouse (fun a => eval x (B a)) ≤ J) : ∃ (c : Fin (N + 1) × κ → K) (r : K), r ≠ 0 ∧
      (∀ i, ∑ a, c (i, a) • B a = C r * t.F i) ∧
      logHouse c ≤ ((N + 1) * Fintype.card κ) * J + ((N + 1) * Fintype.card κ) ^ 2 := by
  classical
  let φ : (Fin (N + 1) × κ → K) →ₗ[K] Fin (N + 1) → ProjPolynomial K N :=
    .pi fun i => Fintype.linearCombination K B ∘ₗ LinearMap.funLeft K K (Prod.mk i)
  have hφ : ∀ c i, φ c i = ∑ a, c (i, a) • B a := fun c i => Fintype.linearCombination_apply _ _ _
  let R := fun p : X × Fin (N + 1) × Fin (N + 1) => realPeriodCoords (t.act2 p.1) (fun a => eval p.1.1 (B a)) p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = t.act2 p.1 p.2.1 * eval p.1.1 (φ c p.2.2) - t.act2 p.1 p.2.2 * eval p.1.1 (φ c p.2.1) :=
    fun p c => by simp only [R, cross_dotProduct_eq, hφ, map_sum, smul_eval]
  choose c hc using s
  have e : φ (fun q => c q.1 q.2) = t.F := funext fun i => (hφ _ i).trans (hc i)
  obtain ⟨v, v1, v2, v3⟩ := small R hJNonneg6 (fun p => (logHouse_cross_le _ _ _ _).trans (h _ p.1.2)) φ
    ⟨_, fun z => t.arithmeticAction_ne_zero one_ne_zero (funext fun i => by rw [HomogeneousSelfMap.act2, ← e, z]; exact map_zero _), fun p => by
      rw [hR, e]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨r, hr⟩ := t.proportional_of_general_position (G := φ v) (fun i => hφ v i ▸ IsHomogeneous.sum _ _ _ fun a _ =>
    (homogeneousSubmodule _ K m).smul_mem _ (hB a)) g fun x y i j =>
      sub_eq_zero.1 ((hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  exact ⟨v, r, fun z => v1 (funext fun i => by simp [hr, z]), fun i => (hφ v i).symm.trans (hr i), by simpa using v3⟩
theorem height_image_le_of_relation [Nonempty κ] (t : HomogeneousSelfMap K N m) (B : κ → ProjPolynomial K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : GeneralPosition2 (2 * m) X) {J n : ℝ} (hJNonneg6 : 0 ≤ J)
    (hn : (N + 1) * Fintype.card κ ≤ n) (h : ∀ x ∈ X, ht (t.act2 x) + logHouse (fun a => eval x (B a)) ≤ J) (z : CoordSpace K N) :
    ht (t.act2 z) ≤ logHouse (fun a => eval z (B a)) + (n * J + 2 * n ^ 2) := by
  obtain ⟨c, r, hRel, a, b⟩ := rel t B hB s g hJNonneg6 h
  have := logHouse_mulVec_le c fun a => eval z (B a)
  rw [show (fun j => ∑ i, c (j, i) * eval z (B i)) = r • t.act2 z from funext fun j => by
    simpa [smul_eval, HomogeneousSelfMap.act2] using congrArg (eval z) (a j), logHouse_smul _ hRel] at this
  have hCardOne : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hCardLe : (Fintype.card κ : ℝ) ≤ (N + 1) * Fintype.card κ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  generalize ((N : ℝ) + 1) * Fintype.card κ = w at *
  rw [ht_eq_logHouse]
  nlinarith
def constantLift (N e : ℕ) : ℕ := 4 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2
theorem ActiveKeysBounded.act2 {f : HomogeneousSelfMap K N e} (h : f.MapsToProj X Y) (b : ActiveKeysBounded V Y) : ∀ x ∈ X, ht (f.act2 x) ≤ V := fun x y =>
  let ⟨_, c0, z⟩ := h x y
  (logHouse_smul _ c0).symm.trans_le (b _ z).2
theorem le_constantLift_mul {J : ℝ} (topColumn : 0 ≤ U) (h : J ≤ 2 * (e + 1) * U) :
    ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) * J + 2 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2 ≤ constantLift N e * (U + 1) := by
  have a : (1 : ℝ) ≤ e + 1 := le_add_of_nonneg_left (by positivity)
  have b : (e : ℝ) + 1 ≤ (N + 1) ^ 2 * (e + 1) ^ (N + 1) := (le_self_pow₀ a N.succ_ne_zero).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)))
  rw [constantLift]
  push_cast
  generalize ((N : ℝ) + 1) ^ 2 * (e + 1) ^ (N + 1) = n at *
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b zero_le_two) topColumn))
    (zero_le_one.trans (a.trans b)), mul_nonneg (sq_nonneg n) topColumn]
theorem ActiveKeysBounded.nonneg2 (g : GeneralPosition2 k X) (a : ActiveKeysBounded U X) : 0 ≤ U :=
  let ⟨x, y, _⟩ := g.ex (isAdapted_of_forall fun _ _ => trivial)
  (logHouse_nonneg2 x).trans (a x y).2
theorem height_map_upper_bound {f : HomogeneousSelfMap K N e} (h : f.MapsToProj X Y) (g : GeneralPosition2 (2 * e) X) (a : ActiveKeysBounded U X) (b : ActiveKeysBounded U Y) {z : CoordSpace K N}
    (z0 : z ≠ 0) : ht (f.act2 z) ≤ e * ht z + constantLift N e * (U + 1) := by
  have topColumn := a.nonneg2 g
  have hNNonneg := N.cast_nonneg (α := ℝ)
  have e0 := e.cast_nonneg (α := ℝ)
  refine (height_image_le_of_relation f (combinedGeneratorSystem K N e) monomial_isHomogeneous (fun i => exists_monomial_expansion2 (f.hom i)) g (J := U + e * U) (by positivity) ?_ (fun x y =>
    add_le_add (b.act2 h x y) ((logHouse_monomials_le x (a x y).1).trans (mul_le_mul_of_nonneg_left (a x y).2 e0))) z).trans
    (add_le_add (logHouse_monomials_le z z0) (le_constantLift_mul topColumn (by nlinarith [mul_nonneg e0 topColumn])))
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  gcongr
  nlinarith
theorem height_map_lower_bound {f : HomogeneousSelfMap K N e} (finite_span_of_slot_degree_bounds : ∀ i, MvPolynomial.X i ^ (m + e) ∈ Ideal.span (Set.range f.F)) (h : f.MapsToProj X Y)
    (g : GeneralPosition2 (2 * (m + e)) X) (a : ActiveKeysBounded U X) (b : ActiveKeysBounded U Y) {z : CoordSpace K N} (z0 : z ≠ 0) :
    e * ht z ≤ ht (f.act2 z) + constantLift N (m + e) * (U + 1) := by
  have topColumn := a.nonneg2 g
  have e0 := e.cast_nonneg (α := ℝ)
  have k : ∀ x : CoordSpace K N, x ≠ 0 → logHouse (fun p : _ × Fin (N + 1) => eval x (combinedGeneratorSystem K N m p.1 * f.F p.2)) ≤
      m * ht x + ht (f.act2 x) := fun x y => by
    simp only [map_mul]
    exact (logHouse_mul_le2 (fun μ => eval x (combinedGeneratorSystem K N m μ)) (f.act2 x)).trans (add_le_add_left (logHouse_monomials_le x y) _)
  have := height_image_le_of_relation (HomogeneousSelfMap.scale2 K N (m + e)) _ (fun p : _ × Fin (N + 1) => (monomial_isHomogeneous p.1).mul (f.hom p.2)) (fun i => by
      obtain ⟨q, hQHom, hScalars⟩ := exists_homogeneous_span_coeffs f.hom (isHomogeneous_X_pow i _) (finite_span_of_slot_degree_bounds i)
      choose c hc using fun j => exists_monomial_expansion2 (hQHom j)
      refine ⟨fun p => c p.2 p.1, Eq.trans ?_ hScalars⟩
      simp only [Fintype.sum_prod_type_right, ← hc, Finset.sum_mul, smul_mul_assoc])
    g (J := (m + e : ℕ) * U + (m * U + U)) (by positivity) ?_ (fun x y => add_le_add (by
      rw [HomogeneousSelfMap.arithmeticAction_tensorPow, ht_eq_logHouse, logHouse_pow]
      exact mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) ((k x (a x y).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) (b.act2 h x y)))) z |>.trans
    (add_le_add (k z z0) (le_constantLift_mul (N := N) (e := m + e) topColumn (by push_cast; nlinarith [mul_nonneg e0 topColumn])))
  · rw [HomogeneousSelfMap.arithmeticAction_tensorPow, ht_eq_logHouse, logHouse_pow, ← ht_eq_logHouse, Nat.cast_add] at this
    linarith
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [mul_comm (_ ^ _) ((N : ℝ) + 1), ← mul_assoc, ← sq]
    gcongr
    linarith
theorem ActiveKeysBounded.map (a : ActiveKeysBounded U X) (s : K →+* L) : ActiveKeysBounded U ((s ∘ ·) '' X) := by
  rintro _ ⟨x, y, rfl⟩
  exact ⟨fun z => (a x y).1 (funext fun i => (map_eq_zero s).1 (congrFun z i)), (logHouse_comp_ringHom s x).trans_le (a x y).2⟩
theorem height_frame_change_le {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (a : ActiveKeysBounded U X) (z : CoordSpace K N) :
    ht (u.1 *ᵥ z) ≤ ht z + 2 * (N + 1) ^ 4 * (U + 1) := by
  let S := {x ∈ X | ht (u.1 *ᵥ x) ≤ 0}
  have one : logHouse ((0 : Unit → K) ^ 0) ≤ 0 := by rw [logHouse_pow, Nat.cast_zero, zero_mul]
  have fr : Frame ((u.1 *ᵥ ·) '' S) := ⟨h.1.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((logHouse_le_of_signed_entries fun _ => .inr ⟨(), .inl (by simp)⟩).trans one)⟩, y.2⟩,
    fun i => (h.2 i).imp fun c w => ⟨w.1, w.2.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((logHouse_le_of_signed_entries fun b => by by_cases n : b = i <;> simp [n]).trans ((logHouse_smul _ w.1).trans_le one))⟩, y.2⟩⟩⟩
  have topColumn : 0 ≤ U := h.1.elim fun x y => (logHouse_nonneg2 x).trans (a x y.1).2
  let R := fun p : S × Fin (N + 1) × Fin (N + 1) => realPeriodCoords (u.1 *ᵥ p.1.1) p.1.1 p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = (u.1 *ᵥ p.1.1) p.2.1 * (of (Function.curry c) *ᵥ p.1.1) p.2.2 -
      (u.1 *ᵥ p.1.1) p.2.2 * (of (Function.curry c) *ᵥ p.1.1) p.2.1 := fun p c => cross_dotProduct_eq _ _ _ _ _
  obtain ⟨v, v1, v2, v3⟩ := small R topColumn (fun p => (logHouse_cross_le _ _ _ _).trans
    ((add_le_add p.1.2.2 (a _ p.1.2.1).2).trans_eq (zero_add _))) LinearMap.id
    ⟨fun q => u.1 q.1 q.2, fun w => u.ne_zero (Matrix.ext fun i j => congrFun w (i, j)), fun p => by
      rw [hR]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨t, ht'⟩ := fr.eq_smul_one_of_proportional (RingHom.id K) (RingHom.id K) (A := of (Function.curry v) * u⁻¹.1) (by
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (HomogeneousSelfMap.arithmeticAction_of_gl u x ▸ (HomogeneousSelfMap.ratio_scalar_descends u).arithmeticAction_ne_zero (a x y.1).1)
    replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
    refine ⟨(of (Function.curry v) *ᵥ x) i / (u.1 *ᵥ x) i, funext fun j => ?_⟩
    change (_ *ᵥ u.1 *ᵥ x) j = _ * (u.1 *ᵥ x) j
    rw [mulVec_mulVec, Units.inv_mul_cancel_right, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination (hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, one_mul] at ht'
  have := logHouse_mulVec_le v z
  rw [show (fun j => ∑ i, v (j, i) * z i) = t • u.1 *ᵥ z from (congrArg (· *ᵥ z) ht').trans (smul_mulVec _ _ _),
    logHouse_smul _ fun w => v1 (funext fun q => by simpa [w] using congrFun₂ ht' q.1 q.2)] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at v3 this
  push_cast at v3 this
  have n1 : (1 : ℝ) ≤ N + 1 := le_add_of_nonneg_left N.cast_nonneg
  have hSelfPow := le_self_pow₀ n1 four_ne_zero
  have hPowMul := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ n1 (by norm_num : 2 ≤ 4)) topColumn
  rw [ht_eq_logHouse, ht_eq_logHouse]
  nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans n1) 4) topColumn]

end SupplementaryConditions
