/- Reading edition
Builds homogeneous components for functions homogeneous under a scaling action. Proves
they are additive and respect products and subring closures, then derives that bounded
denominators exist in integral models.
-/

import Mathlib
import P.PureShimura.M.ModPFrobeniusLiftReductionSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds

section SetupSection
variable (T : AuxiliaryBounds)

theorem eq_zero_of_ev_eq_zero5 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgNumbers id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgNumbers).2 hf
  have h2 := T.ind {f} h1
  have h3 := (linearIndepOn_singleton_iff ℂ).1 h2
  apply h3
  funext x
  exact h x

theorem eq_zero_of_homogeneous_sum_eq_zero (g : ℕ → T.R) (L : ℕ) (hg : ∀ j, T.extendedDegree j (g j))
    (hs : ∑ j ∈ Finset.range L, g j = 0) (j : ℕ) (hj : j < L) : g j = 0 := by
  apply eq_zero_of_ev_eq_zero5
  intro x
  let P : Polynomial ℂ := ∑ i ∈ Finset.range L, Polynomial.C (T.ev x (g i)) * Polynomial.X ^ i
  have hEvalZero : ∀ s : ℂ, s ≠ 0 → P.eval s = 0 := by
    intro s hs0
    have e : ∀ i, T.ev (Units.mk0 s hs0 • x) (g i) = s ^ i * T.ev x (g i) := fun i => hg i _ x
    have h0 : T.ev (Units.mk0 s hs0 • x) (∑ i ∈ Finset.range L, g i) = 0 := by rw [hs, map_zero]
    rw [map_sum] at h0
    simp only [e] at h0
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    exact hEvalZero s hs
  have hc := congrArg (fun q => Polynomial.coeff q j) hP
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  simpa [Finset.sum_ite_eq, hj] using hc

theorem isHomogeneous_zero2 (j : ℕ) : T.extendedDegree j 0 := fun s x => by simp

theorem isHomogeneous_add2 {j : ℕ} {f g : T.R} (hf : T.extendedDegree j f) (hg : T.extendedDegree j g) : T.extendedDegree j (f + g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ j * T.ev x g := hg s x
    show T.ev (s • x) (f + g) = s.1 ^ j * T.ev x (f + g)
    rw [map_add, map_add, h1, h2]; ring

theorem isHomogeneous_neg3 {j : ℕ} {f : T.R} (hf : T.extendedDegree j f) : T.extendedDegree j (-f) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    show T.ev (s • x) (-f) = s.1 ^ j * T.ev x (-f)
    rw [map_neg, map_neg, h1]; ring

theorem isHomogeneous_sub {j : ℕ} {f g : T.R} (hf : T.extendedDegree j f) (hg : T.extendedDegree j g) : T.extendedDegree j (f - g) := by
  rw [sub_eq_add_neg]; exact isHomogeneous_add2 T hf (isHomogeneous_neg3 T hg)

theorem isHomogeneous_mul5 {j l : ℕ} {f g : T.R} (hf : T.extendedDegree j f) (hg : T.extendedDegree l g) : T.extendedDegree (j + l) (f * g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ l * T.ev x g := hg s x
    show T.ev (s • x) (f * g) = s.1 ^ (j + l) * T.ev x (f * g)
    rw [map_mul, map_mul, h1, h2]; ring

theorem isHomogeneous_one6 : T.extendedDegree 0 1 := fun s x => by simp

theorem isHomogeneous_algebraMap3 (b : AlgNumbers) : T.extendedDegree 0 (algebraMap AlgNumbers T.R b) := fun s x => by simp

noncomputable def decompLength (f : T.R) : ℕ := Classical.choose (T.inducedMap f)
noncomputable def decompPart (f : T.R) : ℕ → T.R := Classical.choose (Classical.choose_spec (T.inducedMap f))
noncomputable def homogComponent (j : ℕ) (f : T.R) : T.R := if j < decompLength T f then decompPart T f j else 0

theorem decompPart_isHomogeneous (f : T.R) (j : ℕ) : T.extendedDegree j (decompPart T f j) :=
  (Classical.choose_spec (Classical.choose_spec (T.inducedMap f))).1 j

theorem eq_sum_decompPart (f : T.R) : f = ∑ j ∈ Finset.range (decompLength T f), decompPart T f j :=
  (Classical.choose_spec (Classical.choose_spec (T.inducedMap f))).2

theorem homogComponent_isHomogeneous (j : ℕ) (f : T.R) : T.extendedDegree j (homogComponent T j f) := by
  unfold homogComponent; split_ifs
  · exact decompPart_isHomogeneous T f j
  · exact isHomogeneous_zero2 T j

theorem homogComponent_eq_zero_of_ge (j : ℕ) (f : T.R) (h : decompLength T f ≤ j) : homogComponent T j f = 0 := by
  unfold homogComponent; rw [if_neg (by omega)]

theorem sum_range_eq_of_vanish_beyond (u : ℕ → T.R) (n L : ℕ) (hnLe2 : n ≤ L) (hu : ∀ j, n ≤ j → u j = 0) :
    ∑ j ∈ Finset.range L, u j = ∑ j ∈ Finset.range n, u j := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 hnLe2)
  intro j _ hj
  exact hu j (by simpa using hj)

theorem eq_sum_homogComponent (f : T.R) : f = ∑ j ∈ Finset.range (decompLength T f), homogComponent T j f := by
  conv_lhs => rw [eq_sum_decompPart T f]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  unfold homogComponent; rw [if_pos (Finset.mem_range.1 hj)]

theorem homogComponent_eq_of_decomposition (f : T.R) (h : ℕ → T.R) (M : ℕ) (hh : ∀ j, T.extendedDegree j (h j))
    (hM : ∀ j, M ≤ j → h j = 0) (hf : f = ∑ j ∈ Finset.range M, h j) (j : ℕ) :
    homogComponent T j f = h j := by
  by_cases hj : j < decompLength T f + M
  · have hs : ∑ i ∈ Finset.range (decompLength T f + M), (homogComponent T i f - h i) = 0 := by
      rw [Finset.sum_sub_distrib,
        sum_range_eq_of_vanish_beyond T _ (decompLength T f) _ (by omega) (fun i hi => homogComponent_eq_zero_of_ge T i f hi),
        sum_range_eq_of_vanish_beyond T _ M _ (by omega) hM, ← eq_sum_homogComponent T f, ← hf, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_homogeneous_sum_eq_zero T (fun i => homogComponent T i f - h i) _
      (fun i => isHomogeneous_sub T (homogComponent_isHomogeneous T i f) (hh i)) hs j hj)
  · rw [homogComponent_eq_zero_of_ge T j f (by omega), hM j (by omega)]

theorem homogComponent_of_isHomogeneous (d : ℕ) (e : T.R) (he : T.extendedDegree d e) (j : ℕ) :
    homogComponent T j e = if j = d then e else 0 := by
  refine homogComponent_eq_of_decomposition T e (fun j => if j = d then e else 0) (d + 1) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · subst h; exact he
    · exact isHomogeneous_zero2 T j
  · rw [if_neg (by omega)]
  · rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d, if_pos (Finset.mem_range.2 (by omega))]

theorem homogComponent_zero (j : ℕ) : homogComponent T j 0 = 0 := by
  rw [homogComponent_of_isHomogeneous T 0 0 (isHomogeneous_zero2 T 0) j]; split_ifs <;> rfl

theorem homogComponent_add (f g : T.R) (j : ℕ) : homogComponent T j (f + g) = homogComponent T j f + homogComponent T j g := by
  refine homogComponent_eq_of_decomposition T (f + g) (fun j => homogComponent T j f + homogComponent T j g) (decompLength T f + decompLength T g)
    (fun j => isHomogeneous_add2 T (homogComponent_isHomogeneous T j f) (homogComponent_isHomogeneous T j g)) (fun j hj => ?_) ?_ j
  · rw [homogComponent_eq_zero_of_ge T j f (by omega), homogComponent_eq_zero_of_ge T j g (by omega), add_zero]
  · rw [Finset.sum_add_distrib,
      sum_range_eq_of_vanish_beyond T _ (decompLength T f) _ (by omega) (fun i hi => homogComponent_eq_zero_of_ge T i f hi),
      sum_range_eq_of_vanish_beyond T _ (decompLength T g) _ (by omega) (fun i hi => homogComponent_eq_zero_of_ge T i g hi),
      ← eq_sum_homogComponent T f, ← eq_sum_homogComponent T g]

theorem homogComponent_neg (f : T.R) (j : ℕ) : homogComponent T j (-f) = -homogComponent T j f := by
  have h := homogComponent_add T f (-f) j
  rw [add_neg_cancel, homogComponent_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem homogComponent_sub (f g : T.R) (j : ℕ) : homogComponent T j (f - g) = homogComponent T j f - homogComponent T j g := by
  rw [sub_eq_add_neg, homogComponent_add, homogComponent_neg, ← sub_eq_add_neg]

theorem homogComponent_mul_homogeneous (d : ℕ) (e : T.R) (he : T.extendedDegree d e) (f : T.R) (j : ℕ) :
    homogComponent T j (e * f) = if d ≤ j then e * homogComponent T (j - d) f else 0 := by
  refine homogComponent_eq_of_decomposition T (e * f) (fun j => if d ≤ j then e * homogComponent T (j - d) f else 0)
    (d + decompLength T f) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · have := isHomogeneous_mul5 T he (homogComponent_isHomogeneous T (j - d) f)
      rwa [Nat.add_sub_cancel' h] at this
    · exact isHomogeneous_zero2 T j
  · split_ifs with h
    · rw [homogComponent_eq_zero_of_ge T (j - d) f (by omega), mul_zero]
    · rfl
  · rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range d, (if d ≤ x then e * homogComponent T (x - d) f else 0) = 0 :=
      Finset.sum_eq_zero (fun x hx => if_neg (by simp at hx; omega))
    have h2 : ∀ x, (if d ≤ d + x then e * homogComponent T (d + x - d) f else 0) = e * homogComponent T x f :=
      fun x => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [h1, zero_add, Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.mul_sum, ← eq_sum_homogComponent T f]

theorem homogComponent_mem_closure (G : Set T.R) (hG : ∀ g ∈ G, ∃ d, T.extendedDegree d g) (f : T.R)
    (hf : f ∈ Subring.closure G) (j : ℕ) : homogComponent T j f ∈ Subring.closure G := by
  rw [Subring.mem_closure_iff] at hf
  revert j
  induction hf using AddSubgroup.closure_induction with
  | mem y hy =>
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro j
      rw [homogComponent_of_isHomogeneous T 0 1 (isHomogeneous_one6 T) j]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | mul_left g hg y hy ih =>
      intro j
      obtain ⟨d, hd⟩ := hG g hg
      rw [homogComponent_mul_homogeneous T d g hd y j]
      split_ifs
      · exact mul_mem (Subring.subset_closure hg) (ih (j - d))
      · exact zero_mem _
  | zero => intro j; rw [homogComponent_zero]; exact zero_mem _
  | add x y hx hy ihx ihy => intro j; rw [homogComponent_add]; exact add_mem (ihx j) (ihy j)
  | neg x hx ih => intro j; rw [homogComponent_neg]; exact neg_mem (ih j)

end SetupSection

section expTower
variable {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ)

theorem homogComponent_mem_integralModel (a : m.A V ⊤) (j : ℕ) : homogComponent T j a.1 ∈ m.A V ⊤ := by
  refine homogComponent_mem_closure T ((T.constantLift V ⊤ : Set T.R) ∪ Set.range m.z) ?_ a.1 a.2 j
  rintro g (hg | ⟨i, rfl⟩)
  · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hg
    exact ⟨0, isHomogeneous_algebraMap3 T b⟩
  · exact ⟨1, m.hOneLeZ2 i⟩

theorem homogComponent_mem_ideal (w : m.A V ⊤) (hw : w ∈ m.toFamily2 V ⊤) (j : ℕ) :
    ∃ u ∈ m.toFamily2 V ⊤, u.1 = homogComponent T j w.1 := by
  suffices H : ∀ c : m.A V ⊤, ∀ j, ∃ u ∈ m.toFamily2 V ⊤, u.1 = homogComponent T j (c.1 * w.1) by
    simpa using H 1 j
  have hw' : w ∈ Submodule.span (m.A V ⊤)
      {a : m.A V ⊤ | ∃ b : AlgNumbers, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap AlgNumbers T.R b} := hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    intro c j
    have hx' : x ∈ m.toFamily2 V ⊤ := Ideal.subset_span ⟨b, hb, hxb⟩
    refine ⟨⟨homogComponent T j c.1, homogComponent_mem_integralModel m V c j⟩ * x, Ideal.mul_mem_left _ _ hx', ?_⟩
    rw [mul_comm c.1 x.1, hxb, homogComponent_mul_homogeneous T 0 _ (isHomogeneous_algebraMap3 T b), if_pos (Nat.zero_le _),
      Nat.sub_zero, ← hxb, mul_comm]
    rfl
  | zero => intro c j; exact ⟨0, zero_mem _, by simp [homogComponent_zero]⟩
  | add x y hx hy ihx ihy =>
    intro c j
    obtain ⟨u₁, h₁, e₁⟩ := ihx c j
    obtain ⟨uFirst, h₂, e₂⟩ := ihy c j
    exact ⟨u₁ + uFirst, add_mem h₁ h₂, by simp only [AddMemClass.coe_add, mul_add, homogComponent_add, e₁, e₂]⟩
  | smul c' x hx ih =>
    intro c j
    obtain ⟨u, hu, e⟩ := ih (c * c') j
    exact ⟨u, hu, by rw [e]; simp only [smul_eq_mul, MulMemClass.coe_mul, mul_assoc]⟩

theorem exists_homogeneous_numerator2 {κ : Type} [Field κ] (r : m.A V ⊤ →+* κ) (hr : LevelFunction r) (d : ℕ) (D : m.A V ⊤)
    (hD : T.extendedDegree d D.1) (j : ℕ) (b : κ) (hb : iteratedPderiv4 r j b) (c : m.A V ⊤) (hc : r D * b = r c) :
    ∃ a : m.A V ⊤, T.extendedDegree (d + j) a.1 ∧ r D * b = r a := by
  obtain ⟨d₀, a₁, a₂, h1, h2, hbSpec, hba⟩ := hb
  have hw : c * a₂ - D * a₁ ∈ m.toFamily2 V ⊤ := by
    rw [← hr.1]
    rw [map_sub, map_mul, map_mul, ← hc, ← hba]; ring
  obtain ⟨u, hu, huEq⟩ := homogComponent_mem_ideal m V _ hw (d + j + d₀)
  refine ⟨⟨homogComponent T (d + j) c.1, homogComponent_mem_integralModel m V c _⟩, homogComponent_isHomogeneous T _ _, ?_⟩
  have hTProp : T.extendedDegree (d + j + d₀) (D.1 * a₁.1) := by
    have := isHomogeneous_mul5 T hD h1
    rwa [show d + (d₀ + j) = d + j + d₀ by ring] at this
  have e : homogComponent T (d + j + d₀) (c * a₂ - D * a₁).1 = homogComponent T (d + j) c.1 * a₂.1 - D.1 * a₁.1 := by
    rw [show (c * a₂ - D * a₁).1 = a₂.1 * c.1 - D.1 * a₁.1 by push_cast; ring, homogComponent_sub,
      homogComponent_mul_homogeneous T d₀ a₂.1 h2 c.1, if_pos (by omega), Nat.add_sub_cancel,
      homogComponent_of_isHomogeneous T _ _ hTProp, if_pos rfl]
    ring
  have hr0 : r u = 0 := (hr.1 u).2 hu
  have hu' : u = ⟨homogComponent T (d + j) c.1, homogComponent_mem_integralModel m V c _⟩ * a₂ - D * a₁ :=
    Subtype.ext (huEq.trans (e.trans rfl))
  rw [hu', map_sub, map_mul, map_mul, sub_eq_zero] at hr0
  have h3 : (r D * b) * r a₂ = r ⟨homogComponent T (d + j) c.1, homogComponent_mem_integralModel m V c _⟩ * r a₂ := by
    rw [hr0, mul_assoc, hba]
  exact mul_right_cancel₀ hbSpec h3

end expTower

def UniformHomogeneousDenominator : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) K π s, m.IsLinearlyDisjoint K → ∃ (d : ℕ) (D : T.R), T.extendedDegree d D ∧
  ∀ K' V p, K ≤ K' → m.IsLinearlyDisjoint K' → m.Good V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), LevelFunction r →
    ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ b, r.IsIntegralElem b → ∃ c : m.A V ⊤, r D' * b = r c

theorem homogeneousDenominator_of_uniform (h : UniformHomogeneousDenominator) : exists_uniform_integral_denominator := by
  intro T m K π s hK
  obtain ⟨d, D, hD, H⟩ := h T m K π s hK
  refine ⟨d, D, hD, fun K' V p hKK' hK' hg κ _ r hr => ?_⟩
  obtain ⟨D', hD', hDSpec, hc⟩ := H K' V p hKK' hK' hg κ r hr
  refine ⟨D', hD', hDSpec, fun j b hb hint => ?_⟩
  obtain ⟨c, hc'⟩ := hc b hint
  exact exists_homogeneous_numerator2 m V r hr d D' (by rw [hD']; exact hD) j b hb c hc'

section euler
open Polynomial
open scoped Pointwise

theorem aeval_derivative_mul_integral_mem_adjoin {R₀ κ : Type} [CommRing R₀] [IsDomain R₀] [IsIntegrallyClosed R₀] [Field κ]
    [Algebra R₀ κ] (hinj : Function.Injective (algebraMap R₀ κ)) (θ : κ) (G : R₀[X]) (hG : G.Monic)
    (hGRoot : aeval θ G = 0) (hG' : aeval θ (derivative G) ≠ 0)
    (hgen : ∀ y : κ, ∃ u ∈ Algebra.adjoin R₀ {θ}, ∃ v ∈ Algebra.adjoin R₀ {θ}, v ≠ 0 ∧ y * v = u)
    (b : κ) (hb : IsIntegral R₀ b) : aeval θ (derivative G) * b ∈ Algebra.adjoin R₀ {θ} := by
  have : FaithfulSMul R₀ κ := (faithfulSMul_iff_algebraMap_injective R₀ κ).2 hinj
  letI : Algebra (FractionRing R₀) κ := FractionRing.liftAlgebra R₀ κ
  haveI : IsScalarTower R₀ (FractionRing R₀) κ := FractionRing.isScalarTower_liftAlgebra R₀ κ
  have hθ : IsIntegral R₀ θ := ⟨G, hG, hGRoot⟩
  obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd hθ hGRoot
  have hMinpolyAeval : aeval θ (minpoly R₀ θ) = 0 := minpoly.aeval R₀ θ
  have hDerivFactor : aeval θ (derivative G) = aeval θ (derivative (minpoly R₀ θ)) * aeval θ H := by
    rw [hH, derivative_mul, map_add, map_mul, map_mul, hMinpolyAeval, zero_mul, add_zero]
  have hM' : aeval θ (derivative (minpoly R₀ θ)) ≠ 0 := by
    intro h; apply hG'; rw [hDerivFactor, h, zero_mul]
  have hDerivMinpolyEq : aeval θ (derivative (minpoly (FractionRing R₀) θ)) = aeval θ (derivative (minpoly R₀ θ)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing R₀) hθ, derivative_map,
      aeval_map_algebraMap]
  have hIntegralFrac : IsIntegral (FractionRing R₀) θ := hθ.tower_top
  have htop : Algebra.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIntegralFrac.isAlgebraic, eq_top_iff]
    intro y _
    obtain ⟨u, hu, v, hv, hNz, hyv⟩ := hgen y
    have hle : Algebra.adjoin R₀ {θ} ≤
        (IntermediateField.adjoin (FractionRing R₀) {θ}).toSubalgebra.restrictScalars R₀ := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact IntermediateField.mem_adjoin_simple_self (FractionRing R₀) θ
    have hy : y = u * v⁻¹ := by rw [← hyv, mul_assoc, mul_inv_cancel₀ hNz, mul_one]
    rw [hy]
    exact (IntermediateField.adjoin (FractionRing R₀) {θ}).mul_mem (hle hu)
      ((IntermediateField.adjoin (FractionRing R₀) {θ}).inv_mem (hle hv))
  have hAdjoinTop12 : IntermediateField.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIntegralFrac.isAlgebraic,
      htop, IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (FractionRing R₀) κ := by
    have h1 := IntermediateField.adjoin.finiteDimensional hIntegralFrac
    rw [hAdjoinTop12] at h1
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hSeparable3 : IsSeparable (FractionRing R₀) θ := by
    apply (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hIntegralFrac)).2
    intro h0
    apply hM'
    rw [← hDerivMinpolyEq, h0, map_zero]
  haveI : Algebra.IsSeparable (FractionRing R₀) κ := by
    haveI h2 := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (FractionRing R₀) κ).2 hSeparable3
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin (FractionRing R₀) {θ} := by rw [hAdjoinTop12]; trivial
    have h3 := Algebra.IsSeparable.isSeparable (FractionRing R₀) (⟨y, hy⟩ : IntermediateField.adjoin (FractionRing R₀) {θ})
    unfold IsSeparable at h3 ⊢
    rwa [IntermediateField.minpoly_eq] at h3
  have key := traceForm_dualSubmodule_adjoin R₀ (FractionRing R₀) htop hθ
  have hDualMem : b ∈ (Algebra.traceForm (FractionRing R₀) κ).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin R₀ {θ})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hint : IsIntegral R₀ (b * a) := hb.mul (adjoin_le_integralClosure hθ ha)
    have hTraceIntegral := Algebra.isIntegral_trace (L := FractionRing R₀) hint
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 hTraceIntegral
    rw [Submodule.mem_one]
    exact ⟨c, by rw [hc, Algebra.traceForm_apply]⟩
  rw [key] at hDualMem
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hDualMem
  have e : aeval θ (derivative G) *
      ((aeval θ (derivative (minpoly (FractionRing R₀) θ)))⁻¹ • a) = aeval θ H * a := by
    rw [hDerivMinpolyEq, smul_eq_mul, hDerivFactor]
    field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton R₀ θ) ha

end euler

end PureShimura2.ModPFrobenius
