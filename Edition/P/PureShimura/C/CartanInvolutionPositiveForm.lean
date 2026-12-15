/- Reading edition
Shows the form twisted by a Cartan involution is a symmetric positive definite inner
product, derives eigenvalue negation and orthogonality, and studies a cone of nilpotent
elements with positivity estimates.
-/

import P.PureShimura.C.CommutingSl2Families

set_option autoImplicit false

noncomputable section
namespace PureShimura2.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure IsZeroWeightSupported (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : Prop where
  tr : ∀ x y, κ x y = LinearMap.trace ℝ G (ad x * ad y)
  sq : ∀ x, θ (θ x) = x
  lie : ∀ x y, θ ⁅x, y⁆ = ⁅θ x, θ y⁆
  iso : ∀ x y, κ (θ x) y = κ x (θ y)
  pos : ∀ x, x ≠ 0 → κ x (θ x) < 0
def cartanInnerProduct (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : G →ₗ[ℝ] G →ₗ[ℝ] ℝ := -κ.compl₂ θ

namespace IsZeroWeightSupported
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem mk_eq_of_eventuallyEq (x y : G) : cartanInnerProduct κ θ x y = -κ x (θ y) := rfl
variable (C : IsZeroWeightSupported κ θ)
include C
theorem symm (x y : G) : κ x y = κ y x := by rw [C.tr, C.tr, LinearMap.trace_mul_comm]
theorem inv2 (a x y : G) : κ ⁅a, x⁆ y = -κ x ⁅a, y⁆ := by
  rw [C.tr, C.tr]
  exact LieModule.traceForm_apply_lie_apply' ℝ G G a x y
theorem cartanForm_symm (x y : G) : cartanInnerProduct κ θ x y = cartanInnerProduct κ θ y x := by rw [mk_eq_of_eventuallyEq, mk_eq_of_eventuallyEq, C.symm, C.iso]
theorem cartanForm_theta_invariant (x y : G) : cartanInnerProduct κ θ (θ x) (θ y) = cartanInnerProduct κ θ x y := by rw [mk_eq_of_eventuallyEq, mk_eq_of_eventuallyEq, C.iso, C.sq]
theorem adjoint_lie (a x y : G) : cartanInnerProduct κ θ ⁅a, x⁆ y = -cartanInnerProduct κ θ x ⁅θ a, y⁆ := by rw [mk_eq_of_eventuallyEq, mk_eq_of_eventuallyEq, C.inv2, C.lie, C.sq]
theorem cartanForm_pos {x : G} (h : x ≠ 0) : 0 < cartanInnerProduct κ θ x x := neg_pos.2 (C.pos x h)
theorem nonneg8 (x : G) : 0 ≤ cartanInnerProduct κ θ x x := (eq_or_ne x 0).elim (fun e => by simp [e]) fun h => (C.cartanForm_pos h).le
theorem eq_zero_of_self_eq_zero {x : G} (h : cartanInnerProduct κ θ x x = 0) : x = 0 := by_contra fun n => (C.cartanForm_pos n).ne' h
theorem degreeBlock (x y : G) : cartanInnerProduct κ θ x y ^ 2 ≤ cartanInnerProduct κ θ x x * cartanInnerProduct κ θ y y := by
  have := discrim_le_zero (a := cartanInnerProduct κ θ x x) (b := 2 * cartanInnerProduct κ θ x y) (c := cartanInnerProduct κ θ y y) fun t => by
    have := C.nonneg8 (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, C.cartanForm_symm y x] at this
    linarith
  rw [discrim] at this
  linarith
theorem theta_eigen_neg {h x : G} {c : ℝ} (p : θ h = -h) (e : ⁅h, x⁆ = c • x) : ⁅h, θ x⁆ = -c • θ x := by
  have := congrArg θ e
  rw [C.lie, p, neg_lie, map_smul] at this
  rw [neg_smul, ← this, neg_neg]
theorem orthogonal_of_distinct_eigen {h x y : G} {a b : ℝ} (p : θ h = -h) (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) (n : a ≠ b) :
    cartanInnerProduct κ θ x y = 0 := by
  have := C.adjoint_lie h x y
  simp only [p, hx, hy, neg_lie, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul, neg_neg] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n
theorem cartanForm_coroot_nonneg {e u : G} (h : ⁅e, u⁆ = 0) : 0 ≤ cartanInnerProduct κ θ ⁅(-4 : ℝ) • ⁅e, θ e⁆, u⁆ u := by
  rw [smul_lie, lie_lie, h, lie_zero, sub_zero, map_smul, LinearMap.smul_apply, C.adjoint_lie, smul_eq_mul]
  linarith [C.nonneg8 ⁅θ e, u⁆]

@[reducible] def normalize_with_positions : InnerProductSpace.Core ℝ G where
  inner x y := cartanInnerProduct κ θ x y
  conj_inner_symm x y := C.cartanForm_symm y x
  re_inner_nonneg := C.nonneg8
  add_left x y z := by simp
  smul_left x y r := by simp
  definite _ := C.eq_zero_of_self_eq_zero

variable [FiniteDimensional ℝ G]
theorem isDiagonalizable {h : G} (p : θ h = -h) : IsDiagonalizable h := by
  letI := C.normalize_with_positions.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.normalize_with_positions.toCore
  exact orthogonal_eq_bot_iff.1 (LinearMap.IsSymmetric.orthogonalComplement_iSup_eigenspaces_eq_bot (T := ad h)
    fun x y => (C.adjoint_lie h x y).trans (by rw [p, neg_lie, map_neg, neg_neg]; rfl))

theorem proj (S : Submodule ℝ G) (x : G) : ∃ r ∈ S, ∀ u ∈ S, cartanInnerProduct κ θ u (x - r) = 0 := by
  letI := C.normalize_with_positions.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.normalize_with_positions.toCore
  obtain ⟨r, a, z, b, rfl⟩ := S.exists_add_mem_mem_orthogonal x
  exact ⟨r, a, fun u h => by rw [add_sub_cancel_left]; exact b u h⟩

theorem weightedProductSum (x y : G) : cartanInnerProduct κ θ ⁅x, y⁆ ⁅x, y⁆ ≤ cartanInnerProduct κ θ x x * cartanInnerProduct κ θ y y := by
  letI := C.normalize_with_positions.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.normalize_with_positions.toCore
  let b := stdOrthonormalBasis ℝ G
  have e : cartanInnerProduct κ θ x x = ∑ i, inner ℝ ⁅θ x, b i⁆ ⁅θ x, b i⁆ := by
    rw [mk_eq_of_eventuallyEq, C.tr, LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.cartanForm_symm _ _).trans (C.adjoint_lie _ _ _))
  rw [e, Finset.sum_mul]
  refine (b.sum_inner_mul_inner ⁅x, y⁆ ⁅x, y⁆).ge.trans (Finset.sum_le_sum fun i _ => ?_)
  have := C.degreeBlock y ⁅θ x, b i⁆
  show cartanInnerProduct κ θ _ _ * cartanInnerProduct κ θ _ _ ≤ cartanInnerProduct κ θ _ _ * _
  rw [C.cartanForm_symm (b i), C.adjoint_lie]
  linarith
end IsZeroWeightSupported

theorem le_of_nonzero_eigen_mem [FiniteDimensional ℝ G] {h : G} {S P : Submodule ℝ G} (d : IsDiagonalizable h) (s : IsAdInvariant h S)
    (H : ∀ (c : ℝ), ∀ x ∈ S, x ≠ 0 → ⁅h, x⁆ = c • x → x ∈ P) : S ≤ P := le_of_eigen_mem d s fun c x a b => by
  by_cases n : x = 0
  exacts [n ▸ P.zero_mem, H c x a n b]

theorem residue_zero_iff_exists_nsmul {w a b c : G} (ha : ⁅w, a⁆ = (2 : ℝ) • a) (hb : ⁅w, b⁆ = (-2 : ℝ) • b) (hc : ⁅w, c⁆ = 0)
    (h : a + b + c = 0) : a = 0 ∧ c = 0 := by
  have h1 := congrArg (⁅w, ·⁆) h
  have h2 := congrArg (⁅w, ·⁆) h1
  simp only [lie_add, ha, hb, hc, lie_zero, lie_smul] at h1 h2
  exact ⟨by linear_combination (norm := module) (1 / 4 : ℝ) • h1 + (1 / 8 : ℝ) • h2,
    by linear_combination (norm := module) h - (1 / 4 : ℝ) • h2⟩

structure Or (θ : G →ₗ[ℝ] G) (y : G) {r : ℕ} (e : Fin r → G) : Prop where
  hIdem4 : ∀ i j, ⁅e i, e j⁆ = 0
  hBracketEF : ∀ i j, i ≠ j → ⁅e i, θ (e j)⁆ = 0
  combined_hypotheses : ∀ i, ⁅y - ∑ j, (e j + θ (e j)), e i⁆ = 0
  he : ∀ i, ⁅logHeight2 e (θ ∘ e) i, e i⁆ = (2 : ℝ) • e i
structure IsCartanDecompositionPoint (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) (p : ∀ r, (Fin r → G) → Prop) : Prop extends IsZeroWeightSupported κ θ where
  fix : θ y = y
  lieCenter : ∀ v, θ v = v → ⁅y, v⁆ = 0
  spec : ∀ H, θ H = -H → ∃ (r : ℕ) (e : Fin r → G) (l : Fin r → ℝ), StrictAnti l ∧ (∀ i, 0 < l i ∧ e i ≠ 0) ∧ p r e ∧
    Or θ y e ∧ H = Frame2.weightedProductSum e (θ ∘ e) l
structure IsSplitGadget (θ : G →ₗ[ℝ] G) (y E w : G) : Prop where
  eq : w = (-4 : ℝ) • ⁅E, θ E⁆
  top : ⁅w, E⁆ = (2 : ℝ) • E
  mid : ⁅w, y - (E + θ E)⁆ = 0
  hundred_le_lam : ∀ (c : ℝ) (x : G), 2 < |c| → ⁅w, x⁆ = c • x → x = 0

section
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y E w N : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ} {e : Fin r → G}

theorem Or.coroot_lie_e_eq_ite (O : Or θ y e) (i j : Fin r) : ⁅logHeight2 e (θ ∘ e) i, e j⁆ = (if i = j then (2 : ℝ) else 0) • e j := by
  split_ifs with n
  · exact n ▸ O.he i
  · rw [zero_smul]
    exact coroot_lie_eq_zero_of_commute (O.hIdem4 i j) (by rw [← lie_skew, Function.comp_apply, O.hBracketEF j i (Ne.symm n), neg_zero])
theorem Or.hse (O : Or θ y e) (l : Fin r → ℝ) (j : Fin r) : ⁅Frame2.weightedProductSum e (θ ∘ e) l, e j⁆ = (2 * l j) • e j := by
  simpa [mul_comm] using Frame2.lie_weightedCoroot_eigen (fun i => O.coroot_lie_e_eq_ite i j) l
theorem Or.smul_lie_theta_sum (O : Or θ y e) (s : Finset (Fin r)) (a b : Fin r → ℝ) :
    (-4 : ℝ) • ⁅∑ i ∈ s, a i • e i, θ (∑ i ∈ s, b i • e i)⁆ = ∑ i ∈ s, (a i * b i) • logHeight2 e (θ ∘ e) i := by
  rw [sum_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum, lie_sum, Finset.sum_eq_single_of_mem i hi fun j _ n => by simp [O.hBracketEF i j n.symm]]
  simp only [map_smul, smul_lie, lie_smul, logHeight2, Function.comp_apply]
  module
theorem Or.projective_height_properties (P : IsCartanDecompositionPoint κ θ y p) (O : Or θ y e) (i : Fin r) : ⁅logHeight2 e (θ ∘ e) i, y - ∑ j, (e j + θ (e j))⁆ = 0 := by
  have := congrArg θ (O.combined_hypotheses i)
  simp only [P.lie, map_sub, map_sum, map_add, P.fix, P.sq, map_zero, add_comm (θ _)] at this
  exact coroot_lie_eq_zero_of_commute (by rw [← lie_skew, O.combined_hypotheses, neg_zero]) (by rw [← lie_skew, Function.comp_apply, this, neg_zero])

def twistBracket (y N : G) : G := (2 : ℝ) • ⁅N, y⁆
def ArithmeticComputability (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y w : G) (c : ℝ) : Set G :=
  {N | N ∈ ev w 2 ∧ ∀ u ∈ ev w 2, c * cartanInnerProduct κ θ u u ≤ cartanInnerProduct κ θ ⁅twistBracket y N, u⁆ u}
def doubleBracketSet (U : Submodule ℝ G) : Set G := {N | ∀ u ∈ U, ∃ v, u = ⁅N, ⁅N, v⁆⁆}

theorem IsSplitGadget.exists_fourth_roots (T : IsSplitGadget θ y E w) {u v : G} (a : u ∈ ev w 2) (b : v ∈ ev w 2) : ⁅u, v⁆ = 0 :=
  T.hundred_le_lam _ _ (by norm_num) (lie_eigen_add (mem_realSpan_adjoin.1 a) (mem_realSpan_adjoin.1 b))

variable (P : IsCartanDecompositionPoint κ θ y p) (T : IsSplitGadget θ y E w)
include P T
theorem IsSplitGadget.neg2 : θ w = -w := by rw [T.eq, map_smul, P.lie, P.sq, ← lie_skew, smul_neg]

theorem IsSplitGadget.lie_sub_eq_zero (h : N ∈ ev w 2) : ⁅N, y - (E + θ E)⁆ = 0 ∧ ⁅N, y⁆ = ⁅N, θ E⁆ := by
  have n := T.neg2 P
  have a := P.lieCenter (N + θ N) (by rw [map_add, P.sq, add_comm])
  have b := T.exists_fourth_roots (mem_realSpan_adjoin.2 T.top) h
  have b' := congrArg θ b
  rw [P.lie, map_zero] at b'
  have m := T.mid.trans (zero_smul ℝ (y - (E + θ E))).symm
  have k := (residue_zero_iff_exists_nsmul (w := w) (a := ⁅y - (E + θ E), N⁆) (b := ⁅y - (E + θ E), θ N⁆) (c := ⁅E, θ N⁆ + ⁅θ E, N⁆)
    (by simpa only [zero_add] using lie_eigen_add m (mem_realSpan_adjoin.1 h))
    (by simpa only [zero_add] using lie_eigen_add m (P.theta_eigen_neg n (mem_realSpan_adjoin.1 h)))
    (by rw [lie_add, lie_eigen_add T.top (P.theta_eigen_neg n (mem_realSpan_adjoin.1 h)), lie_eigen_add (P.theta_eigen_neg n T.top) (mem_realSpan_adjoin.1 h)]; simp) (by
      simp only [sub_lie, add_lie, lie_add, b, b'] at a ⊢
      linear_combination (norm := module) a)).1
  rw [← lie_skew, neg_eq_zero] at k
  refine ⟨k, ?_⟩
  rwa [lie_sub, lie_add, T.exists_fourth_roots h (mem_realSpan_adjoin.2 T.top), zero_add, sub_eq_zero] at k

theorem IsSplitGadget.twisted_properties (h : N ∈ ev w 2) : θ (twistBracket y N) = -twistBracket y N ∧ ⁅twistBracket y N, E⁆ = -N ∧ ⁅twistBracket y N, y - (E + θ E)⁆ = 0 ∧
    ⁅w, twistBracket y N⁆ = 0 := by
  obtain ⟨a, b⟩ := T.lie_sub_eq_zero P h
  have c := congrArg θ (T.lie_sub_eq_zero P (mem_realSpan_adjoin.2 T.top)).1
  rw [P.lie, map_sub, map_add, P.fix, P.sq, add_comm, map_zero] at c
  have d := P.lieCenter (N + θ N) (by rw [map_add, P.sq, add_comm])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lie_skew, neg_eq_zero, add_lie] at d
    rw [twistBracket, map_smul, P.lie, P.fix, eq_neg_of_add_eq_zero_right d, smul_neg]
  · have := mem_realSpan_adjoin.1 h
    rw [T.eq, smul_lie, ← lie_skew, ← lie_skew E, lie_neg] at this
    rw [twistBracket, b, smul_lie, lie_lie, T.exists_fourth_roots h (mem_realSpan_adjoin.2 T.top), lie_zero]
    linear_combination (norm := module) (-1 / 2 : ℝ) • this
  · rw [twistBracket, b, smul_lie, lie_lie, a, c]
    simp
  · rw [twistBracket, b, lie_smul, lie_eigen_add (mem_realSpan_adjoin.1 h) (P.theta_eigen_neg (T.neg2 P) T.top)]
    simp

theorem IsSplitGadget.scaleParameter : (-2 : ℝ) • E ∈ ArithmeticComputability κ θ y w 2 := ⟨smul_mem _ _ (mem_realSpan_adjoin.2 T.top), fun u hu => by
  have : twistBracket y ((-2 : ℝ) • E) = w := by
    rw [twistBracket, smul_lie, (T.lie_sub_eq_zero P (mem_realSpan_adjoin.2 T.top)).2, T.eq]
    module
  rw [this]
  simp [mem_realSpan_adjoin.1 hu]⟩

variable [FiniteDimensional ℝ G]
theorem IsSplitGadget.split {c : ℝ} (c0 : 0 ≤ c) (h : N ∈ ArithmeticComputability κ θ y w c) : ∃ (r : ℕ) (e : Fin r → G) (t : Fin r → ℝ), p r e ∧ Or θ y e ∧
    (∀ k, c ≤ 2 * (t k - 1) ∧ e k ≠ 0 ∧ e k ∈ ev w 2) ∧ E = ∑ k, e k ∧ N = ∑ k, (-2 * (t k - 1)) • e k ∧
    w = ∑ k, logHeight2 e (θ ∘ e) k ∧ twistBracket y N = ∑ k, (t k - 1) • logHeight2 e (θ ∘ e) k ∧
    cartanInnerProduct κ θ (∑ k, (t k)⁻¹ • e k) (∑ k, (t k)⁻¹ • e k) ≤ cartanInnerProduct κ θ E E := by
  obtain ⟨a1, a2, a3, hMulLeftLe⟩ := T.twisted_properties P h.1
  have n : θ (w + twistBracket y N) = -(w + twistBracket y N) := by rw [map_add, T.neg2 P, a1, neg_add]
  obtain ⟨r, e, t, -, t0, hTPos, O, hH⟩ := P.spec _ n
  have lo : ∀ u ∈ ev w 2, (2 + c) * cartanInnerProduct κ θ u u ≤ cartanInnerProduct κ θ ⁅w + twistBracket y N, u⁆ u := fun u hu => by
    simpa [mem_realSpan_adjoin.1 hu, add_mul] using h.2 u hu
  have lo' : ∀ u ∈ ev w 2, u ≠ 0 → ∀ s : ℝ, ⁅w + twistBracket y N, u⁆ = s • u → 2 + c ≤ s := fun u hu u0 s b =>
    le_of_mul_le_mul_right (by simpa [b, -add_lie] using lo u hu) (P.cartanForm_pos u0)
  have hBracketE : ∀ k, ⁅w + twistBracket y N, e k⁆ = (2 * t k) • e k := fun k => hH ▸ O.hse t k
  have e1 : E = ∑ k, e k := by
    let S := ⨆ s : {s : ℝ // 0 < s}, ev (w + twistBracket y N) s
    have d1 : E - ∑ k, e k ∈ S := sub_mem (le_of_nonzero_eigen_mem (S := ev w 2) (P := S) (P.isDiagonalizable n)
      (isStable_eigenspace_of_commute (by rw [lie_add, lie_self, hMulLeftLe, add_zero]) 2) (fun s x a x0 b => mem_iSup_of_mem
        ⟨s, by linarith [lo' x a x0 s b]⟩ (mem_realSpan_adjoin.2 b)) (mem_realSpan_adjoin.2 T.top))
      (sum_mem fun k _ => mem_iSup_of_mem ⟨2 * t k, by linarith [(t0 k).1]⟩ (mem_realSpan_adjoin.2 (hBracketE k)))
    have hKerLe : ∀ (x : G) (s : ℝ), s ≤ 0 → ⁅w + twistBracket y N, x⁆ = s • x → S ≤ LinearMap.ker (cartanInnerProduct κ θ x) := fun x s a b =>
      iSup_le fun s' z hz => P.orthogonal_of_distinct_eigen n b (mem_realSpan_adjoin.1 hz) (a.trans_lt s'.2).ne
    have hSLeKer : S ≤ LinearMap.ker ((cartanInnerProduct κ θ (E - ∑ k, e k)).comp θ) := iSup_le fun s z hz =>
      (P.cartanForm_symm _ _).trans (hKerLe _ _ (neg_nonpos.2 s.2.le) (P.theta_eigen_neg n (mem_realSpan_adjoin.1 hz)) d1)
    have hKappaZero : cartanInnerProduct κ θ _ _ = 0 := hKerLe ((y - ∑ j, (e j + θ (e j))) - (y - (E + θ E))) 0 le_rfl (by
      rw [lie_sub, add_lie _ _ (y - (E + θ E)), T.mid, a3, hH, Frame2.lie_weightedCoroot_eigen (m := 0) (by simpa [-lie_sub] using O.projective_height_properties P)]
      simp) d1
    have hKappaThetaZero : cartanInnerProduct κ θ _ (θ _) = 0 := hSLeKer d1
    rw [show y - ∑ j, (e j + θ (e j)) - (y - (E + θ E)) = (E - ∑ k, e k) + θ (E - ∑ k, e k) by
      rw [Finset.sum_add_distrib, map_sub, map_sum]; abel, map_add, LinearMap.add_apply, P.cartanForm_symm (θ _), hKappaThetaZero,
      add_zero] at hKappaZero
    exact sub_eq_zero.1 (P.eq_zero_of_self_eq_zero hKappaZero)
  have e2 : w = ∑ k, logHeight2 e (θ ∘ e) k := by simpa [-map_sum, ← e1, T.eq] using O.smul_lie_theta_sum Finset.univ 1 1
  have hEMemEv : ∀ k, e k ∈ ev w 2 := fun k => mem_realSpan_adjoin.2 (by simpa [e2, Frame2.weightedProductSum] using O.hse 1 k)
  have hBracketSum : ∀ a : Fin r → ℝ, ⁅w + twistBracket y N, ∑ k, a k • e k⁆ = ∑ k, (a k * (2 * t k)) • e k := fun a => by
    simp only [lie_sum, lie_smul, hBracketE, smul_smul]
  refine ⟨r, e, t, hTPos, O, fun k => ⟨by linarith [lo' _ (hEMemEv k) (t0 k).2 _ (hBracketE k)], (t0 k).2, hEMemEv k⟩, e1, ?_, e2, ?_, ?_⟩
  · have := hBracketSum 1
    simp only [Pi.one_apply, one_smul, one_mul, ← e1, add_lie, T.top, a2] at this
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, neg_mul, neg_smul, Finset.sum_neg_distrib, ← this, mul_one,
      ← Finset.smul_sum, ← e1]
    module
  · simp only [sub_smul, Finset.sum_sub_distrib, one_smul, ← e2]
    exact eq_sub_of_add_eq' hH
  · have k := lo (∑ k, (t k)⁻¹ • e k) (sum_mem fun k _ => smul_mem _ _ (hEMemEv k))
    rw [hBracketSum] at k
    simp only [mul_left_comm _ (2 : ℝ), fun k => inv_mul_cancel₀ (t0 k).1.ne', mul_one] at k
    rw [← Finset.smul_sum, ← e1, map_smul, LinearMap.smul_apply, smul_eq_mul] at k
    generalize ∑ k, (t k)⁻¹ • e k = v at k ⊢
    have := P.nonneg8 (E - v)
    simp only [map_sub, LinearMap.sub_apply, P.cartanForm_symm v E] at this
    nlinarith [P.nonneg8 v, P.degreeBlock E v, P.nonneg8 E]

theorem IsSplitGadget.mem_doubleBracketSet {c : ℝ} (c0 : 0 < c) (h : N ∈ ArithmeticComputability κ θ y w c) : N ∈ doubleBracketSet (ev w 2) := fun u hu => by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, -⟩ := T.split P c0.le h
  have k := O.smul_lie_theta_sum Finset.univ (fun k => -2 * (t k - 1)) fun k => (-2 * (t k - 1))⁻¹
  rw [← a2] at k
  simp only [fun k => mul_inv_cancel₀ (by linarith [(a1 k).1] : -2 * (t k - 1) < 0).ne, one_smul, ← a3] at k
  have m := P.theta_eigen_neg (T.neg2 P) (x := ∑ k, (-2 * (t k - 1))⁻¹ • e k) (mem_realSpan_adjoin.1 (sum_mem fun k _ =>
    smul_mem _ _ (a1 k).2.2))
  generalize θ (∑ k, (-2 * (t k - 1))⁻¹ • e k) = F at k m
  have hUEv := mem_realSpan_adjoin.1 hu
  have k2 := lie_eigen_add m hUEv
  rw [← k, smul_lie, lie_lie] at hUEv k2
  rw [T.exists_fourth_roots h.1 hu, lie_zero, sub_zero] at hUEv
  have hNFu : ⁅N, ⁅F, u⁆⁆ = (-1 / 2 : ℝ) • u := by linear_combination (norm := module) (-1 / 4 : ℝ) • hUEv
  rw [hNFu, lie_smul] at k2
  have hNFFu : ⁅N, ⁅F, ⁅F, u⁆⁆⁆ = (-1 / 2 : ℝ) • ⁅F, u⁆ := by linear_combination (norm := module) (-1 / 4 : ℝ) • k2
  refine ⟨(4 : ℝ) • ⁅F, ⁅F, u⁆⁆, ?_⟩
  rw [lie_smul, hNFFu, lie_smul, lie_smul, hNFu]
  module

theorem IsSplitGadget.tripleUltrafilter (h : N ∈ ArithmeticComputability κ θ y w 0) (j : N ∈ doubleBracketSet (ev w 2)) : ∃ c, 0 < c ∧ N ∈ ArithmeticComputability κ θ y w c := by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, hMulLeftLe, -⟩ := T.split P le_rfl h
  obtain ⟨c, c0, hc⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (1 : ℝ)) (y := t) fun k =>
    lt_of_le_of_ne (by linarith [(a1 k).1]) fun q => (a1 k).2.1 (P.eq_zero_of_self_eq_zero (by
      obtain ⟨v, hV⟩ := j _ (a1 k).2.2
      have : ⁅N, θ (e k)⁆ = 0 := by
        rw [a2, sum_lie]
        exact Finset.sum_eq_zero fun i _ => (eq_or_ne i k).elim (fun z => by simp [z, ← q]) fun z => by simp [O.hBracketEF i k z]
      rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq]
      nth_rw 1 [hV]
      rw [P.inv2, this, map_zero, neg_neg]))
  refine ⟨2 * c, by positivity, h.1, fun u hu => ?_⟩
  have k : 2 * cartanInnerProduct κ θ u u = cartanInnerProduct κ θ ⁅w, u⁆ u := by simp [mem_realSpan_adjoin.1 hu]
  have k2 := fun i => P.cartanForm_coroot_nonneg (T.exists_fourth_roots (a1 i).2.2 hu)
  rw [mul_right_comm, k, hMulLeftLe, a3]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, Finset.sum_mul, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith [hc i]) (k2 i))

theorem IsSplitGadget.up {E' w' : G} (T' : IsSplitGadget θ y E' w') (le : ev w 2 ≤ ev w' 2) (h : N ∈ ArithmeticComputability κ θ y w 0) : N ∈ ArithmeticComputability κ θ y w' 0 := by
  obtain ⟨r, e, t, -, O, a1, -, -, -, hMulLeftLe, -⟩ := T.split P le_rfl h
  refine ⟨le h.1, fun u hu => ?_⟩
  rw [zero_mul, hMulLeftLe]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(a1 i).1]) (P.cartanForm_coroot_nonneg (T'.exists_fourth_roots (le (a1 i).2.2) hu))

omit T in
theorem mem_cone_half_of_close {c : ℝ} (c0 : 0 < c) (h : N ∈ ArithmeticComputability κ θ y w c) {N' : G} (m : N' ∈ ev w 2)
    (d : 16 * (cartanInnerProduct κ θ (N' - N) (N' - N) * cartanInnerProduct κ θ y y) < c ^ 2) : N' ∈ ArithmeticComputability κ θ y w (c / 2) := ⟨m, fun u hu => by
  have a := h.2 u hu
  have e : cartanInnerProduct κ θ ⁅twistBracket y N', u⁆ u = cartanInnerProduct κ θ ⁅twistBracket y N, u⁆ u + 2 * cartanInnerProduct κ θ ⁅⁅N' - N, y⁆, u⁆ u := by
    simp only [twistBracket, smul_lie, sub_lie, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    ring
  have u0 := P.nonneg8 u
  have b := (P.degreeBlock ⁅⁅N' - N, y⁆, u⁆ u).trans (mul_le_mul_of_nonneg_right ((P.weightedProductSum _ _).trans
    (mul_le_mul_of_nonneg_right (P.weightedProductSum _ _) u0)) u0)
  have := abs_le_of_sq_le_sq' (b.trans (show _ ≤ (c / 4 * cartanInnerProduct κ θ u u) ^ 2 by nlinarith [mul_nonneg u0 u0])) (by positivity)
  linarith [this.1]⟩
end

end PureShimura2.N.A
