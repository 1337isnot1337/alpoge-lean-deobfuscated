/- Reading edition
Shows tensor domination yields rational restrictions of tensor powers with subexponential
size, extends valuations to mixtures over auxiliary points, and proves convexity of
valuations along geodesic midpoints.
-/

module

public import P.Auxiliary.V.ValuationDistanceComparisonInequalitiesPart2
import P.Auxiliary.D.DiagonalRestrictionAsymptotics
import P.Auxiliary.F.FirstMomentValuationExtensionPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem RatRestricts.eventually_restricts_tensorPow [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      RatRestricts (scale2 n S) (tensor2 (diagonalIndicator (A := Fin J) univ) (scale2 n T)) := by
  exact FirstMomentExtension.eventually_restricts_exp_bound h0 h hη

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem exists_mixture_extension {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.comap2 Sum.inl = F ∧
      ∀ x : LabeledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap2 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with _ | _
  · exact FirstMomentExtension.exists_firstMoment_extension_empty F σ hw1
  · exact FirstMomentExtension.exists_firstMoment_extension_nonempty F σ hw hw1

theorem isBetweenAt_of_affine (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧
      F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (mkLabeled T m) ≤ (1 - r) * F.val (mkLabeled T y) + r * F.val (mkLabeled T y') := by
  obtain ⟨G, hGProperty, hG⟩ := F.exists_mixture_extension (Z := V) (fun b => cond b r (1 - r))
    (Bool.forall_bool.mpr ⟨sub_nonneg.mpr hr.2, hr.1⟩) (by simp) fun b => cond b y' y
  have hi : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hGProperty]; simp
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := hG (mkLabeled (diagonalIndicator (A := Bool) (univ : Finset (Fin 2))) ![a, b])
    simp only [Fintype.sum_bool, cond_true, cond_false] at this
    rw [← comap_d, ← comap_d]
    simp only [d, g, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right this (Real.log_nonneg one_le_two)
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h1 := hd (.inl (y v)) (.inr v)
    have h2 := hd (.inr v) (.inl (y' v))
    have h3 := G.d_triangle (.inl (y v)) (.inr v) (.inl (y' v))
    simp only [Sum.elim_inl, Sum.elim_inr, id, F.d_self, mul_zero, add_zero, zero_add, hi]
      at h1 h2 h3
    have c := G.dist_sq_le_of_segment (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr
      (by rw [hi]; linarith) (by rw [hi]; linarith) (.inl (m v))
    rw [hi, hi, hi, F.d_comm (y' v), (h v).1, (h v).2] at c
    have c0 : G.d (.inr v) (.inl (m v)) ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm c0 (sq_nonneg _))
  have hm := G.val_le_move_all T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  simp only [Function.comp_apply, hz, mul_zero, sum_const_zero, add_zero] at hm
  have hb := hG (mkLabeled T Sum.inr)
  simp only [Fintype.sum_bool, cond_true, cond_false, comap_val, Sum.elim_comp_inr] at hb
  have e : F.val (mkLabeled T m) = G.val (mkLabeled T (Sum.inl ∘ m)) := by rw [← hGProperty]; rfl
  linarith

end TensorValuation

end AuxiliaryTheory
