/- Reading edition
Establishes basic properties of iterated directional derivatives along an analytic frame,
including concatenation, analyticity, linearity, Leibniz and chain rules, and recursive
characterizations of uniform derivative bounds.
-/

import P.PureShimura.A.AnalyticAlgebraicAuxiliaryStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.wittDen
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : smallCols s → Fin s → smallCols s} {p : smallCols s} {f g : smallCols s → ℂ}

theorem map_mem2 (l l' : List (Fin s)) (f : smallCols s → ℂ) : saturation5 A (l ++ l') f = saturation5 A l (saturation5 A l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun g p => fderiv ℂ g p (A p a)) ih
theorem hLiftCongr (h : f =ᶠ[𝓝 p] g) (l : List (Fin s)) : saturation5 A l f =ᶠ[𝓝 p] saturation5 A l g := by
  induction l with
  | nil => exact h
  | cons a l ih => exact (ih.fderiv (𝕜 := ℂ)).mono fun x e => DFunLike.congr_fun e _
theorem hAnalytic2 (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (l : List (Fin s)) : AnalyticAt ℂ (saturation5 A l f) p := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih.fderiv.contDiffAt.clm_apply (n := ⊤) (analyticAt_pi_iff.1 hA a).contDiffAt).analyticAt
theorem eventually_differentiableAt2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : smallCols s → F} (hf : AnalyticAt ℂ f p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x := hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
theorem ratio_scalar_descends {ι : Type} (T : Finset ι) (c : ι → ℂ) {f : ι → smallCols s → ℂ} (hA : AnalyticAt ℂ A p) (hf : ∀ j ∈ T, AnalyticAt ℂ (f j) p)
    (l : List (Fin s)) : saturation5 A l (fun w => ∑ j ∈ T, c j * f j w) =ᶠ[𝓝 p] fun w => ∑ j ∈ T, c j * saturation5 A l (f j) w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ), (eventually_all_finset T).2 fun j m => eventually_differentiableAt2 (hAnalytic2 hA (hf j m) l)] with x e d
    refine (DFunLike.congr_fun e _).trans ?_
    rw [fderiv_fun_sum fun j m => (d j m).const_mul _, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j m => by rw [fderiv_const_mul (d j m)]; rfl
theorem add (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : List (Fin s)) :
    saturation5 A l (fun w => f w + g w) p = saturation5 A l f p + saturation5 A l g p := by
  simpa using (ratio_scalar_descends Finset.univ (fun _ => 1) (f := ![f, g]) hA (by simp [hf, hg]) l).self_of_nhds
theorem deriv_mul_eventuallyEq (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : Fin s) :
    saturation5 A [a] (fun w => f w * g w) =ᶠ[𝓝 p] fun w => saturation5 A [a] f w * g w + f w * saturation5 A [a] g w := by
  filter_upwards [eventually_differentiableAt2 hf, eventually_differentiableAt2 hg] with x d e
  show fderiv ℂ (fun w => f w * g w) x (A x a) = fderiv ℂ f x (A x a) * g x + f x * fderiv ℂ g x (A x a)
  rw [fderiv_fun_mul d e, add_comm, mul_comm]; rfl
theorem continuousLinearMap_apply_eq_sum (L : smallCols N →L[ℂ] ℂ) (v : smallCols N) : L v = ∑ j, L (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
theorem chain_of_normal {z : smallCols s → smallCols N} {F : smallCols N → ℂ} (hz : AnalyticAt ℂ z p) (hF : AnalyticAt ℂ F (z p)) (c : smallCols N) (a : Fin s) :
    saturation5 A [a] (fun w => F (z w)) =ᶠ[𝓝 p] fun w => ∑ j, saturation5 (standard_statement N) [j] F (z w) * saturation5 A [a] (fun w => z w j - c j) w := by
  filter_upwards [eventually_differentiableAt2 hz, hz.continuousAt.eventually (eventually_differentiableAt2 hF)] with x d e
  show fderiv ℂ (F ∘ z) x (A x a) = ∑ j, fderiv ℂ F (z x) (Pi.single j 1) * fderiv ℂ (fun w => z w j - c j) x (A x a)
  rw [fderiv_comp x e d, ContinuousLinearMap.comp_apply, continuousLinearMap_apply_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [fderiv_sub_const, fderiv_apply d]; rfl
theorem iteratedDeriv_perm_eventuallyEq (hf : AnalyticAt ℂ f p) {l l' : List (Fin s)} (h : l.Perm l') : saturation5 (standard_statement s) l f =ᶠ[𝓝 p] saturation5 (standard_statement s) l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact hLiftCongr ih [a]
  | swap a b l =>
    filter_upwards [(hAnalytic2 (A := standard_statement s) analyticAt_const hf l).eventually_analyticAt] with x e
    have k : ∀ a b, saturation5 (standard_statement s) (b :: a :: l) f x = fderiv ℂ (fderiv ℂ (saturation5 (standard_statement s) l f)) x (Pi.single b 1) (Pi.single a 1) :=
      fun a b => (DFunLike.congr_fun (fderiv_clm_apply e.fderiv.differentiableAt (differentiableAt_const (Pi.single a 1)))
        (Pi.single b 1)).trans (by simp)
    rw [k, k]
    exact e.contDiffAt.isSymmSndFDerivAt le_rfl _ _
  | trans _ _ a b => exact a.trans b
variable {x y : ℝ}
theorem deriv_bound_zero_iff : DerivBounded A 0 f p x ↔ ‖f p‖ ≤ x :=
  ⟨fun h => h [] le_rfl, fun h l e => by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 e)]; exact h⟩
theorem deriv_bound_succ_iff : DerivBounded A (i + 1) f p x ↔ ‖f p‖ ≤ x ∧ ∀ a, DerivBounded A i (saturation5 A [a] f) p x := by
  refine ⟨fun h => ⟨h [] (Nat.zero_le _), fun a l e => map_mem2 l [a] f ▸ h (l ++ [a]) (by simpa using e)⟩, fun h l e => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact h.1
  | append_singleton l a _ => rw [map_mem2]; exact h.2 a l (by simpa using e)
theorem deriv_bound_of_eventuallyEq (e : f =ᶠ[𝓝 p] g) (h : DerivBounded A i g p x) : DerivBounded A i f p x := fun l a => by rw [(hLiftCongr e l).self_of_nhds]; exact h l a
theorem deriv_bound_mul (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : DerivBounded A i f p x) (b : DerivBounded A i g p y) :
    DerivBounded A i (fun w => f w * g w) p (2 ^ i * (x * y)) := by
  have k : ‖f p * g p‖ ≤ x * y := norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [] (Nat.zero_le _))
  induction i generalizing f g with
  | zero => exact deriv_bound_zero_iff.2 (k.trans_eq (by simp))
  | succ i ih =>
    refine deriv_bound_succ_iff.2 ⟨k.trans (le_mul_of_one_le_left ((norm_nonneg _).trans k) (one_le_pow₀ one_le_two)),
      fun c => deriv_bound_of_eventuallyEq (deriv_mul_eventuallyEq hf hg c) fun l e => ?_⟩
    rw [add hA ((hAnalytic2 hA hf _).fun_mul hg) (hf.fun_mul (hAnalytic2 hA hg _)), pow_succ', mul_assoc, two_mul]
    exact norm_add_le_of_le (ih (hAnalytic2 hA hf _) hg ((deriv_bound_succ_iff.1 a).2 c) (fun l e => b l (e.trans i.le_succ))
      (norm_mul_le_of_le (a [c] (by simp)) (b [] (Nat.zero_le _))) l e) (ih hf (hAnalytic2 hA hg _) (fun l e => a l (e.trans i.le_succ))
        ((deriv_bound_succ_iff.1 b).2 c) (norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [c] (by simp))) l e)

end PureShimura2.Z.wittDen
