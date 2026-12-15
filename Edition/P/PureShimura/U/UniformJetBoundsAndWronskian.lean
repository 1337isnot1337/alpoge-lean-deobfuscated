/- Reading edition
Develops uniform order-bounded jet estimates closed under sums, products, powers,
substitutions, and determinants, and applies them to establish the Wronskian jet size
bound.
-/

import P.PureShimura.D.DifferentialRingAndWronskianSpecs
import P.PureShimura.B.BoundedAlgebraicCoefficientArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.encodedChartWitness
open Matrix PureShimura2.H PureShimura2.N PureShimura2.N.PowerSeriesHeightBounds
open Siegel2.FrobeniusProjectiveFiltration (encodedChartWitness)
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : PointedDifferentialAlgebra A N)

def iteratedDerivEval : List (Fin N) → A →ₗ[ℂ] ℂ
  | [] => R.ev.toLinearMap
  | a :: w => iteratedDerivEval w ∘ₗ (R.d a : A →ₗ[ℂ] A)
theorem jets_eq_iteratedEval : ∀ w f, R.jets w f = iteratedDerivEval R w f
  | [], _ => rfl
  | _ :: w, _ => jets_eq_iteratedEval w _
theorem jets_cons_mul (a : Fin N) (w : List (Fin N)) (f g : A) :
    R.jets (a :: w) (f * g) = R.jets w (f * R.d a g) + R.jets w (R.d a f * g) := by
  rw [PointedDifferentialAlgebra.jets, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, jets_eq_iteratedEval, map_add, jets_eq_iteratedEval, jets_eq_iteratedEval]
variable {R}
theorem flat_mul2 {M : ℕ} {f : A} (h : R.Flat M f) (g : A) : R.Flat M (f * g) := fun w l => by
  replace h : R.Flat w.length f := fun v k => h v (k.trans l)
  clear l
  induction w generalizing f g with
  | nil => exact (map_mul R.ev f g).trans (mul_eq_zero_of_left (h [] le_rfl) _)
  | cons a w ih => rw [jets_cons_mul, ih _ fun v k => h v (k.trans (Nat.le_succ _)), ih _ fun v k => h (a :: v) (Nat.succ_le_succ k),
      add_zero]

variable (R) in
def JetsBounded (K : ComplexSubfield) (M D : ℕ) (f : A) : Prop := ∀ w : List (Fin N), w.length ≤ M → isBoundedDatum K D (R.jets w f)
variable {K : ComplexSubfield} {M M' D D' E a b : ℕ} {f g : A}
theorem JetsBounded.lo (h : JetsBounded R K M D f) (l : M' ≤ M) : JetsBounded R K M' D f := fun w k => h w (k.trans l)
theorem JetsBounded.shiftDerivation (h : JetsBounded R K (M + 1) D f) (i : Fin N) : JetsBounded R K M D (R.d i f) := fun w k => h (i :: w) (Nat.succ_le_succ k)
theorem JetsBounded.up (h : JetsBounded R K M D f) (d : D ∣ D') (p : 0 < D') : JetsBounded R K M D' f := fun w k => (h w k).up d p
theorem JetsBounded.le (h : JetsBounded R K M (E ^ a) f) (p : 0 < E) (l : a ≤ b) : JetsBounded R K M (E ^ b) f := fun w k => (h w k).le p l
theorem jet_bound_algebraMap {c : ℂ} (h : isBoundedDatum K D c) : JetsBounded R K M D (algebraMap ℂ A c)
  | [], _ => by rw [PointedDifferentialAlgebra.jets, R.ev.commutes]; exact h
  | i :: w, _ => by rw [PointedDifferentialAlgebra.jets, Derivation.map_algebraMap, jets_eq_iteratedEval, map_zero]; exact isBoundedDatum_zero
theorem jet_bound_one : JetsBounded R K M (E ^ 0) (1 : A) := by
  rw [← map_one (algebraMap ℂ A)]; exact jet_bound_algebraMap (isBoundedDatum_one one_pos)
theorem jets_mul_of_jet_bound (w : List (Fin N)) : ∀ {f g : A}, JetsBounded R K w.length D f → JetsBounded R K w.length D' g →
    isBoundedDatum K (D * D' * 2 ^ w.length) (R.jets w (f * g)) := by
  induction w with
  | nil =>
      intro f g h h'
      rw [List.length_nil, pow_zero, mul_one, PointedDifferentialAlgebra.jets, map_mul]; exact (h [] le_rfl).mul (h' [] le_rfl)
  | cons i w ih =>
      intro f g h h'
      rw [jets_cons_mul, List.length_cons, pow_succ, ← mul_assoc]
      exact (ih (h.lo (Nat.le_succ _)) (h'.shiftDerivation i)).add (ih (h.shiftDerivation i) (h'.lo (Nat.le_succ _))) le_rfl
theorem jetsBounded_sum {ι : Type} {s : Finset ι} {F : ι → A} (h : ∀ i ∈ s, JetsBounded R K M (E ^ a) (F i)) (c : s.card ≤ E) :
    JetsBounded R K M (E ^ (a + 1)) (∑ i ∈ s, F i) := fun w k => by
  rw [jets_eq_iteratedEval, map_sum]
  exact isBoundedDatum_finset_sum (fun i m => by rw [← jets_eq_iteratedEval]; exact h i m w k) c
theorem jets_sub_of_jet_bound {ψ : A →ₐ[ℂ] A} {T : SquareMatrix N ℂ} (s : R.Sub ψ T) (t : ∀ i j, isBoundedDatum K E (T i j)) (n : N ≤ E) (w : List (Fin N)) :
    ∀ {f : A}, JetsBounded R K w.length E f → isBoundedDatum K (E ^ (2 * w.length + 1)) (R.jets w (ψ f)) := by
  induction w with
  | nil =>
      intro f h
      rw [List.length_nil, mul_zero, zero_add, pow_one, PointedDifferentialAlgebra.jets, (s _).1]; exact h [] le_rfl
  | cons i w ih =>
      intro f h
      rw [PointedDifferentialAlgebra.jets, (s _).2, jets_eq_iteratedEval, map_sum, show E ^ (2 * (i :: w).length + 1) = E * E ^ (2 * w.length + 1) * E by
        rw [List.length_cons]; ring]
      exact isBoundedDatum_finset_sum (fun j _ => by rw [_root_.map_smul, ← jets_eq_iteratedEval]; exact (t j i).mul (ih (h.shiftDerivation j))) (by simpa using n)

section
variable (p : 0 < E) (d : 2 ^ M ∣ E)
include p d
theorem jet_bound_mul (h : JetsBounded R K M (E ^ a) f) (h' : JetsBounded R K M (E ^ b) g) : JetsBounded R K M (E ^ (a + b + 1)) (f * g) := fun w k =>
  (jets_mul_of_jet_bound w (h.lo k) (h'.lo k)).up (by
    rw [pow_succ, pow_add]; exact mul_dvd_mul_left _ ((pow_dvd_pow 2 k).trans d)) (pow_pos p _)
theorem jetsBounded_prod {ι : Type} (s : Finset ι) {F : ι → A} (h : ∀ i, JetsBounded R K M (E ^ a) (F i)) :
    JetsBounded R K M (E ^ ((a + 1) * s.card)) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact jet_bound_one
  | cons i s m ih => rw [Finset.prod_cons, Finset.card_cons, mul_comm (F i)]; exact jet_bound_mul p d ih (h i)
theorem jet_bound_pow (h : JetsBounded R K M (E ^ a) f) (k : ℕ) : JetsBounded R K M (E ^ ((a + 1) * k)) (f ^ k) := by
  simpa using jetsBounded_prod p d (Finset.range k) fun _ => h
theorem jet_bound_det {n : ℕ} {X : Matrix (Fin n) (Fin n) A} (c : n.factorial ≤ E) (h : ∀ i j, JetsBounded R K M (E ^ a) (X i j)) :
    JetsBounded R K M (E ^ ((a + 1) * n + 1)) X.det := by
  rw [det_apply]
  refine jetsBounded_sum (fun σ _ w k => ?_) (by simpa [Fintype.card_perm] using c)
  have := jetsBounded_prod p d Finset.univ (fun i => h (σ i) i) w k
  rw [Finset.card_univ, Fintype.card_fin] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul, jets_eq_iteratedEval, map_neg, ← jets_eq_iteratedEval]
    exact this.neg2
end

theorem wronskian_jet_size_bound : WronskianJetSizeBound := fun K N k => by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun W => ((2 * N + 1 + 1) * k + (2 * W + 1) + 1 + 1) * (N + 1) + 1 := ⟨_, rfl⟩
  have pa : encodedChartWitness a := by
    rw [ha]
    repeat' first | exact .id2 | exact .const _ | apply encodedChartWitness.add | apply encodedChartWitness.mul
  obtain ⟨c, hc⟩ : encodedChartWitness fun W => (2 * W + (W + (N + 1).factorial)) * (1 + (a W + (a W + 1) * (k - 1) + 1) + 1) := by
    repeat' first | exact pa | exact .id2 | exact .const _ | apply encodedChartWitness.add | apply encodedChartWitness.mul
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H s h => ?_⟩
  obtain ⟨D, hDCond, D1, hD⟩ := exists_bounded_denominator_of_sizeAtMost h
  obtain ⟨E, p, e1, d, e2, hEProp⟩ : ∃ E, 0 < E ∧ D ∣ E ^ 1 ∧ 2 ^ (M + 1) ∣ E ∧ (N + 1).factorial ≤ E ∧
      E ≤ 2 ^ (2 * (M + H + 2) + (M + H + 2 + (N + 1).factorial)) :=
    ⟨D * (2 ^ (M + 1) * (N + 1).factorial), by positivity, by rw [pow_one]; exact dvd_mul_right _ _,
      (dvd_mul_right _ _).mul_left _, (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ hDCond), by
      rw [pow_add 2 (2 * _), pow_add 2 (M + H + 2)]
      exact Nat.mul_le_mul (D1.trans (Nat.pow_le_pow_right two_pos (by omega)))
        (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) Nat.lt_two_pow_self.le)⟩
  replace hD := fun a m => (hD a m).up e1 (pow_pos p 1)
  have d' := (pow_dvd_pow 2 M.le_succ).trans d
  have f1 : ∀ i, JetsBounded R K (M + 1) (E ^ 1) (φ i) := fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩)
  have t1 := fun g i j => hD (T g i j) (.inr (.inr ⟨g, i, j, rfl⟩))
  have cVar : ∀ F : Fin (N + 1) → A, (∀ i, JetsBounded R K (M + 1) (E ^ ((2 * N + 1 + 1) * k + (2 * (M + H + 2) + 1) + 1)) (F i)) →
      JetsBounded R K M (E ^ a (M + H + 2)) (R.cVar F).det := fun F h => by
    rw [ha]
    refine jet_bound_det p d' e2 fun i j => ?_
    cases j using Fin.cases
    exacts [(h i).lo M.le_succ, (h i).shiftDerivation _]
  refine sizeAtMost_of_isBoundedDatum (pow_pos p _) ((Nat.pow_le_pow_left hEProp _).trans ((pow_mul _ _ _).symm.trans_le
    (Nat.pow_le_pow_right two_pos (hc _ (by omega))))) ?_
  rintro _ (⟨i, w, l, rfl⟩ | ⟨⟨g, I, i, j⟩, w, l, rfl⟩)
  · exact (f1 i w (l.trans M.le_succ)).le p (by omega)
  beta_reduce
  rw [Algebra.smul_def]
  refine jet_bound_mul p d' (jet_bound_algebraMap (hD z (.inr (.inl rfl)))) (jet_bound_mul p d' (cVar _ fun i' => ?_)
    (jet_bound_pow p d' (cVar _ fun i => (f1 _).le p (by omega)) _)) w l
  rw [Function.update_apply]
  split_ifs
  · rw [Algebra.smul_def, map_pow, RingHom.map_det]
    exact jet_bound_mul p d (jet_bound_pow p d (jet_bound_det p d ((Nat.factorial_le N.le_succ).trans e2) fun i j => jet_bound_algebraMap (t1 g i j)) k)
      fun w l => (jets_sub_of_jet_bound (s g) (fun i j => by simpa only [pow_one] using t1 g i j) (N.le_succ.trans ((Nat.self_le_factorial _).trans e2)) w
        (by simpa only [pow_one] using (f1 j).lo l)).le p (by omega)
  · exact (f1 _).le p (by omega)

end PureShimura2.heightSubmodule.encodedChartWitness
