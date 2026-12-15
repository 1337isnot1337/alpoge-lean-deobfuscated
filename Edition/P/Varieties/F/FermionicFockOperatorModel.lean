/- Reading edition
Characterizes operators annihilating a cyclic vacuum with prescribed commutators or
anticommutators, proves uniqueness and algebraic closure, and assembles creation,
annihilation and number operators in a Fock-type model.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
namespace ProjectiveVarieties2.OperatorModel.contractionIds
variable {F V ι : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : F →L[ℂ] V →L[ℂ] V) (pairing_gamma_eq_det_mul : V)
def IsCyclicVector : Prop := ∀ W : Submodule ℂ V, pairing_gamma_eq_det_mul ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
def isVacuumDerivation (D : V →L[ℂ] V) (φ : F → F) : Prop := D pairing_gamma_eq_det_mul = 0 ∧ ∀ ξ, D * e ξ - e ξ * D = e (φ ξ)
def isVacuumContraction (K : V →L[ℂ] V) (l : F → ℂ) : Prop := K pairing_gamma_eq_det_mul = 0 ∧ ∀ ξ, e ξ * K + K * e ξ = l ξ • 1
variable {e pairing_gamma_eq_det_mul} {D D' K K' Γ : V →L[ℂ] V} {φ φ' : F → F} {l l' : F → ℂ}

theorem eq_zero_of_kills_cyclic (c : IsCyclicVector e pairing_gamma_eq_det_mul) {Z : V →L[ℂ] V} (h0 : Z pairing_gamma_eq_det_mul = 0) (h : ∀ ξ, ∃ Y : V →L[ℂ] V, Z * e ξ = Y * Z) : Z = 0 :=
  ContinuousLinearMap.ext fun u => (c Z.ker h0 fun ξ u m => by
    obtain ⟨Y, a⟩ := h ξ
    exact (DFunLike.congr_fun a u).trans ((congrArg Y m).trans (map_zero Y))).ge Submodule.mem_top
theorem commute_of_cyclic_intertwine (c : IsCyclicVector e pairing_gamma_eq_det_mul) (a : isVacuumDerivation e pairing_gamma_eq_det_mul D φ) (b : isVacuumDerivation e pairing_gamma_eq_det_mul D' φ') {ψ : F → F} (hFixVacuum : Γ pairing_gamma_eq_det_mul = pairing_gamma_eq_det_mul) (g : ∀ ξ, Γ * e ξ = e (ψ ξ) * Γ)
    (h : ∀ ξ, ψ (φ ξ) = φ' (ψ ξ)) : Γ * D = D' * Γ := sub_eq_zero.1 <| eq_zero_of_kills_cyclic c (by simp [a.1, b.1, hFixVacuum]) fun ξ => ⟨e (ψ ξ), by
  have := g (φ ξ)
  rw [h] at this
  linear_combination (norm := skip) Γ * a.2 ξ - b.2 (ψ ξ) * Γ + this + g ξ * D - D' * g ξ
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel⟩
theorem isVacuumDerivation.ext (c : IsCyclicVector e pairing_gamma_eq_det_mul) (a : isVacuumDerivation e pairing_gamma_eq_det_mul D φ) (b : isVacuumDerivation e pairing_gamma_eq_det_mul D' φ') (h : ∀ ξ, φ ξ = φ' ξ) : D = D' := by
  simpa using commute_of_cyclic_intertwine (Γ := 1) (ψ := id) c a b rfl (fun _ => rfl) h
theorem isVacuumDerivation.congr (a : isVacuumDerivation e pairing_gamma_eq_det_mul D φ) (h : ∀ ξ, φ ξ = φ' ξ) : isVacuumDerivation e pairing_gamma_eq_det_mul D φ' := funext h ▸ a
theorem isVacuumDerivation.add (a : isVacuumDerivation e pairing_gamma_eq_det_mul D φ) (b : isVacuumDerivation e pairing_gamma_eq_det_mul D' φ') : isVacuumDerivation e pairing_gamma_eq_det_mul (D + D') fun ξ => φ ξ + φ' ξ :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_add, ← a.2, ← b.2]; noncomm_ring⟩
theorem isVacuumDerivation.smul (a : isVacuumDerivation e pairing_gamma_eq_det_mul D φ) (c : ℂ) : isVacuumDerivation e pairing_gamma_eq_det_mul (c • D) fun ξ => c • φ ξ :=
  ⟨by simp [a.1], fun ξ => by rw [map_smul, ← a.2, smul_sub, smul_mul_assoc, mul_smul_comm]⟩
theorem isVacuumDerivation.neg2 (a : isVacuumDerivation e pairing_gamma_eq_det_mul D φ) : isVacuumDerivation e pairing_gamma_eq_det_mul (-D) fun ξ => -φ ξ := by simpa using a.smul (-1)
theorem isVacuumDerivation.commutator2 (a : isVacuumDerivation e pairing_gamma_eq_det_mul D φ) (b : isVacuumDerivation e pairing_gamma_eq_det_mul D' φ') : isVacuumDerivation e pairing_gamma_eq_det_mul (D * D' - D' * D) fun ξ => φ (φ' ξ) - φ' (φ ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_sub, ← a.2, ← b.2, ← b.2, ← a.2]; noncomm_ring⟩
theorem isVacuumDerivation.sum2 [Fintype ι] {D : ι → V →L[ℂ] V} {φ : ι → F → F} (a : ∀ j, isVacuumDerivation e pairing_gamma_eq_det_mul (D j) (φ j)) : isVacuumDerivation e pairing_gamma_eq_det_mul (∑ j, D j) fun ξ => ∑ j, φ j ξ :=
  ⟨by simp [fun j => (a j).1], fun ξ => by simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, fun j => (a j).2 ξ]⟩
theorem isVacuumContraction.mul (wedge_anticomm : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0) (a : isVacuumContraction e pairing_gamma_eq_det_mul K l) (ζ : F) : isVacuumDerivation e pairing_gamma_eq_det_mul (e ζ * K) fun ξ => l ξ • ζ :=
  ⟨by simp [a.1], fun ξ => by
    rw [map_smul]
    linear_combination (norm := skip) e ζ * a.2 ξ - wedge_anticomm ξ ζ * K
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    abel⟩
theorem isVacuumContraction.ext (c : IsCyclicVector e pairing_gamma_eq_det_mul) (a : isVacuumContraction e pairing_gamma_eq_det_mul K l) (b : isVacuumContraction e pairing_gamma_eq_det_mul K' l') (h : ∀ ξ, l ξ = l' ξ) : K = K' :=
  sub_eq_zero.1 <| eq_zero_of_kills_cyclic c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    linear_combination (norm := skip) a.2 ξ - b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    rw [h]
    abel⟩
theorem isVacuumContraction.smul_add_smul (a : isVacuumContraction e pairing_gamma_eq_det_mul K l) (b : isVacuumContraction e pairing_gamma_eq_det_mul K' l') (s t : ℂ) : isVacuumContraction e pairing_gamma_eq_det_mul (s • (K + t • K')) fun ξ => s * (l ξ + t * l' ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by
    linear_combination (norm := skip) s • a.2 ξ + (s * t) • b.2 ξ
    simp only [mul_add (e ξ), add_mul _ _ (e ξ), smul_mul_assoc, mul_smul_comm]
    module⟩
theorem isVacuumContraction.sum2 [Fintype ι] {K : ι → V →L[ℂ] V} {l : ι → F → ℂ} (a : ∀ j, isVacuumContraction e pairing_gamma_eq_det_mul (K j) (l j)) (w : ι → ℂ) :
    isVacuumContraction e pairing_gamma_eq_det_mul (∑ j, w j • K j) fun ξ => ∑ j, l j ξ * w j :=
  ⟨by simp [fun j => (a j).1], fun ξ => by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add, fun j => (a j).2 ξ,
      Finset.sum_smul, smul_smul, mul_comm]⟩
theorem isVacuumContraction.wt (c : IsCyclicVector e pairing_gamma_eq_det_mul) (b : isVacuumContraction e pairing_gamma_eq_det_mul K l) (a : isVacuumDerivation e pairing_gamma_eq_det_mul D φ) (s : ℂ) (h : ∀ ξ, l (φ ξ) = -s * l ξ) : D * K - K * D = s • K :=
  sub_eq_zero.1 <| eq_zero_of_kills_cyclic c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    have := b.2 (φ ξ)
    rw [h, ← a.2] at this
    linear_combination (norm := skip) D * b.2 ξ - b.2 ξ * D - this - s • b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    module⟩
theorem commutator_sub_scalar {X : V →L[ℂ] V} {c : ℂ} (a : D * X - X * D = c • X) (s : ℂ) : (D - s • 1) * X - X * (D - s • 1) = c • X := by
  rw [← a]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel
theorem ac {x x' y y' : V →L[ℂ] V} (a : x * y + y * x = 0) (b : x * y' + y' * x = 0) (c : x' * y + y * x' = 0) (d : x' * y' + y' * x' = 0)
    (r s t u : ℂ) : r • (x + s • x') * t • (y + u • y') + t • (y + u • y') * r • (x + s • x') = 0 := by
  linear_combination (norm := skip) (r * t) • a + (r * t * u) • b + (r * t * s) • c + (r * t * s * u) • d
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  module
theorem apply_mem_ker_of_anticommute {x y : V →L[ℂ] V} (a : x * y + y * x = 0) {u : V} (b : y u = 0) : y (x u) = 0 := by simpa [b] using DFunLike.congr_fun a u
theorem self {x : V →L[ℂ] V} (a : x * x + x * x = 0) (u : V) : x (x u) = 0 := by
  simpa [← two_smul ℂ] using DFunLike.congr_fun a u
theorem apply_prod_vacuum_eq_length_smul (h0 : D pairing_gamma_eq_det_mul = 0) (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, D * x - x * D = x) : D (L.prod pairing_gamma_eq_det_mul) = (L.length : ℂ) • L.prod pairing_gamma_eq_det_mul := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    have a := DFunLike.congr_fun (h x List.mem_cons_self) (L.prod pairing_gamma_eq_det_mul)
    simp only [_root_.sub_apply, mul_apply_eq_comp, ih fun y m => h y (List.mem_cons_of_mem _ m), map_smul] at a
    simp only [List.prod_cons, mul_apply_eq_comp, List.length_cons, Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 a
theorem apply_prod_vacuum_eq_zero_of_anticommute (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, x * K + K * x = 0) (h0 : K pairing_gamma_eq_det_mul = 0 ∨ K ∈ L) : K (L.prod pairing_gamma_eq_det_mul) = 0 := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    by_cases a : K = x
    · subst a
      exact self (h K List.mem_cons_self) _
    · exact apply_mem_ker_of_anticommute (h x List.mem_cons_self) (ih (fun y m => h y (List.mem_cons_of_mem _ m)) (h0.imp_right fun m => (List.mem_cons.1 m).resolve_left a))
theorem eq_smul_vacuum_of_number_kernel (c : IsCyclicVector e pairing_gamma_eq_det_mul) (a : isVacuumDerivation e pairing_gamma_eq_det_mul D id) {v : V} (h : D v = 0) : ∃ s : ℂ, v = s • pairing_gamma_eq_det_mul := by
  obtain ⟨H, hH⟩ : ∃ H : Module.End ℂ V, ∀ u, H u = D u := ⟨D, fun _ => rfl⟩
  have key : ∀ ξ (k : ℕ), H.eigenspace k ≤ (⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)).comap (e ξ : V →ₗ[ℂ] V) := fun ξ k u m => by
    refine Submodule.mem_iSup_of_mem k ?_
    rw [Module.End.mem_eigenspace_iff, hH] at *
    have := DFunLike.congr_fun (a.2 ξ) u
    simp only [_root_.sub_apply, mul_apply_eq_comp, m, map_smul, id] at this
    rw [Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 this
  have top := c ((ℂ ∙ pairing_gamma_eq_det_mul) ⊔ ⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)) (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) fun ξ u m =>
    Submodule.mem_sup_right (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (key ξ 0 (by simp [hH, a.1]))) (iSup_le fun k => key ξ _) m)
  obtain ⟨_, m, w, m', rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := v)))
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  refine ⟨s, add_eq_left.2 (Submodule.disjoint_def.1 (H.eigenspaces_iSupIndep 0) w (by simpa [hH, a.1] using h) ?_)⟩
  exact (iSup_le fun k => le_iSup₂_of_le (f := fun μ (_ : μ ≠ 0) => H.eigenspace μ) ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.2 k.succ_ne_zero) le_rfl : _ ≤ _) m'
theorem eq_smul_prod_vacuum_of_annihilated {a a' b' : ι → V →L[ℂ] V} (v : ∀ u, (∀ j, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • pairing_gamma_eq_det_mul) (h1 : ∀ j, a j * a' j + a' j * a j = 1)
    (h2 : ∀ j k, j ≠ k → a' j * a k + a k * a' j = 0) (h3 : ∀ j k, a' j * a' k + a' k * a' j = 0) (h4 : ∀ j k, a' j * b' k + b' k * a' j = 0)
    (L : List ι) (n : L.Nodup) : ∀ u, (∀ j ∈ L, a j u = 0) → (∀ j ∉ L, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • (L.map a).prod pairing_gamma_eq_det_mul := by
  induction L with
  | nil => exact fun u _ x y => v u (fun j => x j List.not_mem_nil) y
  | cons j L ih =>
    intro u x y z
    obtain ⟨n1, hNodup⟩ := List.nodup_cons.1 n
    obtain ⟨s, hs⟩ := ih hNodup (a' j u) (fun k m => apply_mem_ker_of_anticommute (h2 j k fun q => n1 (q ▸ m)) (x k (List.mem_cons_of_mem _ m))) (fun k m => by
      by_cases q : k = j
      · exact q ▸ self (h3 k k) u
      · exact apply_mem_ker_of_anticommute (h3 j k) (y k fun r => (List.mem_cons.1 r).elim q m)) fun k => apply_mem_ker_of_anticommute (h4 j k) (z k)
    exact ⟨s, by simpa [x j List.mem_cons_self, hs] using (DFunLike.congr_fun (h1 j) u).symm⟩

def IsAdjointPair4 (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (X Y : V →L[ℂ] V) : Prop := ∀ u v, q (X u) v = q u (Y v)
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {X X' Y Y' : V →L[ℂ] V}
theorem IsAdjointPair4.mul (a : IsAdjointPair4 q X Y) (b : IsAdjointPair4 q X' Y') : IsAdjointPair4 q (X * X') (Y' * Y) := fun u v => (a _ v).trans (b u _)
theorem IsAdjointPair4.sub2 (a : IsAdjointPair4 q X Y) (b : IsAdjointPair4 q X' Y') : IsAdjointPair4 q (X - X') (Y - Y') := fun u v => by simp [a u v, b u v]
theorem IsAdjointPair4.sum2 [Fintype ι] {X Y : ι → V →L[ℂ] V} (a : ∀ j, IsAdjointPair4 q (X j) (Y j)) : IsAdjointPair4 q (∑ j, X j) (∑ j, Y j) := fun u v => by simp [fun j => a j u v]
theorem IsAdjointPair4.adjoint_complexify (a : IsAdjointPair4 q X X) (b : IsAdjointPair4 q Y Y) : IsAdjointPair4 q ((1 / 2 : ℂ) • (X - I • Y)) ((1 / 2 : ℂ) • (X + I • Y)) ∧
    IsAdjointPair4 q ((1 / 2 : ℂ) • (X + I • Y)) ((1 / 2 : ℂ) • (X - I • Y)) := by
  constructor <;> intro u v <;> simp [a u v, b u v, map_ofNat, sub_eq_add_neg]

variable {n : ℕ} (ξ : (Fin n → ℂ) →L[ℝ] ℂ) (w : Fin n → ℂ)
def wirtingerProj (s : ℂ) : (Fin n → ℂ) →L[ℝ] ℂ := (1 / 2 : ℂ) • (ξ + s • ξ ∘L (I • ContinuousLinearMap.id ℝ _))
theorem windowWeight_apply (s : ℂ) : wirtingerProj ξ s w = 1 / 2 * (ξ w + s * ξ (I • w)) := rfl
theorem I_smul_I_smul : I • I • w = -w := by rw [smul_smul, I_mul_I, neg_one_smul]
theorem apply_smul_eq_re_im (c : ℂ) : ξ (c • w) = c.re * ξ w + c.im * ξ (I • w) := by
  have : c • w = c.re • w + c.im • I • w := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, real_smul, smul_eq_mul]
    linear_combination -(re_add_im c) * w j
  rw [this, map_add, map_smul, map_smul, real_smul, real_smul]
theorem wirtinger_I_smul : wirtingerProj ξ (-I) (I • w) = I * wirtingerProj ξ (-I) w ∧ wirtingerProj ξ I (I • w) = -I * wirtingerProj ξ I w := by
  simp only [windowWeight_apply, I_smul_I_smul, map_neg]
  constructor <;> linear_combination 1 / 2 * ξ (I • w) * I_mul_I
theorem wirtinger_sum_coordinates : ∑ j, wirtingerProj ξ (-I) (Pi.single j 1) * w j = wirtingerProj ξ (-I) w ∧ ∑ j, wirtingerProj ξ I (Pi.single j 1) * starRingEnd ℂ (w j) = wirtingerProj ξ I w := by
  constructor <;> conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
  all_goals refine Finset.sum_congr rfl fun j _ => ?_
  · rw [apply_smul_eq_re_im, (wirtinger_I_smul _ _).1]
    linear_combination -(re_add_im (w j)) * wirtingerProj ξ (-I) (Pi.single j 1)
  · rw [apply_smul_eq_re_im, (wirtinger_I_smul _ _).2, ← re_add_im (starRingEnd ℂ (w j)), conj_re, conj_im, ofReal_neg]
    ring

theorem coord_apply3 (j : Fin n) : coordProj2 j w = w j := rfl
theorem conj_coord_apply : conjForm ξ w = starRingEnd ℂ (ξ w) := rfl
theorem antilinearPart_I_smul (X : E n →L[ℝ] E n) : complexLinearPart3 X (I • w) = -(I • complexLinearPart3 X w) := by
  show (1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w)) = -(I • (1 / 2 : ℝ) • (X w + I • X (I • w)))
  rw [I_smul_I_smul, map_neg, smul_comm I, smul_add I, I_smul_I_smul, ← smul_neg, smul_neg I]
  congr 1
  abel
theorem wirtinger_coordinate_values (j : Fin n) : wirtingerProj (coordProj2 j) (-I) w = w j ∧ wirtingerProj (coordProj2 j) I w = 0 ∧ wirtingerProj (conjForm (coordProj2 j)) (-I) w = 0 ∧ wirtingerProj (conjForm (coordProj2 j)) I w = starRingEnd ℂ (w j) := by
  simp only [windowWeight_apply, conj_coord_apply, coord_apply3, Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * starRingEnd ℂ (w j) * I_mul_I
  · linear_combination -1 / 2 * starRingEnd ℂ (w j) * I_mul_I
variable (G : FormFiberModel n V) (X : E n →L[ℝ] E n)
theorem integerLift_eq_half_sum : G.conjLinearPart w = (1 / 2 : ℂ) • (G.i w + -I • G.i (I • w)) := by rw [FormFiberModel.conjLinearPart, neg_smul, sub_eq_add_neg]
theorem i_represents : isVacuumContraction G.e G.pairing_gamma_eq_det_mul (G.i w) fun ξ => ξ w := ⟨G.annihilateVacuum w, fun ξ => G.anticomm_eq_smul_one ξ w⟩
theorem integerLift_represents : isVacuumContraction G.e G.pairing_gamma_eq_det_mul (G.conjLinearPart w) fun ξ => wirtingerProj ξ (-I) w := integerLift_eq_half_sum w G ▸ (i_represents w G).smul_add_smul (i_represents _ G) _ _
theorem antiholContraction_isContraction : isVacuumContraction G.e G.pairing_gamma_eq_det_mul (G.antiholContraction w) fun ξ => wirtingerProj ξ I w := (i_represents w G).smul_add_smul (i_represents _ G) _ _
theorem holomorphic_part_intertwines : isVacuumDerivation G.e G.pairing_gamma_eq_det_mul (∑ j, G.e (coordProj2 j ∘L X) * G.a' j) fun ξ => wirtingerProj ξ (-I) ∘L X :=
  (isVacuumDerivation.sum2 fun j => (integerLift_represents _ G).mul G.wedge_anticomm _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (wirtinger_sum_coordinates ξ (X y)).1
theorem hDistBound5 : isVacuumDerivation G.e G.pairing_gamma_eq_det_mul (∑ j, G.e (conjForm (coordProj2 j) ∘L X) * G.b' j) fun ξ => wirtingerProj ξ I ∘L X :=
  (isVacuumDerivation.sum2 fun j => (antiholContraction_isContraction _ G).mul G.wedge_anticomm _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (wirtinger_sum_coordinates ξ (X y)).2
theorem shiftDerivation_intertwines : isVacuumDerivation G.e G.pairing_gamma_eq_det_mul (G.shiftDerivation X) fun ξ => ξ ∘L X := by
  rw [FormFiberModel.shiftDerivation, Finset.sum_add_distrib]
  refine ((holomorphic_part_intertwines G X).add (hDistBound5 G X)).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show wirtingerProj ξ (-I) (X y) + wirtingerProj ξ I (X y) = ξ (X y)
  simp only [windowWeight_apply]
  ring
theorem number_intertwines : isVacuumDerivation G.e G.pairing_gamma_eq_det_mul G.N fun ξ => -I • ξ ∘L complexStructure3 n := by
  rw [FormFiberModel.N, Finset.sum_sub_distrib, sub_eq_add_neg]
  refine ((holomorphic_part_intertwines G (.id ℝ _)).add (hDistBound5 G (.id ℝ _)).neg2).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show wirtingerProj ξ (-I) y + -wirtingerProj ξ I y = -I * ξ (I • y)
  simp only [windowWeight_apply]
  ring
theorem shiftedPoint : wirtingerProj (-I • ξ ∘L complexStructure3 n) (-I) w = wirtingerProj ξ (-I) w ∧ wirtingerProj (-I • ξ ∘L complexStructure3 n) I w = -wirtingerProj ξ I w := by
  have : ∀ y, (-I • ξ ∘L complexStructure3 n) y = -I * ξ (I • y) := fun _ => rfl
  simp only [windowWeight_apply, this, I_smul_I_smul, map_neg]
  constructor
  · linear_combination -1 / 2 * ξ w * I_mul_I
  · linear_combination 1 / 2 * ξ w * I_mul_I
theorem h_eq_shift_id_sub : G.h = G.shiftDerivation (.id ℝ _) - (n : ℂ) • 1 := by
  rw [FormFiberModel.h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
  rfl
theorem number_commutator_creation (j : Fin n) : G.N * G.a j - G.a j * G.N = G.a j := ((number_intertwines G).2 _).trans (congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * (I * y j) = y j
  linear_combination -y j * I_mul_I))
theorem number_commutator_annihilation (j : Fin n) : G.N * G.b j - G.b j * G.N = (-1 : ℂ) • G.b j := ((number_intertwines G).2 _).trans ((congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * starRingEnd ℂ (I * y j) = -1 * starRingEnd ℂ (y j)
  rw [map_mul, conj_I]
  linear_combination starRingEnd ℂ (y j) * I_mul_I)).trans (map_smul _ _ _))
theorem a_anticomm_a_adjoint_eq_one (j : Fin n) : G.a j * G.a' j + G.a' j * G.a j = 1 := ((integerLift_represents _ G).2 _).trans (by simp [(wirtinger_coordinate_values _ j).1])
theorem b_anticomm_b_adjoint_eq_one (j : Fin n) : G.b j * G.b' j + G.b' j * G.b j = 1 := ((antiholContraction_isContraction _ G).2 _).trans (by simp [(wirtinger_coordinate_values _ j).2.2.2])
theorem integerLift_antihol_adjoint : IsAdjointPair4 G.q (G.conjLinearPart w) (G.antiholContraction w) ∧ IsAdjointPair4 G.q (G.antiholContraction w) (G.conjLinearPart w) := IsAdjointPair4.adjoint_complexify (G.contraction_symm _) (G.contraction_symm _)
end ProjectiveVarieties2.OperatorModel.contractionIds

namespace ProjectiveVarieties2.OperatorModel
open contractionIds
theorem fock_model_of_pullback_facts : ComplexLinearPullFacts → PullbackActionProperties → ContractionIdentities := by
  intro hDim _ n V _ _ _ G
  have c : IsCyclicVector G.e G.pairing_gamma_eq_det_mul := G.cyc
  have d1 := shiftDerivation_intertwines G (.id ℝ _)
  have mem : ∀ {p : (V →L[ℂ] V) → Prop}, (∀ j, p (G.a j)) → ∀ x ∈ List.ofFn fun j => G.e (coordProj2 j), p x := fun h => List.forall_mem_ofFn_iff.2 h
  refine ⟨fun ξ w => ⟨((integerLift_represents w G).2 ξ).trans (by simp only [windowWeight_apply, neg_mul, ← sub_eq_add_neg]), (antiholContraction_isContraction w G).2 ξ, (integerLift_antihol_adjoint w G).1,
      (integerLift_represents w G).ext c (isVacuumContraction.sum2 (fun j => integerLift_represents _ G) w) fun ξ => (wirtinger_sum_coordinates ξ w).1.symm⟩, fun X => (shiftDerivation_intertwines G X).2, fun X => (shiftDerivation_intertwines G X).1,
    fun A X X' h => ⟨commute_of_cyclic_intertwine c (shiftDerivation_intertwines G X) (shiftDerivation_intertwines G X') (G.fixVacuum A) (G.conj4 A) fun ξ => congrArg (ξ ∘L ·) h, fun l => ?_⟩,
    (number_intertwines G).ext c ((shiftDerivation_intertwines G _).smul _) fun _ => rfl, h_eq_shift_id_sub G, fun j => ?_, ?_, ?_, ?_,
    fun j => ⟨apply_prod_vacuum_eq_zero_of_anticommute _ (mem fun k => G.wedge_anticomm _ _) (.inr (List.mem_ofFn.2 ⟨j, rfl⟩)), apply_prod_vacuum_eq_zero_of_anticommute _ (mem fun k => ((antiholContraction_isContraction _ G).2 _).trans (by simp [(wirtinger_coordinate_values _ k).2.1])) (.inl (antiholContraction_isContraction _ G).1)⟩,
    fun u h => ?_, fun X => ⟨((number_intertwines G).commutator2 (holomorphic_part_intertwines G _)).ext c ((holomorphic_part_intertwines G _).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_, ?_,
      ((shiftDerivation_intertwines G _).smul _).ext c (((holomorphic_part_intertwines G _).add (hDistBound5 G _).neg2).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_⟩⟩
  · have a : ∀ y, complexLinearPart3 X (A y) = A (complexLinearPart3 X' y) := DFunLike.congr_fun
      ((((hDim n).1 A l).2.2.2.1 X).2.symm.trans ((congrArg complexLinearPart3 h).trans (((hDim n).1 A l).2.2.2.1 X').1))
    have b : ∀ (ξ : E n →L[ℝ] ℂ) s, (wirtingerProj ξ s ∘L complexLinearPart3 X) ∘L A = wirtingerProj (ξ ∘L A) s ∘L complexLinearPart3 X' := fun ξ s => ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, windowWeight_apply, a, l (complexLinearPart3 X' y)]
    exact ⟨commute_of_cyclic_intertwine c (holomorphic_part_intertwines G _) (holomorphic_part_intertwines G _) (G.fixVacuum A) (G.conj4 A) fun ξ => b ξ _,
      commute_of_cyclic_intertwine c (hDistBound5 G _).neg2 (hDistBound5 G _).neg2 (G.fixVacuum A) (G.conj4 A) fun ξ => (ContinuousLinearMap.neg_comp _ _).trans (congrArg Neg.neg (b ξ I))⟩
  · rw [h_eq_shift_id_sub]
    exact ⟨(number_commutator_creation G j).trans (one_smul _ _).symm, number_commutator_annihilation G j, (integerLift_represents _ G).wt c (number_intertwines G) _ fun ξ => by simp [(shiftedPoint ξ _).1, -neg_smul],
      (antiholContraction_isContraction _ G).wt c (number_intertwines G) _ fun ξ => by simp [(shiftedPoint ξ _).2, -neg_smul], commutator_sub_scalar ((d1.2 _).trans (one_smul _ _).symm) _, commutator_sub_scalar ((d1.2 _).trans (one_smul _ _).symm) _,
      commutator_sub_scalar ((integerLift_represents _ G).wt c d1 _ fun ξ => by simp) _, commutator_sub_scalar ((antiholContraction_isContraction _ G).wt c d1 _ fun ξ => by simp) _⟩
  · refine IsAdjointPair4.sum2 fun j => ?_
    have e : G.a j * G.a' j - G.b j * G.b' j = G.b' j * G.b j - G.a' j * G.e (conjForm (conjForm (coordProj2 j))) := by
      rw [show conjForm (conjForm (coordProj2 j)) = coordProj2 j from ContinuousLinearMap.ext fun y => conj_conj _, eq_sub_of_add_eq (a_anticomm_a_adjoint_eq_one G j), eq_sub_of_add_eq (b_anticomm_b_adjoint_eq_one G j)]
      exact sub_sub_sub_cancel_left _ _ _
    have := (IsAdjointPair4.mul (G.adjoint_powAct (coordProj2 j)) (integerLift_antihol_adjoint (Pi.single j 1) G).1).sub2 (IsAdjointPair4.mul (G.adjoint_powAct (conjForm (coordProj2 j))) (integerLift_antihol_adjoint (Pi.single j 1) G).2)
    exact fun u v => (this u v).trans (congrArg (fun Z : V →L[ℂ] V => G.q u (Z v)) e.symm)
  · exact (apply_prod_vacuum_eq_length_smul (number_intertwines G).1 _ (mem (number_commutator_creation G))).trans (by rw [List.length_ofFn]; rfl)
  · rw [h_eq_shift_id_sub]
    exact sub_eq_zero.2 ((apply_prod_vacuum_eq_length_smul d1.1 _ (mem fun j => d1.2 _)).trans (by rw [List.length_ofFn]; rfl))
  · rw [FormFiberModel.top, List.ofFn_eq_map]
    refine eq_smul_prod_vacuum_of_annihilated (a := G.a) (a' := G.a') (b' := G.b') (fun u x y => eq_smul_vacuum_of_number_kernel c d1 (by simp [FormFiberModel.shiftDerivation, x, y])) (a_anticomm_a_adjoint_eq_one G)
      (fun j k m => (add_comm _ _).trans (((integerLift_represents _ G).2 _).trans (by simp [(wirtinger_coordinate_values _ k).1, m.symm]))) (fun j k => ?_) (fun j k => ?_) _ (List.nodup_finRange n) u
      (fun j _ => (h j).1) (fun j m => (m (List.mem_finRange j)).elim) fun j => (h j).2
    all_goals
      simp only [FormFiberModel.a', integerLift_eq_half_sum]
      exact ac (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _ _
  · show -I * wirtingerProj ξ (-I) (complexLinearPart3 X (I • y)) - wirtingerProj (-I • ξ ∘L complexStructure3 n) (-I) (complexLinearPart3 X y) = -2 * wirtingerProj ξ (-I) (complexLinearPart3 X y)
    rw [antilinearPart_I_smul, map_neg, (wirtinger_I_smul _ _).1, (shiftedPoint _ _).1]
    linear_combination wirtingerProj ξ (-I) (complexLinearPart3 X y) * I_mul_I
  · rw [FormFiberModel.beltramiBarAction, ← Finset.sum_neg_distrib]
    refine IsAdjointPair4.sum2 fun j => ?_
    have e : G.b' j * G.e (conjForm (coordProj2 j) ∘L complexLinearPart3 X) = -(G.e (conjForm (coordProj2 j) ∘L complexLinearPart3 X) * G.b' j) := eq_neg_of_add_eq_zero_right (((antiholContraction_isContraction _ G).2 _).trans (by
      have := (wirtinger_coordinate_values (complexLinearPart3 X (Pi.single j 1)) j).2.2.1
      simp only [windowWeight_apply, ContinuousLinearMap.comp_apply, antilinearPart_I_smul, map_neg, mul_neg, neg_mul] at this ⊢
      rw [this, zero_smul]))
    exact e ▸ IsAdjointPair4.mul (G.adjoint_powAct (coordProj2 j ∘L complexLinearPart3 X)) (integerLift_antihol_adjoint (Pi.single j 1) G).1
  · show -I * ξ (I • X y - X (I • y)) = 2 * (wirtingerProj ξ (-I) (complexLinearPart3 X y) + -wirtingerProj ξ I (complexLinearPart3 X y))
    have : I • complexLinearPart3 X y = (1 / 2 : ℝ) • (I • X y - X (I • y)) := by
      show I • (1 / 2 : ℝ) • (X y + I • X (I • y)) = _
      rw [smul_comm, smul_add, I_smul_I_smul, sub_eq_add_neg]
    simp only [windowWeight_apply, this, map_smul, real_smul]
    push_cast
    ring
end ProjectiveVarieties2.OperatorModel
