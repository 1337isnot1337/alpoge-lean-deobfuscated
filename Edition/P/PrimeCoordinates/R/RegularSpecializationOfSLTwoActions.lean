/- Reading edition
Extends polynomially specified SL2 actions over infinite fields to rational functions and
proves compatibility with specialization at points where the matrix entries are regular.
-/

module

public import P.PrimeCoordinates.S.SpecialLinearTwoGeneratorsAndRelations
import P.PrimeCoordinates.R.RationalFunctionValuationRings
import P.PrimeCoordinates.G.GenericSL2BaseChange

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

structure GradedSLTwoRepresentation (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  rho_lower_unipotent : ∀ α, (ρ (lowerUnipotent α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  rho_upper_unipotent : ∀ β, (ρ (upperUnipotent β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  rho_diagonal_torus : ∀ t : Kˣ, (ρ (diagonalTorus t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def RegularAt3 (s : OnePoint K) (r : RatFunc K) : Prop := s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def regularTensorSubmodule (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, RegularAt3 s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def SpecializesTo (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem regular_at_iff_mem {s : OnePoint K} {r : RatFunc K} : RegularAt3 s r ↔ r ∈ GenericSL2Extension.reg2 s := GenericSL2Extension.mem_reg_iff.symm
private theorem tmul_mem_regular_tensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ GenericSL2Extension.reg2 s)
    (hx : x ∈ S) : r ⊗ₜ x ∈ regularTensorSubmodule s S := Submodule.subset_span ⟨r, x, regular_at_iff_mem.2 hr, hx, rfl⟩
private theorem contraction_mem_regular {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W) {w : RatFunc K ⊗[K] W}
    (hw : w ∈ regularTensorSubmodule s S) : GenericSL2Extension.cycleContraction (RatFunc K) f w ∈ GenericSL2Extension.reg2 s := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, x, hr, -, rfl⟩ := hw
    rw [GenericSL2Extension.contract_tmul]
    exact GenericSL2Extension.smul_mem_reg _ (regular_at_iff_mem.1 hr)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower]; exact GenericSL2Extension.smul_mem_reg _ ha
theorem SpecializesTo.unique2 {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : SpecializesTo c w x) (h' : SpecializesTo c w x') :
    x = x' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e' := congrArg (GenericSL2Extension.cycleContraction (RatFunc K) f) e
  simp only [map_add, map_smul, GenericSL2Extension.contract_tmul, smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one] at e'
  refine GenericSL2Extension.const_eq_zero_of_eq_linear_mul (c := c) (sub_mem (contraction_mem_regular f hu') (contraction_mem_regular f hu)) ?_
  rw [map_sub, map_sub]
  linear_combination e'
def GradedSLTwoRepresentation.BoundedTensorSublattice {n : ℕ} (R : GradedSLTwoRepresentation K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem smul_base_change_mem_regular_tensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ GenericSL2Extension.reg2 s)
    {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ regularTensorSubmodule s S) :
    r • T.baseChange (RatFunc K) w ∈ regularTensorSubmodule s S := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r', x, hr', hx, rfl⟩ := hw
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact tmul_mem_regular_tensor (mul_mem hr (regular_at_iff_mem.1 hr')) (hT x hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ _ ha
private theorem polynomial_action_mem_regular_tensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ GenericSL2Extension.reg2 s) (N : ℕ)
    {T : ℕ → Module.End K W} (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ regularTensorSubmodule s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ regularTensorSubmodule s S := by
  rw [LinearMap.sum_apply]
  exact sum_mem fun l _ => smul_base_change_mem_regular_tensor (pow_mem hr l) (hT l) hw
private theorem SpecializesTo.zero2 (c : K) : SpecializesTo c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
private theorem SpecializesTo.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : SpecializesTo c w x) (h' : SpecializesTo c w' x') :
    SpecializesTo c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
private theorem SpecializesTo.smul_base_change {c : K} (r : GenericSL2Extension.reg2 (c : OnePoint K)) (T : Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : SpecializesTo c w x) :
    SpecializesTo c (r.1 • T.baseChange (RatFunc K) w) (GenericSL2Extension.ev c r • T x) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨r', hr', e⟩ := GenericSL2Extension.exists_taylor_decomposition r
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) u,
    add_mem (tmul_mem_regular_tensor hr' trivial) (smul_base_change_mem_regular_tensor r.2 (fun _ _ => Submodule.mem_top) hu), ?_⟩
  have e' : r.1 • ((1 : RatFunc K) ⊗ₜ[K] T x) = 1 ⊗ₜ (GenericSL2Extension.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [← smul_tmul, smul_tmul', smul_tmul', ← add_tmul, RatFunc.smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_add, e', smul_comm r.1, add_assoc]
private theorem SpecializesTo.polynomial_action {c : K} (r : GenericSL2Extension.reg2 (c : OnePoint K)) (N : ℕ) (T : ℕ → Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : SpecializesTo c w x) :
    SpecializesTo c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, GenericSL2Extension.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using SpecializesTo.zero2 c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    have := h.smul_base_change (r ^ N) (T N)
    rw [map_pow] at this
    exact ih.add this
private theorem sl_two_induction_local_ring {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (lowerUnipotent a)) (hu : ∀ a, p (upperUnipotent a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h₀ : lowerUnipotent (0 : A) = 1 := by simpa using GenericSL2Extension.lowerUnipotent_add (0 : A) 0
  have h₀' : upperUnipotent (0 : A) = 1 := by simpa using GenericSL2Extension.upperUnipotent_add (0 : A) 0
  have hg : g ∈ Subgroup.closure (Set.range (lowerUnipotent (A := A)) ∪ Set.range upperUnipotent) := by
    rw [closure_unipotents_eq_top]; trivial
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx; exacts [hl a, hu a]
  | inv_mem x hx =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx
    · rw [inv_eq_of_mul_eq_one_right (b := lowerUnipotent (-a)) (by rw [← GenericSL2Extension.lowerUnipotent_add, add_neg_cancel, h₀])]
      exact hl _
    · rw [inv_eq_of_mul_eq_one_right (b := upperUnipotent (-a)) (by rw [← GenericSL2Extension.upperUnipotent_add, add_neg_cancel, h₀'])]
      exact hu _
  | one => exact h₀ ▸ hl 0
  | mul x y _ _ hx hy => exact hm x y hx hy
private theorem exists_lift_to_regular {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, RegularAt3 s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (GenericSL2Extension.reg2 s), SpecialLinearGroup.map (GenericSL2Extension.reg2 s).subtype g' = g := by
  refine ⟨⟨Matrix.of fun i j => ⟨g i j, regular_at_iff_mem.1 (hg i j)⟩, ?_⟩, rfl⟩
  apply (GenericSL2Extension.reg2 s).subtype_injective
  rw [RingHom.map_det, map_one]
  exact g.det_coe
private def GradedSLTwoRepresentation.rep {n : ℕ} (R : GradedSLTwoRepresentation K W n) : GenericSL2Extension.DegreeCompatible K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (lowerUnipotent a), fun a b => by rw [GenericSL2Extension.lowerUnipotent_add, map_mul], R.rho_lower_unipotent⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (upperUnipotent a), fun a b => by rw [GenericSL2Extension.upperUnipotent_add, map_mul], R.rho_upper_unipotent⟩
  lowerAction _ := rfl
  upperAction _ := rfl
private theorem GradedSLTwoRepresentation.exists_scalar_extension [Infinite K] {n : ℕ} (R : GradedSLTwoRepresentation K W n) (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (lowerUnipotent α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (upperUnipotent β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (diagonalTorus t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hu, hWitness, hd, hc⟩ := R.rep.exists_graded_extension_with_bounds F
  let Θ := LinearMap.tensorProductEnd K F W
  have hΘ : ∀ (r : F) (T : Module.End K W), Θ (r ⊗ₜ T) = r • T.baseChange F := fun _ _ => rfl
  have hMapRep : ∀ g, (((Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ) g).1 = Θ (ϱ g).1 := fun _ => rfl
  refine ⟨(Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ, fun g => ?_, fun a => ?_, fun b => ?_, fun t => ?_⟩
  · rw [hMapRep, hc, GenericSL2Extension.const_val, hΘ, one_smul]; rfl
  · rw [hMapRep, hu, GenericSL2Extension.PolynomialOneParamFamily.scaleParameter_val, GenericSL2Extension.PolynomialOneParamFamily.tensorEval, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [hMapRep, hWitness, GenericSL2Extension.PolynomialOneParamFamily.scaleParameter_val, GenericSL2Extension.PolynomialOneParamFamily.tensorEval, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [hMapRep, hd, R.rep.torusUnit_val_of_weights _ (fun i => -2 * i - 1) R.π R.rho_diagonal_torus, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hΘ, Units.val_zpow_eq_zpow_val]
theorem GradedSLTwoRepresentation.exists_graded_extension_with_bounds [Infinite K] {n : ℕ} (R : GradedSLTwoRepresentation K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 = (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (upperUnipotent β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (diagonalTorus t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, RegularAt3 s (g i j)) → ∀ S, R.BoundedTensorSublattice S →
        ∀ w ∈ regularTensorSubmodule s S, (ϱ g).1 w ∈ regularTensorSubmodule s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, RegularAt3 (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, SpecializesTo c w x → SpecializesTo c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hu, hWitness, hd⟩ := R.exists_scalar_extension (RatFunc K)
  refine ⟨ϱ, hc, hWitness, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_lift_to_regular g hg
    clear hg
    induction g using sl_two_induction_local_ring with
    | hl a =>
      intro w hw
      rw [GenericSL2Extension.map_lowerUnipotent, hu]
      exact polynomial_action_mem_regular_tensor a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw
      rw [GenericSL2Extension.map_upperUnipotent, hWitness]
      exact polynomial_action_mem_regular_tensor a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw
      rw [map_mul, map_mul]
      exact hg _ (hh w hw)
  · obtain ⟨g, rfl⟩ := exists_lift_to_regular g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (GenericSL2Extension.ev c) g := by
      ext i j
      exact (hg i j).2
    clear hg
    induction g using sl_two_induction_local_ring with
    | hl a =>
      intro w x hw
      rw [GenericSL2Extension.map_lowerUnipotent, GenericSL2Extension.map_lowerUnipotent, hu, R.rho_lower_unipotent]
      exact hw.polynomial_action a _ _
    | hu a =>
      intro w x hw
      rw [GenericSL2Extension.map_upperUnipotent, GenericSL2Extension.map_upperUnipotent, hWitness, R.rho_upper_unipotent]
      exact hw.polynomial_action a _ _
    | hm g h hg hh =>
      intro w x hw
      rw [map_mul, map_mul, map_mul, map_mul]
      exact hg _ _ (hh w x hw)
end AuxiliaryTheory.PrimeCoordinates
