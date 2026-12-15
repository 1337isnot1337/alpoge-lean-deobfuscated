/- Reading edition
Decomposes endomorphisms into blocks between orthogonal projectors, shows nonzero product
blocks pass through an intermediate index, links block support to commuting with set
projections, and constrains degree shifts of evaluated shift blocks.
-/

module

public import P.CoordinateModels.G.GaussianWittRepresentationModelsPart2
public import P.CoordinateModels.C.CoefficientFamilyEvaluation

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.TraceForm2
open FiniteRankModel SubmoduleModel MvPolynomial

section slotGradingFiltration
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} (G : respectsWeights M ι)

theorem eq_sum_block_entries (t : M.toSubmoduleModel.endomorphismAlgebra) :
    t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul, mul_one]

theorem eq_zero_of_block_entries_zero {t : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [eq_sum_block_entries G t]
  simp [h]

theorem exists_mid_index_of_block_mul_ne_zero {a b : M.toSubmoduleModel.endomorphismAlgebra} {h' h : ι} (hNonzero : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h =
      ∑ k ∈ G.π.support, G.π h' * a * G.π k * (G.π k * b * G.π h) := by
    conv_lhs => rw [← mul_one a, ← h1]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← G.idem k]
    simp only [mul_assoc]
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ hNonzero)
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem mul_set_proj_comm_of_blocks {t : M.toSubmoduleModel.endomorphismAlgebra} {S S' : Set ι}
    (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.prob S = G.prob S' * t := by
  classical
  have key : ∀ (s : Set ι) i, G.prob (s ∩ {i}) = if i ∈ s then G.π i else 0 := by
    intro s i
    split_ifs with hi
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hi), G.setProj_singleton]
    · rw [Set.inter_singleton_eq_empty.2 hi]
      simp [respectsWeights.prob, Finsupp.sum]
  refine sub_eq_zero.1 (eq_zero_of_block_entries_zero G fun i' i => ?_)
  have e1 : G.prob S * G.π i = if i ∈ S then G.π i else 0 := by
    rw [← G.setProj_singleton i, G.setProj_mul_setProj, key, G.setProj_singleton]
  have e2 : G.π i' * G.prob S' = if i' ∈ S' then G.π i' else 0 := by
    rw [← G.setProj_singleton i', G.setProj_mul_setProj, Set.inter_comm, key, G.setProj_singleton]
  have e : G.π i' * (t * G.prob S - G.prob S' * t) * G.π i =
      G.π i' * t * (G.prob S * G.π i) - G.π i' * G.prob S' * t * G.π i := by
    simp only [mul_sub, sub_mul, mul_assoc]
  have := hS i' i
  rw [e, e1, e2]
  split_ifs <;> simp_all
end slotGradingFiltration

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c : ℕ}
  (w : IntervalDimensionModel M j c)

abbrev cut2 (l r : M.toSubmoduleModel.endomorphismAlgebra) : M.toSubmoduleModel.endomorphismAlgebra →ₗ[PrimeFieldClosure2 p] M.toSubmoduleModel.endomorphismAlgebra :=
  LinearMap.mulRight (PrimeFieldClosure2 p) r ∘ₗ LinearMap.mulLeft (PrimeFieldClosure2 p) l

theorem cut_out_apply (l r a : M.toSubmoduleModel.endomorphismAlgebra) : cut2 l r a = l * a * r := rfl

theorem le_of_inv_unit_block_ne_zero {ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)} {h h' : B → ℕ}
    (hNonzero : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  refine hNonzero ?_
  rw [show (w.U ε)⁻¹.1 = evalCoeffs ε w.compat10 from w.inv_eq ε, ← cut_out_apply, ← Submodule.mem_bot (PrimeFieldClosure2 p)]
  refine map_eval_coeffs_mem _ (fun I => ?_) ε
  rw [Submodule.mem_bot, cut_out_apply]
  by_contra hI
  have := w.hom I h h' (Or.inr hI) β
  have hp : 0 < p ^ j β := pow_pos (Fact.out : p.Prime).pos _
  nlinarith [not_le.1 hlt]

def mapVector (I : WittPolynomials.WittMultiIndex (slotLengths j)) :
    WittPolynomials.WittMultiIndex (slotLengths j) →₀ WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra :=
  ∑ a ∈ w.compat10.support, ∑ b ∈ w.co.support,
    shift p a (monomial (b + I) (1 : PrimeFieldClosure2 p)) (w.compat10 a * w.co b)

theorem eval_eval_shift_coeff_eq (I : WittPolynomials.WittMultiIndex (slotLengths j)) (ξ ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) :
    evalCoeffs ξ (evalCoeffs ε (mapVector w I)) = evalMonomial (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [mapVector, map_sum, eval_eval_coeffs_shift, evalMonomial, evaluate2, WittPolynomials.val, Finsupp.sum, Finset.sum_mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, smul_smul,
    show monomial (b + I) (1 : PrimeFieldClosure2 p) = monomial b 1 * monomial I 1 by rw [monomial_mul, one_mul],
    map_mul]
  ring_nf

theorem slot_degree_balance_of_block_ne_zero {I J I' : WittPolynomials.WittMultiIndex (slotLengths j)} {h h' : B → ℕ}
    (hNonzero : w.G.π h' * mapVector w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + WittPolynomials.slotDegree p I β =
      h β * p ^ j β + WittPolynomials.slotDegree p I' β + WittPolynomials.slotDegree p J β := by
  simp only [mapVector, Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul] at hNonzero
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonzero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hs : shift p a (monomial (b + I) (1 : PrimeFieldClosure2 p)) (w.compat10 a * w.co b) J I' ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hb
    exact hb rfl
  have e := congrFun (slot_degree_sum_of_shift_ne_zero hs) β
  rw [slot_degree_add] at e
  simp only [Pi.add_apply] at e
  rw [shift_apply, mul_smul_comm, smul_mul_assoc] at hb
  obtain ⟨k, h1, h2⟩ := exists_mid_index_of_block_mul_ne_zero w.G (right_ne_zero_of_smul hb)
  have := w.hom a k h' (Or.inr h1) β
  have := w.hom b h k (Or.inl h2) β
  linarith

theorem shift_coeff_eq_zero_of_slot_gap {I I' : WittPolynomials.WittMultiIndex (slotLengths j)} {β : B}
    (hI : WittPolynomials.slotDegree p I β + c * p ^ j β < WittPolynomials.slotDegree p I' β)
    (J : WittPolynomials.WittMultiIndex (slotLengths j)) : mapVector w I J I' = 0 := by
  have key : ∀ ε, (evalCoeffs ε (mapVector w I)) I' = 0 := fun ε => by
    refine (Units.mul_right_eq_zero (w.U ε)⁻¹).1 (eq_zero_of_block_entries_zero w.G fun h' h => ?_)
    by_cases hc : h β + c < h' β
    · refine map_coeff_eq_zero_of_eval (p := p)
        (cut2 (w.G.π h') (w.G.π h) ∘ₗ .mulLeft (PrimeFieldClosure2 p) (w.U ε)⁻¹.1) (fun ξ => ?_) I'
      show w.G.π h' * (_ * evalCoeffs ξ _) * w.G.π h = 0
      rw [eval_eval_shift_coeff_eq, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← Units.val_mul, ← mul_assoc,
        w.valBound2 ξ ε h h' β hc, smul_zero]
    · refine (Submodule.mem_bot _).1 (map_eval_coeffs_mem (cut2 (w.G.π h') (w.G.π h) ∘ₗ
        .mulLeft (PrimeFieldClosure2 p) (w.U ε)⁻¹.1 ∘ₗ Finsupp.lapply I') (fun J' => ?_) ε)
      refine (Submodule.mem_bot _).2 (by_contra fun hNonzero => ?_)
      obtain ⟨k, h1, h2⟩ := exists_mid_index_of_block_mul_ne_zero w.G hNonzero
      have e1 := Nat.mul_le_mul_right (p ^ j β) (le_of_inv_unit_block_ne_zero w h1 β)
      have e2 := Nat.mul_le_mul_right (p ^ j β) (not_lt.1 hc)
      have := slot_degree_balance_of_block_ne_zero w h2 β
      rw [add_mul] at e2
      linarith
  exact map_coeff_eq_zero_of_eval (p := p) (Finsupp.lapply (R := PrimeFieldClosure2 p) I') key J

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.TraceForm2
