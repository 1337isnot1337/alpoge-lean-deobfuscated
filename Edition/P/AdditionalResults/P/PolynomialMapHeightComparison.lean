/- Reading edition
Combines growth and auxiliary estimates to bound the height discrepancy for polynomial
maps of degree at least two and establish existence of a suitable parameter.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.C.CubicHeightLocalBounds
set_option autoImplicit false

open CanonicalHeights2 Matrix in
theorem CanonicalHeights2.P.polynomial_map_height_bound (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (hk : CanonicalHeights2.ProjectiveHeightLaws) (size2 : CanonicalHeights2.LocalToGlobalHeightBound) (bound_of_combined_polynomial_families : CanonicalHeights2.LocalHomogeneousMapBounds) : CanonicalHeights2.TupleHeightOfDuplicationModel := by
  classical
  intro ι T D _ _ _ k R β x ξ τ M H ⟨u, r, F, G, hH, nz, hy⟩
  have c0 : 0 ≤ ht (co F G) := (hk _ _ (co F G) (co F G)).1
  refine ⟨c0.trans hH, fun m a => ?_⟩
  obtain ⟨Δ, hDeltaSpec, -, hΔ⟩ := bound_of_combined_polynomial_families ι ι (Fin r) R 4 β F G (by have := M.le.1; omega) nz
  obtain ⟨o, n, t, n0, nR, h1, h2⟩ := M.tor.cyclicGenerator
  have l1 : n ≤ slotDegree 2 R := nR.trans ((Nat.le_add_right _ _).trans (slot_degree_growth_bounds.2.1 2 R))
  have hSlotDegMono : slotDegree 2 R ≤ slotDegree 3 R := slot_degree_growth_bounds.1 2 3 R R (by omega) le_rfl
  generalize slotDegree 2 R = N at hΔ l1 hSlotDegMono
  generalize slotDegree 3 R = N' at hSlotDegMono ⊢
  obtain ⟨l, hl⟩ : ∃ l, u (Pi.single o 1) l ≠ 0 := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff u).2 fun e => by simpa using congrFun e o)
  have coeff_monomial_sum_of_not_mem : co F G ≠ 0 := fun e => one_ne_zero (congrFun e none)
  refine CubicHeightLocalBounds.height_le_of_triple_height_bound n0 l1 hSlotDegMono c0 hH (size2 _ _ _ _ (co F G) (co F G) (Δ * (n * u (Pi.single o 1) l) ^ 3) 3 N (n ^ 3 * N)
    (mul_ne_zero hDeltaSpec (pow_ne_zero 3 (mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') hl))) coeff_monomial_sum_of_not_mem coeff_monomial_sum_of_not_mem (mul_pos (pow_pos n0 3) (n0.trans_le l1)) fun v => ?_)
  have m0 : ∀ {α : Type} (y : α → Q), 0 ≤ localSupNorm v y := fun y => Real.iSup_nonneg fun _ => v.nonneg _
  have hWtNonneg : ∀ C, 0 ≤ wt v C := fun C => by unfold wt; split_ifs <;> positivity
  have hTermNonneg : 0 ≤ wt v N * localSupNorm v (co F G) ^ N := mul_nonneg (hWtNonneg N) (pow_nonneg (m0 _) N)
  have hEstimate := CubicHeightLocalBounds.cube_bound_of_duplication_and_finite_range (fun b => localSupNorm v (u (ξ b))) (v Δ) _ (fun _ => m0 _) (v.nonneg Δ) hTermNonneg
    (fun b => ((M.tor.fin b).image fun y => localSupNorm v (u y)).subset (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩)) fun b => by
      by_cases e : u (ξ b) = 0
      · have : localSupNorm v (u (ξ b)) = 0 := by rw [e]; simp [localSupNorm]
        show v Δ * localSupNorm v (u (ξ b)) ^ 4 ≤ _
        rw [this, zero_pow (by norm_num),     mul_zero]
        exact mul_nonneg hTermNonneg (m0 _)
      · have := (hΔ v).2 _ e (hy b).1
        rwa [(hy b).2] at this
  have hWtMul : wt v (n ^ 3 * N) = wt v n ^ 3 * wt v N := by unfold wt; split_ifs <;> simp
  have c1 : 1 ≤ localSupNorm v (co F G) := Finite.le_ciSup_of_le none (map_one v).ge
  have hProdNonneg : 0 ≤ wt v n ^ 3 * (wt v N * localSupNorm v (co F G) ^ N) := mul_nonneg (pow_nonneg (hWtNonneg n) 3) hTermNonneg
  rw [hWtMul, mul_assoc (wt v n ^ 3)]
  refine le_trans (CubicHeightLocalBounds.mul_cube_iSup_le v _ _ _ hProdNonneg fun p => ?_) (le_mul_of_one_le_right hProdNonneg c1)
  obtain ⟨b, hbMem, hbProp, e⟩ := h1 (a p.1) p.2
  obtain ⟨ζ, hζ, e1, e2⟩ := h2 b
  show _ * v (ξ (a p.1) p.2) ^ 3 ≤ _
  rw [e, map_mul v hbMem, CubicHeightLocalBounds.abs_eq_one_of_isOfFinOrder v hbProp, one_mul]
  have := CubicHeightLocalBounds.one2 v n0 u o l (fun j => ξ (b + t j)) ζ (ξ b o) Δ _ hζ e1 e2 fun j => hEstimate (b + t j)
  first | exact this | (unfold wt; convert this)
