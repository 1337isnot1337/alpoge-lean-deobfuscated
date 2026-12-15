/- Reading edition
Represents tangent vectors by infinitesimal matrix substitutions and obtains a uniform
local bound for representatives modulo the orbit tangent space.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped InnerProductSpace
namespace SmoothHypersurfaces2.OperatorModel
namespace TangentLift
variable {n : ℕ}
def infinitesimalSubstitution (Y : Matrix (Fin n) (Fin n) ℂ) : ComplexPolynomial n →ₗ[ℂ] ComplexPolynomial n := ∑ i, ∑ j, Y i j • (LinearMap.mulLeft ℂ (X j : ComplexPolynomial n) ∘ₗ (pderiv i : Derivation ℂ (ComplexPolynomial n) (ComplexPolynomial n)).toLinearMap)
theorem infinitesimal_action_apply (Y : Matrix (Fin n) (Fin n) ℂ) (G : ComplexPolynomial n) : infinitesimalSubstitution Y G = ∑ i, ∑ j, Y i j • (X j * pderiv i G) := by
  simp [infinitesimalSubstitution, LinearMap.sum_apply]
theorem infinitesimal_action_add_smul (Y Z : Matrix (Fin n) (Fin n) ℂ) (m : ℂ) (G : ComplexPolynomial n) : infinitesimalSubstitution (Y + m • Z) G = infinitesimalSubstitution Y G + m • infinitesimalSubstitution Z G := by
  simp only [infinitesimal_action_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem infinitesimal_action_mem_tangent (Y : Matrix (Fin n) (Fin n) ℂ) (G : ComplexPolynomial n) : infinitesimalSubstitution Y G ∈ tangent2 G := by
  rw [infinitesimal_action_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)
theorem exists_action_cancel_of_mem_tangent {G ξ : ComplexPolynomial n} (h : ξ ∈ tangent2 G) : ∃ Y, ξ + infinitesimalSubstitution Y G = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (neg_mem h)
  refine ⟨Matrix.of fun i j => c (j, i), ?_⟩
  rw [infinitesimal_action_apply, Finset.sum_comm, add_eq_zero_iff_neg_eq, ← hc, Fintype.sum_prod_type]
  rfl
theorem infinitesimal_action_homogeneous {d : ℕ} (hd : 1 ≤ d) (Y : Matrix (Fin n) (Fin n) ℂ) {G : ComplexPolynomial n} (h : G.IsHomogeneous d) : (infinitesimalSubstitution Y G).IsHomogeneous d := by
  rw [infinitesimal_action_apply, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have := (isHomogeneous_X ℂ j).mul (h.pderiv (i := i))
  rwa [Nat.add_sub_cancel' hd] at this
theorem hTLeL {T I : Type} {l : Filter T} (s : Finset I) (v : I → ComplexPolynomial n) {a : T → I → ℂ} {b : I → ℂ} (h : ∀ α, Tendsto (a · α) l (𝓝 (b α))) (β : Fin n →₀ ℕ) :
    Tendsto (fun t => (∑ α ∈ s, a t α • v α).coeff β) l (𝓝 ((∑ α ∈ s, b α • v α).coeff β)) := by
  show Tendsto (fun t => lcoeff ℂ β (∑ α ∈ s, a t α • v α)) l (𝓝 (lcoeff ℂ β (∑ α ∈ s, b α • v α)))
  simp only [map_sum, map_smul, smul_eq_mul]
  exact tendsto_finset_sum _ fun α _ => (h α).mul_const _
end TangentLift
open TangentLift in
theorem uniform_lift_mod_tangent : FoundationalBounds → SmoothFormPerturbationBound → Lift := by
  intro sl hIterates n d r c θ F hd hm hF
  obtain ⟨s1, ⟨s, hs, ex⟩, hThreeIterates, -⟩ := sl n d
  obtain ⟨δ, δ0, ε, -, op⟩ := hIterates n d F hd hF
  have z0 : ∀ G : ComplexPolynomial n, 0 ≤ size G := fun G => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_contra hc
  have key : ∀ k : ℕ, ∃ G ξ : ComplexPolynomial n, G.IsHomogeneous d ∧ ξ.IsHomogeneous d ∧ size (G - F) ≤ 1 / (k + 1 : ℝ) ∧ size ξ ≤ 2 ∧ ‖θ G ξ‖ ≤ 1 / (k + 1 : ℝ) ∧ ∀ Y, 1 ≤ size (ξ + infinitesimalSubstitution Y G) := fun k => by
    have hKPos : (0 : ℝ) < k + 1 := by positivity
    obtain ⟨G, ξ, hG, hδ, hξ, hY⟩ : ∃ G ξ : ComplexPolynomial n, G.IsHomogeneous d ∧ size (G - F) < min δ (1 / (k + 1 : ℝ)) ∧ ξ.IsHomogeneous d ∧ ∀ Y, (k + 1 : ℝ) * ‖θ G ξ‖ < size (ξ + infinitesimalSubstitution Y G) := by
      by_contra hn
      refine hc ⟨min δ (1 / (k + 1 : ℝ)), lt_min δ0 (by positivity), k + 1, hKPos.le, fun G ξ a b e => ?_⟩
      by_contra hy
      exact hn ⟨G, ξ, a, b, e, fun Y => not_le.1 fun h => hy ⟨Y, by rwa [infinitesimal_action_apply] at h⟩⟩
    have hGGood : IsForm2 d G := by
      have := (op (G - F) (hG.sub hF.1) (hδ.trans_le (min_le_left _ _))).1
      rwa [add_sub_cancel] at this
    have t0 : 0 < ‖θ G ξ‖ := norm_pos_iff.2 fun h => by
      obtain ⟨Y, e⟩ := exists_action_cancel_of_mem_tangent ((hm.ker G ξ hGGood hξ).1 h)
      have := hY Y
      rw [e, h, norm_zero, mul_zero] at this
      simp [size] at this
    obtain ⟨m, hm1, hMinBound, Y₀, hY0Lt⟩ : ∃ m : ℝ, (k + 1 : ℝ) * ‖θ G ξ‖ ≤ m ∧ (∀ Y, m ≤ size (ξ + infinitesimalSubstitution Y G)) ∧ ∃ Y, size (ξ + infinitesimalSubstitution Y G) < 2 * m := by
      have a := le_ciInf fun Y => (hY Y).le
      refine ⟨_, a, fun Y => ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => z0 _⟩ Y, exists_lt_of_ciInf_lt ?_⟩
      linarith [mul_pos hKPos t0]
    have m0 : 0 < m := (mul_pos hKPos t0).trans_le hm1
    have hmNe : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 m0.ne'
    have nm : ‖(m : ℂ)⁻¹‖ = m⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg m0.le]
    refine ⟨G, (m : ℂ)⁻¹ • (ξ + infinitesimalSubstitution Y₀ G), hG, (mem_homogeneousSubmodule _ _).1 (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hξ.add (infinitesimal_action_homogeneous hd Y₀ hG)))),
      (hδ.trans_le (min_le_right _ _)).le, ?_, ?_, fun Y => ?_⟩
    · rw [(s1 _ 0 _ 0).2.2, nm, inv_mul_le_iff₀ m0]; linarith
    · rw [map_smul, map_add, (hm.ker G _ hGGood (infinitesimal_action_homogeneous hd Y₀ hG)).2 (infinitesimal_action_mem_tangent Y₀ G), add_zero, norm_smul, nm, inv_mul_le_iff₀ m0, mul_one_div, le_div_iff₀ hKPos]
      linarith
    · have e : (m : ℂ)⁻¹ • (ξ + infinitesimalSubstitution Y₀ G) + infinitesimalSubstitution Y G = (m : ℂ)⁻¹ • (ξ + infinitesimalSubstitution (Y₀ + (m : ℂ) • Y) G) := by
        rw [infinitesimal_action_add_smul, ← add_assoc, smul_add _ (ξ + _), inv_smul_smul₀ hmNe]
      rw [e, (s1 _ 0 _ 0).2.2, nm, le_inv_mul_iff₀ m0, mul_one]
      exact hMinBound _
  choose G ξ hG hξ h1 h2 h3 h4 using key
  let U := hyperfilter ℕ
  have t0 : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hTendsto : FormTendsto d U G F := (hThreeIterates ℕ U G F hF.1 (.of_forall hG)).2 (squeeze_zero (fun _ => z0 _) h1 t0)
  choose b _ hb using fun α => (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (U.map fun k => (ξ k).coeff α)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun k => mem_closedBall_zero_iff.2 ((s1 (ξ k) 0 0 α).1.trans (h2 k)))))
  have hXiTendsto : FormTendsto d U ξ (∑ α ∈ s, b α • monomial α (1 : ℂ)) := ⟨(mem_homogeneousSubmodule _ _).1 (Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (hs α hα)), .of_forall hξ,
    fun β => (hTLeL s (fun α => monomial α (1 : ℂ)) (a := fun k α => (ξ k).coeff α) hb β).congr fun k => by rw [← (ex _ (hξ k)).1]⟩
  generalize (∑ α ∈ s, b α • monomial α (1 : ℂ) : ComplexPolynomial n) = η at hXiTendsto
  have e0 : θ F η = 0 := by
    have a := (hm.cont ℕ U G ξ ξ F η η hF.2 hTendsto hXiTendsto hXiTendsto).norm
    have a2 : Tendsto (fun k => ‖θ (G k) (ξ k)‖) U (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) h3 t0
    have a3 := le_of_tendsto_of_tendsto' a (a2.mul a2) fun k => norm_inner_le_norm _ _
    rw [mul_zero, norm_le_zero_iff] at a3
    exact inner_self_eq_zero.1 a3
  obtain ⟨Y, hY⟩ := exists_action_cancel_of_mem_tangent ((hm.ker F η hF hXiTendsto.1).1 e0)
  have hh : ∀ k, (ξ k + infinitesimalSubstitution Y (G k)).IsHomogeneous d := fun k => (hξ k).add (infinitesimal_action_homogeneous hd Y (hG k))
  have hSumEq : ∀ H : ComplexPolynomial n, H.IsHomogeneous d → ∑ α ∈ s, H.coeff α • infinitesimalSubstitution Y (monomial α (1 : ℂ)) = infinitesimalSubstitution Y H := fun H h => by
    conv_rhs => rw [(ex H h).1]
    simp only [map_sum, map_smul]
  have hLimit := (hThreeIterates ℕ U (fun k => ξ k + infinitesimalSubstitution Y (G k)) 0 (isHomogeneous_zero _ _ _) (.of_forall hh)).1 ⟨isHomogeneous_zero _ _ _, .of_forall hh, fun β => by
    have a := hTLeL s (fun α => infinitesimalSubstitution Y (monomial α (1 : ℂ))) (a := fun k α => (G k).coeff α) hTendsto.2.2 β
    simp only [hSumEq F hF.1, hSumEq _ (hG _)] at a
    rw [← hY]
    show Tendsto (fun k => lcoeff ℂ β (ξ k + infinitesimalSubstitution Y (G k))) _ (𝓝 (lcoeff ℂ β (η + infinitesimalSubstitution Y F)))
    simp only [map_add]
    exact (hXiTendsto.2.2 β).add a⟩
  simp only [sub_zero] at hLimit
  exact absurd (ge_of_tendsto' hLimit fun k => h4 k Y) (by norm_num)
end SmoothHypersurfaces2.OperatorModel
