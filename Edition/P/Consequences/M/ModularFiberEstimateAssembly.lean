/- Reading edition
Combines expansion, openness, exceptional set and integration hypotheses with period
lattice bounds to obtain the stated estimate for the modular data.
-/

module
public import P.Consequences.O.OpenSetCountableBoundaryAbsorption
public import P.Consequences.D.DistinctPreimagesFromOrbitCount
public import P.Consequences.P.PreimageCountCovolumePeterssonBound

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem modular_fiber_bound_of_estimates : PeriodDegreeBoundOfAreaFormula := by
  intro hE hO hC hA hL hT M f a c L hM hc ha hf hP
  obtain ⟨B, hBc, hB⟩ := hC M f a c L hM hc ha hf hP
  set K : ℝ := 4 * π ^ 2 * (c : ℝ) ^ 2 * peterssonNormSquared f with hK
  have hCovolumePos2 : 0 < periodCovolume L := (hL L (fun _ => 0) 0 aemeasurable_const).2.2
  have key : ∀ (k : ℕ) (w₀ : ℂ), hasDistinctPeriodPreimages M a c L k w₀ → (k : ℝ) * periodCovolume L ≤ K := by
    intro k w₀ h₀
    have hsub : Bᶜ ⊆ {w | hasDistinctPeriodPreimages M a c L k w} :=
      compl_subset_of_closure_subset_countable_union (hO M f a c L k hM hc ha hf) ⟨w₀, h₀⟩ hBc
        (hB k)
    exact preimage_count_mul_covolume_le_petersson hE hA hL hT f hM hc ha hf hP hBc fun w hw => hsub hw
  have hK0 : 0 ≤ K / periodCovolume L := by
    have h0 : hasDistinctPeriodPreimages M a c L 0 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have := key 0 0 h0
    simp only [Nat.cast_zero, zero_mul] at this
    positivity
  set N : ℕ := ⌊K / periodCovolume L⌋₊ with hN
  have hle : ∀ w : ℂ, {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * eichlerIntegral a τ - w ∈ L.lattice}.encard ≤ N := by
    intro w
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ((N + 1 : ℕ) : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
        ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * eichlerIntegral a τ - w ∈ L.lattice}.encard := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hlt
    have h2 := key (N + 1) w (distinct_preimages_of_orbit_encard h1)
    have h3 : ((N + 1 : ℕ) : ℝ) ≤ K / periodCovolume L := by
      rw [le_div_iff₀ hCovolumePos2]
      exact h2
    have h4 := Nat.lt_floor_add_one (K / periodCovolume L)
    push_cast at h3 h4
    linarith
  have hD : eichlerFiberDegree (Gamma0 M) a c L ≤ N := iSup_le hle
  have htop : eichlerFiberDegree (Gamma0 M) a c L ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hD
  refine ⟨(eichlerFiberDegree (Gamma0 M) a c L).toNat, (ENat.natCast_toNat htop).symm, ?_⟩
  have hDN : (eichlerFiberDegree (Gamma0 M) a c L).toNat ≤ N := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]
    exact hD
  calc ((eichlerFiberDegree (Gamma0 M) a c L).toNat : ℝ) * periodCovolume L
      ≤ (N : ℝ) * periodCovolume L := by gcongr
    _ ≤ K / periodCovolume L * periodCovolume L := by
      gcongr
      exact Nat.floor_le hK0
    _ = K := div_mul_cancel₀ K hCovolumePos2.ne'

end ArithmeticResults
